import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 57349) (lf 57349)) (node (lf 30239724199943) (lf 7379454313390888255504) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377182341) (lf 1135030259721961536) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 9003056017858387312648) (lf 1990851) (lf 1990851))) (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (node (lf 42336231399437) (lf 1130533258238197772) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1107966880113098772) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671497359) (lf 3539321) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573461) (lf 139651667968076) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 1130538757541249062) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 1062940778772758566) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282224791) (lf 963859941058854942) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 9298167911833444024360) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 140750642348100) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 1144030862041284692) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 140746884055052) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490069641) (lf 3424597) (lf 13490069641) (lf 13490069641)) (node (lf 61027123585063) (lf 11677466670) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062962225558880396) (lf 747682760227078164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 1098960780235571222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023080250851336) (lf 3539327) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 6715389548831227346974) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 138005084799032) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 9003056034351061729318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 900814494413422636) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 140754334679156) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 1098987168514900038) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 9371864802941729341456) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 137997836550152) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 882783596854050830) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674763) (lf 3440993) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403384938639) (lf 12080513076) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 85222217941014) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 747687703466000420) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 9371864810638310735902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 140754334285892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 5906235448) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1843345) (lf 109962102112320) (lf 1843345) (lf 1843345)) (node (lf 1144019320927797406) (lf 7896161322331974303790) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587351) (lf 1153011673687425032) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 140753326932048) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 117658348077086) (lf 15772000427) (lf 15772000427)) (node (lf 127556839325892) (lf 1130537656016338952) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584161833) (lf 747678907909849108) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046280383705464964) (lf 3309933) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 15033172032) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1062939682415673380) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 90165859713060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283269) (lf 14362001475) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 819747498674798632) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 138004682096720) (lf 1007709) (lf 1007709)) (node (lf 7852597337) (lf 1071986461069115448) (lf 7852597337) (lf 7852597337))) (node (node (lf 88255274414891845003001860) (lf 92368640737296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 9371954894725486215220) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 1153029265873731592) (lf 827427) (lf 827427)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3490065) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 7527046280379342618640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1144052852273938496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 9076897037348888281096) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152082650513412) (lf 3375433) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218149) (lf 100067101294636) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 85221681070094) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 9076861015148939018260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574692) (lf 138552693194836) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510330671253) (lf 108862053597240) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 891803991053746214) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429905047) (lf 819747502097350696) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 140754334580840) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 140750642413636) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 7527091316375616405520) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 9372081019704308629600) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 76971720179724) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 117659421818926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13624729743) (lf 137998642053140) (lf 13624729743) (lf 13624729743)) (node (lf 130307900154029) (lf 891795195497594902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956877) (lf 89619861864464) (lf 9731956877) (lf 9731956877)) (node (lf 93696104703966975552176150) (lf 9371720695450234617886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 17181925432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 891820483057057848) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 900815593925050414) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7822239238048180518958) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 9076428662987640897544) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 127550328864848) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 9298167898639304491024) (lf 15637749925) (lf 15637749925)) (node (lf 57730333810761) (lf 1130512367248523272) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 891790796914212878) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745435793) (lf 109963377180726) (lf 11745435793) (lf 11745435793)) (node (lf 53331750395921) (lf 1130538756467507222) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 882795691481956388) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801122323) (lf 524323) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655849) (lf 1008893185466564638) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 1130531063107223622) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365782) (lf 134148203872312) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 352291) (lf 123156241842240) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 7379517383576880857140) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587295) (lf 8560036922513145774088) (lf 17114587295) (lf 17114587295)) (node (lf 141304291885280) (lf 1099005860212703320) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 139648580960286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839309448) (lf 140754333794312) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608430249) (lf 81369229623316) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 112163608428616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 882796796832153638) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 1107975676206120996) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 15033983072) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 7822320299542938452008) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 17181139024) (lf 1007711) (lf 1007711)) (node (lf 1693418338862825560) (lf 1108019656671526968) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 125905692598437) (lf 100065222246416) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 7822338321638029361206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 9002902895471056437256) (lf 1892581) (lf 1892581)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 9371720687753653223440) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 1008916275210747976) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 738667310071709708) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520455) (lf 3391821) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 85221681266702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 747680006884605974) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745353871) (lf 3506557) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319459988) (lf 138552827412566) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653364884) (lf 10402594872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 1044926379995037734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488007) (lf 918841537642201128) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 810742495222071340) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9076861041537218084932) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 954842291477413904) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 698136016694919176) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1107962482066587660) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 11745452175) (lf 139649654702126) (lf 11745452175) (lf 11745452175)) (node (lf 16040648847) (lf 1062934734143586324) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 1107967979624726550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731940489) (lf 10603749406) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 9371729702649489375262) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 138001863344196) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1062957271447273528) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399822) (lf 1144009973803499566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 954858784151830574) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 666607517010395144) (lf 6510338079) (lf 6510338079)) (node (lf 141304358887647) (lf 135247849783376) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 94568603549726) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 85221278679048) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781959) (lf 140747018469390) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 11678351504) (lf 123157516910646) (lf 11678351504) (lf 11678351504)) (node (lf 62127843385361) (lf 137999715598372) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 1044925280483213348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645083369476) (lf 13422362691) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543145) (lf 7379472340983537303592) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 1130538759688732742) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 134148203937848) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1400995) (lf 918844286085726280) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 954862082686713908) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 74772696727560) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 1108019656671527000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 100066832859176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 85221546852364) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 1107966880112902164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 13422690376) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 137999850012710) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777031044682629126) (lf 16912769148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056381) (lf 7822338313941447966760) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 129752774836312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693417238545760312) (lf 8560181070686570725444) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 125906229502117) (lf 116557896908816) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1062924286098538504) (lf 1876131) (lf 1876131)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 7822203192758487072784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 9298167931624653324364) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 882782497342423052) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520453) (lf 3178833) (lf 11342520453) (lf 11342520453)) (node (lf 25841409253391) (lf 138550008840236) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1062934733740933134) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 891795194289520662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 139653010145376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 129752774836280) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 140748629082150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237129) (lf 92369916395560) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1130538762238869612) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 1107994367903793222) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 900799097828081680) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166964745) (lf 738675560167014408) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 9076861010750892507148) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 16040583343) (lf 112162266251316) (lf 16040583343) (lf 16040583343)) (node (lf 130855441318030) (lf 1130538756333289492) (lf 130855441318030) (lf 130855441318030)) (node (lf 1135037413930401964) (lf 1098960780235833366) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8264961087021922041886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 108857020432440) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966841503) (lf 100066497396790) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 7527172397661583638574) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388927) (lf 1108013059601662032) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 10603724830) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1062934733338279944) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 675621313334919188) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 13422362688) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 90170356006948) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144045712696983726) (lf 1153029267752779812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 14228414548) (lf 117110136283283) (lf 117110136283283)) (node (lf 499739) (lf 7379517376979811090472) (lf 499739) (lf 499739)) (node (lf 12691792317210438565960) (lf 127553751547984) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986913337) (lf 1071984262045827128) (lf 7986913337) (lf 7986913337))) (node (node (lf 29140078338053) (lf 963886879429279828) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 17248821471) (lf 7305793433487435923464) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 9076897090125446414440) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 116559507521576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663115) (lf 85221547048972) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 8560181044298291658772) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 117661435084876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130531060959739942) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 891803990382542886) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 756694358199435294) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 9371864816135868874792) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 138005219033176) (lf 2056413) (lf 2056413)) (node (lf 1007723) (lf 1062957271447371844) (lf 1007723) (lf 1007723))) (node (node (lf 8412526037914533249156) (lf 138548129792016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 112157702848576) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 1044909887320686600) (lf 1892515) (lf 1892515)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 7527028265980833103888) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 1144037459110920256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1153049057083326472) (lf 1990819) (lf 1990819))) (node (node (lf 9740061023700435124228) (lf 3260743) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 139649252048936) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1130537656284774412) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1044916484390453268) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460773) (lf 117661971955796) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 140754334040102) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 1098969576328593446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429708439) (lf 1008895937332641822) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 6715398563727063498796) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130537662458789992) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1044942872669519940) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8264952072126085890064) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 1008923971792142422) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 882782498684698636) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490266249) (lf 3539285) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1130494775867523092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824868412175078228012) (lf 140747555143702) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225023080250834952) (lf 10939924496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 7379472335485979164702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 135250333057080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 1153049059096592422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302683) (lf 918828892922937388) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 140754334695542) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 140750776631366) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 8265096187314162008080) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745221) (lf 882790748243132424) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 78070694739982) (lf 16040927463) (lf 16040927463))) (node (node (lf 42332338626565) (lf 3473761) (lf 42332338626565) (lf 42332338626565)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 137998776074262) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 8560036937906308562980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 7896161313535881281566) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 138001997496390) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323383) (lf 127550328799288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033680016) (lf 112161125400640) (lf 15033680016) (lf 15033680016)) (node (lf 1441187619047702584) (lf 1008901981559586862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 747672308692598792) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002337) (lf 1108019656671526992) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 123155906297886) (lf 11745452171) (lf 11745452171)) (node (lf 110514207752328) (lf 1107970729612066824) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129453998121) (lf 8560036929110215540756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401546) (lf 3162479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 917568) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 140754334023716) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992464) (lf 1044925280483409956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 15033172003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 954855485616947240) (lf 1007679) (lf 1007679)) (node (lf 761883) (lf 134150821412944) (lf 761883) (lf 761883)) (node (lf 7852597305) (lf 1099008059235991608) (lf 7852597305) (lf 7852597305))) (node (node (lf 88255274414894044026257412) (lf 94567664025616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336097181701) (lf 900819985864589366) (lf 42336097181701) (lf 42336097181701)) (node (lf 843843) (lf 891787498379329544) (lf 843843) (lf 843843)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8264916043329066860560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 7822338331533634011208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 639588116658765836) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152083120300038) (lf 3457353) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12684992653) (lf 11543248940) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947140) (lf 137998239203342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 738672807629848598) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574676) (lf 139652204838996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134704470204565) (lf 138001997414456) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 891803991590617126) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488019) (lf 92369916002344) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1071986464089030764) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 9003056050843736145988) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 7822239221555506102288) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 129752774959212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1044912086343876620) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 123156980039726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 137998642118676) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590605) (lf 8560181045397803286550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 900809545336029200) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7895990176750040891422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 1130512371275055172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800691) (lf 107757508788280) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551816850382935736334) (lf 918829992434565166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1152998479547695112) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 129749620555856) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 1134986279256981520) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 85221278613512) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 78071231807502) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 3162467) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611218065) (lf 112162400469046) (lf 11611218065) (lf 11611218065)) (node (lf 62127843418129) (lf 747687708499165220) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 891802890870915108) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801122309) (lf 1335360) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953542185) (lf 9298167906335885885470) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1062958374113345606) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365750) (lf 135247849717816) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 417827) (lf 10939662400) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 7527091336166825705524) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297)) (node (lf 141304291885280) (lf 1108013059601662040) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 698136016963354636) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 81369766494228) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 17043571204107) (lf 3375473) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130511269750145062) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792527921232) (lf 140748494864420) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 47832446984211) (lf 917539) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 7896107275837910876200) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 17181925456) (lf 778267) (lf 778267)) (node (lf 1693418338862825528) (lf 140753863868472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99517145063557) (lf 9664200720) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 954863184077553718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1153030365385375752) (lf 1925349) (lf 1925349)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 6641611572038928285712) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 8265096220299510841420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1153011673955860492) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004103) (lf 3457357) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884109) (lf 117659287601196) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 85221681332238) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 747680007421476886) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 16845045816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576181) (lf 1062940778772955174) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 963862690173468712) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 810742498443296812) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 1108015258624950299) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 1153051260133146692) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 1143993478645547024) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 1130481580922486792) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 140746884251660) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (node (lf 16040845455) (lf 1130533258775068692) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413930598604) (lf 140747555340310) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731940489) (lf 11275624488) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 810734798640676894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116164759) (lf 1044942876092203076) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 1071964470836232248) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546511) (lf 98960543318068) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 95665028333614) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 6124994647185017716744) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887615) (lf 17180590160) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 99135754491495030974873608) (lf 137997836812296) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577781927) (lf 1044913185855569934) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 3342691) (lf 112709673787531) (lf 112709673787531)) (node (lf 11678318736) (lf 12214730806) (lf 11678318736) (lf 11678318736)) (node (lf 62128917192721) (lf 882795697320525860) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 1098968476816965668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1243039680132456452) (lf 13423370312) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 516157) (lf 8264925063722461151272) (lf 516157) (lf 516157)) (node (lf 6510288981) (lf 140754334302278) (lf 6510288981) (lf 6510288981)) (node (lf 9372058511608756486326) (lf 135247849783352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1008905279020466228) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 1044909887320424456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 140753863868504) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 11274813480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 137998104985612) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 140747420925972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750407) (lf 3539313) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 138551887888456) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 91269867700262) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 9076861023945032040484) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044239291965458) (lf 16912449603) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564851) (lf 7896125290236420390952) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 138004547862616) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1153030369411907652) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 117657408552976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1098953083654373384) (lf 1925351) (lf 1925351)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 9297942718657935556624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 1008922872280514644) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 76971183112204) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004101) (lf 3244369) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 139649520484396) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 1130533258372415502) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 82468741251094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 16912449648) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 138004547862584) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 1044926379995103270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 107213658914856) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 9371846803936382615596) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 140754334613612) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 140750776565830) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 9298059812248247402512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259986953) (lf 747682759421771784) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1153051256375050252) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452239) (lf 116560312827956) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528078) (lf 738675561106538518) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135037413527748780) (lf 9003056025554968707094) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9371765731446508404766) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108007568553951430) (lf 1130534361507938372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 108857557303352) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140077751713934) (lf 963870386754863158) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7822320302841473335342) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 738665109437841416) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 140753058463824) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 109961766567966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1130533257969762312) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161895) (lf 738671708118220820) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552835717) (lf 3342697) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 13690830912) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 137999715794980) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 891802891542118436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925125) (lf 14227767363) (lf 12147925125) (lf 12147925125)) (node (lf 1007677) (lf 7527091329569755938856) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 138004279394384) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 1099005860212703288) (lf 7986815065) (lf 7986815065))) (node (node (lf 55528894341157) (lf 963886881576763476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 9298113875234985246772) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 882780299124572168) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 1153055660595642472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 117659019165736) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772246155) (lf 137998105182220) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 81369766690836) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3375481) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 123158993305676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1062940781927301158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 91264834273318) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 819744752982736926) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 954855487496159272) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 17181925464) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1071964470836330564) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113556504708) (lf 139647641436176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 963886874261880896) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1062924286098604040) (lf 1990891) (lf 1990891)) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 7822176171160722800656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 138546787516480) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 9076861008551869251592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992677) (lf 95669054717996) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1098959680724205588) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 107762541953080) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 140748628885542) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159239) (lf 1144003926154002462) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 783720897457799212) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130538761970434152) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1062957271447437380) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 9297969740255699828752) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1153029266142167052) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142112669538808283150) (lf 112161863598126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 85222083723284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 882787995705966614) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 138005219033144) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 9076861025044543668262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 95661806960675) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 819750793988456494) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 630578718380752904) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529086) (lf 9003056051943247773766) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 9298113855443775946768) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 140747018272782) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468585) (lf 139650057355316) (lf 11745468585) (lf 11745468585)) (node (lf 44535388905489) (lf 1130531059885998102) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574767) (lf 9002758795676143108132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 9298113863140357341214) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 108862053744710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 129749620490296) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 116559171977280) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 9298167915131978907694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 7305658325498614562824) (lf 2089183) (lf 2089183)) (node (lf 141304291885280) (lf 140753863868496) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 10604118046) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 1130538755527983112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047028777) (lf 882786895388934164) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 3211631) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 16912449600) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 91269867438118) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171752) (lf 1071946878650286116) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1008898681950699560) (lf 417835) (lf 417835)) (node (lf 778323) (lf 138005084799056) (lf 778323) (lf 778323)) (node (lf 7852466233) (lf 1108015258624950328) (lf 7852466233) (lf 7852466233))) (node (node (lf 99517413531813) (lf 95667175669776) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 954863182198341686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843811) (lf 891787498916200456) (lf 843811) (lf 843811)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 774698308261478416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 918844282663174216) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9076437672385918910476) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083120300036) (lf 3244363) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906349229) (lf 109962706092076) (lf 15906349229) (lf 15906349229)) (node (lf 100344827885064449117683724) (lf 1130511268139532302) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930667) (lf 747680005273993238) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 123159664394326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653364932) (lf 10402529336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329300533) (lf 8560181054193896308774) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118208171532435) (lf 900812295390167080) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 1153049061109858372) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 9371765723749927010320) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 698134917183275016) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1062926485121794060) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3539287) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 11677859886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845511) (lf 1044920335634071572) (lf 16040845511) (lf 16040845511)) (node (lf 139104127590573) (lf 82469278318614) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956873) (lf 900827137522073616) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 138001863278660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896951) (lf 107758045659192) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 900815587818078254) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 639585917635510280) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 130849266401360) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 9372080975723843518480) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874249) (lf 74775045734408) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1044913185855504398) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11678351528) (lf 116560447045686) (lf 11678351528) (lf 11678351528)) (node (lf 62128917192777) (lf 1130494776941264932) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 90165322645540) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1243039678052057092) (lf 548928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130533262130511942) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 17180524600) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351843) (lf 139648916504640) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 8264961099116549947444) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 882780298319167496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249059040) (lf 140753058463832) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 95668786282536) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 1130484879725854732) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 1044916484390191124) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 17043571204103) (lf 3408241) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 891803996086911014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1044925280483475492) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327047) (lf 1335408) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548459) (lf 8265042157312772997160) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 127553751547992) (lf 680011) (lf 680011)) (node (lf 1693418338862694456) (lf 891820483728162884) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 125906229469349) (lf 109960827043856) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 9298113876334496874550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 74772696924168) (lf 1990885) (lf 1990885)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 954875278705459276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 747674509326467084) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907717) (lf 3490125) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1044920335231418382) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722662957) (lf 8560036930209727168534) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 15033303136) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 127553751547960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 1098969576328790054) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 963877533915988008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 1108015261108060268) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 108857557385286) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 7527172381168909221904) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 698139315229851656) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1044912086343942156) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 12080119860) (lf 11745419407) (lf 11745419407)) (node (lf 130856783528134) (lf 1130534358286712852) (lf 130856783528134) (lf 130856783528134)) (node (lf 1135037413930598572) (lf 1044917583902081046) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187981) (lf 11274838056) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161190) (lf 7822230222052832739358) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 1130531062973005892) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 1107993268392067128) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 954870335466537012) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 1135002771931004974) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 7305586267904576503816) (lf 6376054815) (lf 6376054815)) (node (lf 141304358756543) (lf 1062977062656868432) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 3020251147) (lf 98966650126366) (lf 3020251147) (lf 3020251147)) (node (lf 99135754527527676485877768) (lf 1044920334828765192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 9076861011850404134926) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 11544101008) (lf 138550679928886) (lf 11544101008) (lf 11544101008)) (node (lf 12396716473473078755400) (lf 891802896575283236) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 140748494667812) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 13691543628) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 7379508369780556333096) (lf 499763) (lf 499763)) (node (lf 5973385289) (lf 10402594896) (lf 5973385289) (lf 5973385289)) (node (lf 7986913385) (lf 17180590136) (lf 7986913385) (lf 7986913385))) (node (node (lf 1351717) (lf 112161125695564) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1135006070465888308) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 1062924286098341896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195139) (lf 140753998102616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 109962437656616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 882786896194338836) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9961376916589078724614) (lf 3359091) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 137999850078246) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238822162438) (lf 17046986878) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 918826690477129768) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 138004682096728) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 107758045757508) (lf 1040507) (lf 1040507))) (node (node (lf 8412526040113757855906) (lf 123154966773776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 954873077803057216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1107960283043332104) (lf 1990887) (lf 1990887)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9371729694952907980816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9298167936022699835476) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 76971719983116) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049810447) (lf 98967723868206) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 1130485979774369812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 82469278122006) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361882121) (lf 3473791) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 17046683760) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 130852286480440) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 1062940778773020710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10067542152) (lf 1135014319756378152) (lf 10067542152) (lf 10067542152)) (node (lf 138551150149804) (lf 8265060173910305767468) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 1130538762373087342) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 1044943972181147718) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 918813496337596432) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852101) (lf 1130494775062216712) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 675618014800035854) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 747682760361295894) (lf 130856783495310) (lf 130856783495310)) (node (lf 1957999) (lf 9076861016248450646038) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008893184392560670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1130537660042870852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 1044943972181000248) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302673) (lf 963877534855512118) (lf 1302673) (lf 1302673)) (node (lf 17114325167) (lf 8265042160611307880494) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 738665111048454152) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 1099008059235991632) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1130534357481406472) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161893) (lf 8560027921910960783380) (lf 7584161893) (lf 7584161893))) (node (node (lf 774698310208405636) (lf 3359083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 14227767360) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 90170356072484) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 891802892078989348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 14362001443) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 7822239234749645635624) (lf 516147) (lf 516147)) (node (lf 761939) (lf 129752774836304) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 1108013059601662008) (lf 7986815033) (lf 7986815033))) (node (node (lf 88253503491431971867082756) (lf 1144037461594194016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 140752589668572) (lf 882780299661443080) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293443) (lf 9076870070726705397868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 1044916484390387732) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 13691125836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1130533259983028262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 91265371144230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 89620801388574) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 9298113868637915480104) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1062977065811017832) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1098986069003206724) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 711647910256951312) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 116555749425216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1098953083654438920) (lf 1925315) (lf 1925315)) (lf 3293453))))) (node (node (node (node (node (lf 155655) (lf 3457297) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 139646433361984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1153051256106614792) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 98967589650476) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 140754333827084) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 9003056024455457079316) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 3375485) (lf 10671480971) (lf 10671480971)) (node (lf 846776247694688404) (lf 14227996756) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206597) (lf 138001863180344) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 882796791798988838) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642887) (lf 774711505823563816) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 7379481350381815316524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 140753058881640) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 1098986069003272260) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 7379517363785671557136) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1135030259722092640) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 891789697939456012) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 116559910174766) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 137998641856532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639725) (lf 891795194960723990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956877) (lf 13087408144) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 8264916051025648255006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 17180327963) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 1153051258119880742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269899) (lf 95668450885678) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 7379517380278345973806) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 630578720528236552) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 9076861042636729712710) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 9371900831738748370960) (lf 11342749833) (lf 11342749833)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1153029266276384782) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 3514795) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745468561) (lf 12214337590) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192781) (lf 1062934734277804054) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1153012775078117412) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 9371909846634584522782) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 138001997561926) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 130849266335800) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 319523) (lf 117658683621440) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 9371954891426951331886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 747672310303211528) (lf 1826975) (lf 1826975)) (node (lf 17249059068) (lf 1062977062656868440) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 138549069316126) (lf 15771984011) (lf 15771984011)) (node (lf 127556839325832) (lf 140747891343368) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807456308923179341512744) (lf 891794094777892884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891648401540) (lf 3244399) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308920467) (lf 17046683712) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 137999849816102) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 1098968476817162276) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 7527172394363048755240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 138005219033168) (lf 778315) (lf 778315)) (node (lf 7047159865) (lf 140753326932024) (lf 7047159865) (lf 7047159865))) (node (node (lf 95119098552453) (lf 98965710602256) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 1008906378532094006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 9297933711458680799248) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 7896161336625625464904) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 666609716033650700) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907719) (lf 3375437) (lf 9731907719) (lf 9731907719)) (node (lf 15906218125) (lf 112161729380396) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 1130512367651176462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 7305658333195195957270) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 14362214486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 16844980280) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 91265371340838) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 918826688060915747) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 783720900679024684) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1099008061853302892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 9003074065242245660740) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 900799095143661584) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1098955282677628940) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3211609) (lf 5033287691) (lf 5033287691)) (node (lf 11745452199) (lf 138550143057966) (lf 11745452199) (lf 11745452199)) (node (lf 14966907023) (lf 1130531059751780372) (lf 14966907023) (lf 14966907023)) (node (lf 130307497500845) (lf 1044917583902015510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187983) (lf 10940039198) (lf 1187983) (lf 1187983)) (node (lf 135802505322663) (lf 9297942726354516951070) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 107762542116932) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800679) (lf 1044942872669356088) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 918829986595995694) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 9076437670186895654920) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953151) (lf 134148203937872) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 92369580261406) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 137997836746760) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1107963581578215438) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 3228003) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 95669055717520) (lf 117659958689846) (lf 95669055717520) (lf 95669055717520)) (node (lf 53331750363153) (lf 90170355810340) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 90165859516452) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243039680132456466) (lf 13422362659) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 3825639465) (lf 1144001175227334686) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1130534361642156102) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 127550328864824) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 139646432993344) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 900818886352961588) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 74772159856648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249042656) (lf 1108015258624950360) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 98967321215016) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328511995280900106) (lf 1130494775330652172) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108541542568) (lf 1098959680723943444) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 123158724870216) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 9003056033251550101540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447049751) (lf 917571) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 9298059825442386935848) (lf 1548443) (lf 1548443)) (node (lf 1007691) (lf 138004279394392) (lf 1007691) (lf 1007691)) (node (lf 1693418338057388088) (lf 891820484265033796) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99517413499013) (lf 112159850332176) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 1008906379606097974) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1044909887320621064) (lf 1876163) (lf 1876163)) (lf 3178761)))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 783705504295010320) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 1008918474234003532) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 1153012773467504652) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3539277) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 11543642156) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1130531059349127182) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 882787994900561942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 138004279394360) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 1107976775717748774) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237141) (lf 1008898686447255592) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 1008900880973955116) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1108015258960576620) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 1044943972181082182) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 7822320286348798918672) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 698140414741495816) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 1062926485121859596) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (node (lf 122059348295822) (lf 1130537656821645332) (lf 122059348295822) (lf 122059348295822)) (node (lf 1067481769849749676) (lf 1062931982679998486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187977) (lf 11543085091) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161174) (lf 9297969747952281223198) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976533143) (lf 1062957274601717828) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260727) (lf 140750642249784) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12819095695) (lf 1008905283517022260) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 1144009971319963694) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 675614716265152520) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388959) (lf 1099005860212703312) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 3154468875) (lf 100066161770526) (lf 3154468875) (lf 3154468875)) (node (lf 99135754527527676485861384) (lf 1130531058946473992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 1153051256509267982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3211625) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 1130512369127571492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 882795692287361060) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408787) (lf 13690830915) (lf 14295408787) (lf 14295408787)) (node (lf 499755) (lf 8264952085320225423400) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 16845045840) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 1062977062656868408) (lf 7986913369) (lf 7986913369))) (node (node (lf 29140078370853) (lf 112163273179212) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 140746615619592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3219847) (lf 9076861061328427384936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 112161460944936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925323) (lf 1130512367516958732) (lf 1925323) (lf 1925323)) (node (lf 128108407095464) (lf 891794095985967124) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1044926383417786406) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 882796790993584166) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965446) (lf 17046683715) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 9298077839840896450600) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 138005084799064) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 1044942872669454404) (lf 1007731) (lf 1007731))) (node (node (lf 8412490009117514285188) (lf 9664593936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 954875276826345536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 140746615816200) (lf 1892547) (lf 1892547)) (lf 3326217)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 810727102059282448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 1135023662652325972) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1062926485121597452) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342585993) (lf 3391829) (lf 11342585993) (lf 11342585993)) (node (lf 34637770711055) (lf 100067235512366) (lf 34637770711055) (lf 34637770711055)) (node (lf 990904631520952460) (lf 738675560972320788) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 1044917583901818902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 3506559) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633258023) (lf 139654889193596) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 138004682096696) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 8781695105466144456742) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 1144006675268616232) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1008900882047959084) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130538762775740532) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 1062958370959065158) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 9298077826646756917264) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 85221278416904) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 738668409583337486) (lf 7986798631) (lf 7986798631))) (node (node (lf 42332338626571) (lf 3408225) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 1130494776001740822) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574827) (lf 747687701855387684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 7822338308443889827870) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 1130538759554515012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 1098987168514752568) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843359) (lf 1008906383028650038) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 7822338317239982850094) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 8560027915313891016712) (lf 1827031) (lf 1827031)) (node (lf 9445881521099197104318) (lf 1108015258624950352) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 116558836432926) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1098963530357309448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 747678907372978196) (lf 7584161865) (lf 7584161865))) (node (node (lf 918813498284261508) (lf 3244397) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 14362001472) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 1044925283906158628) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295670933) (lf 14362632278) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (node (lf 761931) (lf 138004547862608) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 140753058463800) (lf 7986683961) (lf 7986683961))) (node (node (lf 88255274378863047984037892) (lf 86871082516496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 9076897092324469669996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133315338247) (lf 3211591) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234445) (lf 11275206696) (lf 11611234445) (lf 11611234445)) (node (lf 59928551710789) (lf 1062934733606715404) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1062930883168305172) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3449251) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 138552156323916) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1130537658029604902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1044926379994841126) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 1008898683024703528) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1107993268392165444) (lf 2056435) (lf 2056435))) (node (node (lf 30239724216359) (lf 9371657637358869921808) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 1135023662652096576) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 140746615881736) (lf 1925283) (lf 1925283)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p36075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220a881c63d0a42104a19dc8bb0fe90ce619c83730675422e0e2908aa1f3071c87c5101906a43fe47c8800a1fb071c115820721f7291404450f98c6a018c10450f7838e04e418b820902ea20dc188c8e910290c36188836b061943d60d087750b5e0ecc3d38fe9035d43ce2df84170a7540e603d9038a093060c2e1853e972b0ef48244b91972a2f541ca8b90972b0e3c1c5838d172907ce0e6804703e51c9e1d285b121091c8e23884b68d771c9c2f687228d731aec2f586b8a1e31dcc2ce80c520fa1a7c13c90ef921e211e4788846a1db1c1c3858bfea1d712f425a80b90225212e437884aa1d3094c15550e78a0a163a872c0b101b9438e3788720a1c30ed419950dd8c06009286cd0d321ba43647d450df8bd217ac36c50dda1a63d0a86dc62509361aea86cc7651f6d3d1e7a18f470db63d1286bcfad1f521b6c7d548db90c2236a86ac6252051434e8698faf0ec63d02869c7670ec23d22868c0b10225038605880e0a19f1df43bd87c88ea31bc4392474d8e9a17d43a848ff839e0886329822090bf0d9c437885e90af23fc42b50cd8c961eb43a550cb8e961d24198853ca19302c406f50c7834e037a862c4e30df9430e0e8825f004943063d686d8a153016c85450bf8632082285ec01b0c0942ee32090b987a2104215cc2b90f661b627e8cfd10ec61d847a94fd19ed21d9c7e850b787a2019c20950b585ba0e1a859c7590eae3d3a858c1cf0c9e1812857c209148b3ffc3f74a258b7612da510ca45144a1c145104a458e0e1c2c5224827810e209c856c9050fe142ae7ff88d49133425c44c50a987a2104404390a790fa240c3f74915922a245c44e50a589f6228648688ff11413fd63b98ff4a147010c20450a18c0a1dfc37b858ea13f190c337509d838a40c40f1490987460f123f1c9090fc622fc2e848fd921a1db43f2c7e511f9426e1c78786a133165c3c243e9879e0fa284bc90310f942562bd858d093d424e18c8b5883bf07140ef47878ee61e1a3c2c7730f0942463b983930f0d42363bf908ca11f0f3c305843f07d11fee3fd8828a11b1bcc2c7508b85e2183401b81e0a1131c6c3ce50878306170c0dd40e78b920efc3df40e381c6003c07350858abe1742841c5a507de127a840c77d0b821d143de4fb987463ee283fc7170e22181283ec3950d3e1e2a83dc5d30abf0f24248c8c5118e21aa246c48d0abe124283cc59d0d2e3fd283bc52720eb22a440e479f8b521e7a839c4770f02171436587bf06ea1a22838c77b0f3a1e7c37886230c0941be02684048faf1fc43eac00b0fae1f5279cc5d30f523c267f388bc9d370ef43e04e498c3e100a71ec60d03bd0026004811d00ae016402a80531d2238f47a58eaf1d361d9c7564009823a016402d80550012392478482b500a63d2c79c506d8a06141c2c750438b96070a7a5c1cf0c92090c10e407f8c3a19ba004cf4b07b2047403f805900a600240038001032e397c77d8f0f0ebe1d9c3b28f171e223c5429c86510c3a1094337845904923c1c76084f5208541ae2d284a2a0c70b7419a4fb9871e0f227a5d0630662047402a8f4b1c86393c3af8e4a9e9719540e78053056a08741218fb91e823d0c3ad8f4a9f7341ac7d4875f1f7141ae3b3875d1f61418e32a81cf023a0154029904720c6087a3e0c77d0f813ce67cb8f390ece3e52834c3d7039a013c01250678b4a163a831c2b51c96418c721480f920a203a471c8d51206238a832c62d009e101a43cc8bb10f120be48288268fc31f84417506384861d9c72650618486087a05dc1a70175417e08a81c285670acc1578386a0871864178904307d522c647488b09c7b38f415a8e90a0bb1684828c471093d206682888188fdb20643f688bd0ba5416e2cb8af2a0b31df4110864f0ca61f0282bc653043d41560e78220a0a706fc52c5051922e22f2827c15702ba0092826c5a50a1d412e81a85d2a0931df42e286d70f7d411e0e78655044141162d0849e8ff723e43fd504382a221dc408c8e91021237e47c88dea083168c57f503f8de21c7a81ec77b0f3d40ee4828872a073195410f503791be23e443a48a5922e2292422c90b108940d67f888bea067229448b89069157231c45548a98fca22a2818c879117620b2817c5a9094940b6439890511ad2eb61d383b1175940ae38383930f1140a633f86b4a04f23bc37350258c8a19b233bc5e90e9519d633a85e90ced408e325874a91df245448b88ea82c305841fe85168fcf1f9c47750219fce241a80fc33d203b0dec161501b83a2074c1c3501988ea163a80bc77b07361ac43d0500587424012404d00907891fa63f48808925b2194429c90b10a50f6e1ed83dd0b1d24ae496892b0049405626e85269fe73fcc37550138d3209e2808c2dd2019403e1c78af2a01b09741cb8386a0171dcc1a68707078a1e1c804cff110c9401e0f282d2a00b0b6419350038c521022800c8251fff240c4184ffd817a047a465c3cd079521b649083c50fd71fac43647d38fa6232c2f34ffb923a21464788850909b245c4264ff989c214427fbc1eb049d3fd6373878b1fe723b47f8c90b12113fbe0d083a5079206c47f6c8631fd7245c40c4fe9923e208646388209fcf245c48a4fe587920f3648a891710c50f2e1e683530795175e0d085b1074a06ba2eac5d70ab617527f1c6890702163a7f0c4770969) (ReplayFast.packedGroup 6 0x1fd641d8861110e1052207c91710b20d9a10fcee3043e103c03d806f1b7a01e40298ec11d9a08ac7458317106218fc7748ee121463b5c01780890fe21fd448288bb10e620e488e8ee71dd61874378914aa147191c8a1483184560c5c0e38647041220c448187ef011200bc8a18ed6881f087c2078ee2a07304e427a803902a1396e09a829491d316ec2ee48158de21d22207cedb081e01b476086411d9a01ac745831707a2014c40a440f9b7a3b6c029840f00ee3b040cb8ecd0456396c0158750881f36f47668edb00a63a2c4748ee10a3a40e41e8840ea0733b043249164881f08ac20748e99d163b341e8805304463b8428e82431d82103e32090a305670c5c89e421f9dc6087c6de82b30c8e1174770824d0ce6187447442b3843e36f47718edb0566103a474cecd10031d9477342b39d9a0acc4008ee0856701941594517839e40e2289c5130aea145a31ec0670c792056770851d0826220c474881502ea04e488950fb87ae1022851d12b082520063b2875f1dce3ba430ac61d0bc3191433745058b0a15fc29d42b387a2088c1228ec1038e190418b82b304111046439890500ce2002207c1991d150ace41d8861110e104c28e8ee0843f3b8c2078ecd0a0a087c159822b21450ace208821f0a0a43ec74585e11dd20acc04487f5117620e404590a28bc30acc32383d90bc2177c29c842508b23b5c30a8ee70de21d3c18983311d8201648b550fb843e1414159805701121fd445d883920c2428e76086470c0e44fa830c5e10bbe336e18b820890fb0f5c02491348a0b21f48a6850510fb3b6c7668cdb043e181c43e80050056396c7708e111d82428c8974e118c9219ba43ec05b011221f43fb91611d81336e12190608c7b18f4895808a893311c425d408b838e022a159c499220d087e159821f1c2245bc8a64cd98cf21a8210fc2b3043e4532157c13902e9087e15981151dc2087c774875f1d99087e32481cf04460874157821f19b633648a8828b05a91416324822300fa4592159c2b30823016402a916d1d810ace1598ee90a0a3b0487d9107082143ee2828ec122463b6c1598ee90932104687d863f038e10428b5d0fb041114168918edb22de38448b584998c8e0f6466d8cd9004e00bc0158ed71cb6187c22c84070812126424a84250a0a457a8b5d12322d63b6a8b8c3d90c3e012422c84070812126401284e50b1d45be08b916da2d238fa8b5c0890486455c76b86470fe224147708873223a01fc7735169856a3d2a8b3c5f70bf20092891c05b05663ba48b38ec122063a2c891805b22ce1d44760510387a20c84881913d225744ac4425167881a01f4324824322cb19bc33a861f08c5451e1ec861b0092116489ac49b080d0ace1598ec1226a3b6c8a383d90c8a336c66c8027005e441c76b861f08b21094203852f0a6a126424a858ea28f3b347708059228e02228a1c61f2285458e297858ea26b0acc830cec100b23b848308ecd00b244d28afc5bf0b1d44d604480052146448c74550a380b20c5c28e8175102a23a4851487d80b21d4685d913510f90ace3228cdb19b2073c8af8edb1dc2090c10e821f22ae0cb41988ed71d160f3c017805701121fc448288730ea244741f58ee709de1874378871f07320aca8afc1cf0c8a016c121821f06260cc4745916301120014770851d02ea2054474888322bd458e02d87f722c32184443915fa2723b948aec6392171456e02280dea2b317143e05151865a0cbc1c3441184120c64766440f9dc61044207514f839e087a208c4110c8e088c77091571dae00bc8a88ec100b219bc30e914f1dcd45462088ee10c8e45428abc64722ab11648a9c61f0ce545460e78223043a0ad471f80552282187c30e8ed71dce00bc8a7d11d215a02128a6cec104563b3285fc00301ed10462088ecc900321fc85d427f808a04d4059827f01b9104676d805b07a2088c1158ec1039e192410e9139056a0a5c7728e3f0c72104443e8881120623e43f7880101ee000c042408d838e0164045c63f217d000604580010119450e22c866ca23f447c359440f9dc6103c8a18ec11d9a3b8402c808b228f1fc448288730fea22ec41c80590ebe1d947758ee91dce1bc430e914b06260c5c8a385391d15452e0e38647041218ec77287ad0cda105c3a45143a2863b328a4c265070d451e32383d9084a1d3c22c86f11dae451477350ada15a21ca8a2c02f22391d4601783eb223a13bc773861d0ea1450e77087651dce18748a0440f881e3b8a8a0c649227f090c337513d838e190410450af838e0c5c857808aa27722148958206881f3b6c2078ec100b6022c830c7f710c2221c85d440f9db6016c770808b0fee2184443863d1dd219240e7840f1d160cc4830463d87a218f428d8412881f0f4428e840ea2730adc7a55137809a067288dd11b011144d648191338fde0222898cee10ece3b32897c1971d1544b6145827f070d44ae45d8838a25317ec36c5127a172449684b88d4a24700ac0cb8e5aa2431ad488fc5fb0e3d44761e7861509e60faa88dc7f710c2221c85c511987a2103a851c3d11106103a2a1c3d908b6428a2a0c5410afa150a88bc4e10a7d445637886290c09444e0cd8e5aa22313d41f55105a20a05d2801c3d72005443e02b8175000a0222886c02f0111442e02290c8a2130c8487c5107805a00a470851058622)) (q (ReplayFast.packedGroup 6 0x44ac873468389d61be40a2428380ca3b5a059c2830d0602ca8efc5d1108222fa8eec40d0971476e16e8306a3b3194c10e51d785ca43128eac2650c09474e2be91d18b0a12ea8e7c5830b1a12da8e6c50b0815472e2f986b2a393171c0dd40b3816609a28e3c643238b186c337508f8906423a8c8d19109b10f9e27a83e6a38711c424e51c187720e1a8dfc5a30f3146f680988e8a377018c66d51b98dee3b9a8dbc59f0a1d46d60b487d4a24b42e436f9124a367425c85d51b18c121b8433351af8b4212720acc1590289439e01a90e6a35b171c1db81baa3570da419e5197a32e03da8d4c043234f187c20351a58a3a20028d1c88306220aba8d0c31721f9467e25d8471233b02d406f4245848a01b405248158c8a20528cdc37b066546661718144a32f43fc3ec51958b4a143c2c2849e981713d46055193848201b483e5191913621d28bbc06d22ed463e3129162a31b142c801518b80de40aa8c4c5c90375335e23a80ba99ab335466b858ea03f0ed480f516f890a0fa2895d02d2205448e881860b0072235c81d83eaa22b3fac0d751038c16199a880c64d084943f685d90f1a25644f2873c485211d422684490baa197189420350b38afa161425b50af81ee44041035089910e20ec103507d856e41e6327821ca02715cc80950618b761c8a82cc655084940ae3238424a02715dc25b500587b6448a204c3d708113f8e32990ca9dd3016487e4e3d845642ba48bc77320f1242e32590e6920b18e47744903872a43c247cc1cf20b123de3c08fe291eb0e5480948f18c863baa46ec06320c1234e1eb911491a3019c88142b380ce0aca467c7552165231e0e28e3c918b1dcc83e48bb8ef642220b0c5a502c106ae0d081aa836306840d8478d8ee61e320f1c1c503c507760e281dc83c307140f043e5879e0f921f3c3cf07cd0fb61e783ec91730cfc80241af834206ba0d6c1a10359082e0e3820a840b071c102441387a2104a103c1c7040d1e963ba87a48f571dd43d547a78eea1e9a45bc77320551e263b98788882b0f4420a478b8ee61e2a3d4c7750f5121be221916e904721bc411480b90de202a42dc8c710b5225646388c490c3231c44a47df90c21f7a3fbc8610fed1f7645d87dc910b22ec44248179176205a3fec8bb0ff9224e4788892911723c4445483d91e220f2403c8f1100d22d648588b49083242c420483f921620fa448c90b11211bbe48b86ee8cfb245c33e485d922e217242ac91710a911be47c846e8fb723e43ed489b91f2226a3fcc9050ff11f4648187d08ddf23d437748b591ee1bba33ec8dd0cf9179e46985e6916723442f3488d919e179a2b8c8b90ae12176459857090b722dc2b84841916a15c2237c88d08dd0d9e42e8366907f216c1b3425b9082096a3edc83f04b5002e3ed800a8fb31f6400547d18fa2002a3eec7dd00151f7e3ef800aa2431e3c3119120a30f17ec35a515d80c2457289ec067227943163bf90c4a177019c85d50878346421a3cfc77b0f3d422e119908aa0df0f5c8374e4987ae3922820c5a1208105160d281448dfb1dfc37e426983a209a23ddc77d0f751ef63be87bc8f7f1df43df421d839e087210dc1cf043507ee0e681fa83f307340fc41f5839a07d20fbc1cd03ed08660e78218880b0f5c202440b87ae102a344c7810d111e763bd879c8f371dec3cd47998ef61e62212c3d908490ba60e982e889db0f7427641bb834606ea3d0c77b0f41101e1eb840688070f5c201505780ee415a745c5c51d1536f63288dbca2d301cc8b4508187724202073c77d01cd411e03d9046a0cb0f5c83250178b52405a8c2c4e10a75460e0bc8024a3031e543e5517f8caa45f603681cf04820ad410e517b88f2163a8bcc577097545de12080a4a2eb04b4089511188864442149c293070d45ce05480f6a2df00e4888516d8cfe1aca43ec62510f940461da9010a2d706cc089483b90c220ea66dc22d19b5459623a84a2a2c711c42514ee78c963b9a855d0ab0ccd458632587ad21cd453633f8fe0a0af073c1989056a24b4494333514b8faa21fa8a1c5850a8944fe14b80f6a277171c89ac471096944c627d912f917e227e485889ea24f04bc0895111879e182c8884ed787a23b5a891d08d0b1e05042765113851e0b52883c2c501b943de09e858ea1cf44a43a450bf8a12439a1f5c3cf07d508260e3820899b7071c31a8cda9e730e641c34ee9838e4574151913a9dcf1eb43a44ee5822e021a110c077039e0cc4110421fa262087a771c63321713b8601580889db704240124ed78a3a104a766c633224d3b06340858e91b71fdc46d86669d171b5c74d4e3fa15a022229ac53522c512be257858e9b7b0f6403c85390849239685f8082919b19e436485e711ca2414466480180c643da3fac5a50a21087e7668ee110021fd47718647043e109c6de861d1dd510260268409080e142425e4dbd9b7a3b8c3fa821f1dc211148518ed691cf16bc79c47f59d9a3b6c4738ee71b7a01b47608641038e01a471f806b1d16014c1e88ee3062e441c32186451dca3ba415185210fe9441e7738dbd1db6087c2138ee31dc210ac76b861f1dd709343384ee79db6087c21c8ee091cf3b6c10f84271dc63b8421c842b1b7a3b5c021824d10e704dc05247f58fea082a25ec4710b1d12e625c857f0979216607b87ff92061ffa418c8f911cd) (q (ReplayFast.packedGroup 6 0x3af4892911b0fde425c7d3886f1c0a395402a9191223144964378e05084e10bc9078670a23721bc70280551dca38e488d8ef3005a022288dc86f1c0a08f4143804703ee18b48868f90a15317ec2f587249dcb00a402a8ee49fbb04bc1694d97801200026c9c04f21f5236e85c8fa690bf00a4318811d0dbe236c04340f781ee0782001c00323c1216615190548f1b3d943b18fde8a6f18c48924507809a4632257c61f2439102625484ae862b049c87242a185e6488a137c61d0cd9000e90a80031f7d054630c83e880073f7488d82431e4a18ec7b282491de621bc70280031c7200a40a888591b2636646ca8d97023a45ac89f90a9010e38f472a8fa70fe21fbc75e8075207620bc7ff902b22e2081c10485370a6212a47c8829b05420c542c7861f0b22102474482f103ba0784137861710be3f7c48985070f1a39242d4812f1475446e42c80031c7221bc7028fbf22363f3c22592050c3e3f749088b591f4d488e30b81e0a40b3efc71c886f1c0a3e4425084412409446e88d8ef31f7e45ae213886f1c0a000c71c802902a221647ee811d010e1fc481d917122d63e428b8c61922dd446e4378e05000638e40148859242a45c431786471f4e0544437911b1c0945c6310866ea2d711647d3915d8c7242a6014811d21513d2e0af830a9dd311cc3444b598c8e19c2472c2dd066d20ae242812f140505464378e0500b2015479291691ca903de4158150800721bc7028fbf24323f7400182431e4a18ec4378e0500b20924779802d1eca3efc42c913f1caa04a405880f701121fbc7ff92031d7a01c48b540f790de488c70240039f7e21647ee886f1c0a2394792864922d2395402a811b24423f3c00087f10fde40ec84b87ff22ba3e9c03d8f4b052e03dc001807f1fbe44748aa8f9091cb21647ee886f1c0a016431d8b591caa046c1518207106a20e487f833b11c92d667ee863b10de381402c8f6510b204a4058922116b245c47d3807508b23e4401780891dd21fbc14b8fff0226480c0d98ebca2e33f7431d886f1c0a016442c90b92342221c75e883b036601c4103829702252d66058886f1c0a01647b2898d16b206cc8b8807102263e9c14b9088a2e302c44378e051b32365403a902b0b7e12a48b88f91005e044c911c2971dd12d660fe8f651d7a0ce418b8b58a44321bc702921988963f3a907c61f1f2144fe31d805902360a8c0438a45040d21664378e05227e485442c8e39008e483a906cf9110de38142228fce90b348347eb8027001a2164909cf2510de484c702485990de38148b48f4b1caa0a5c02a80a9022e021442c87eea41b21bc90c8e04a27f3f749068e39227e48567e7886f1c0a112c7df520988723f3a89fc86f1c0a00a49048fa7242a395402a8117010a1fc43f787f90ffe486c4378e05022e02a402a92211de6089c792807b227e3d2a910c86f1c0a00a4111862103ee09ac066847d243a3e4490fc4851f7d487622c8406a42b21bc702921d242a3f5a90ec075044621bc702822f1e4a0ad490bc655043948264378e052412395490b921b9fae486611b8f64a42f21bc7029215a2d23c94909c22b1ec9482601481172411484631c805b0052047490390b8a41b21bc702920d241f3bcc1188f64a4130154904520d9eca482e111886f1c0a08dc7eb828723f148268ae9207a14e0212902c48516cd46ce8d98f24a407018c18b8208a4030b741da8336a3ff15cc29f51fd82be3fe28fdc17d028947e631081f6a3ef13848af51f58b4a458a3f0c03b0c3247cc178887b0fc207828f9c4f507d547a628e8431082545f6321866ca2a7453c10e81f9202207da437cfbf1f9e21bc21391e91e4a0904224843d1fae3e44324915290df47a4792917d232621bc25c51d18c5a07da8c8c51d1f9d21be8f48f25048201b44378e39007a04cc052845d23c121be8f48f2523263f740cd8e8922fa39547df811923a2116c22e8f911f9e3f5c43784850dbe46428e8c06d20b216fc0cc91d10a7d47a609b91e8a3df0a1c0fb51e9833244ac7eb91e91f9e47bc0cd8e891d7a47cc7d3806f0c8e11748f38425014a3e442df804109ea14fc77984e116d208947b251f383363a247e791ef22fa395402f8641050614744418311055e0c5c7b2514b827202a401883d122960a0a8f8c1e11de547be7df842722fa3f3c2248431087a3f5c7d38f9100de40ac30f91a911e247b62df8498a3d716fc29d51e380de469622e80a4a2fb47bc034812d234a088c8f18f9123ce3f5c02180a508b63e9c7e7917d084e066475e80650a3a0a0c4418311055e0c4c7b2822d1e4a0ad410c51e39eca46948f58ef323c24694111804123da109c8b4845d0c423c947e78fa71f7e07dc32082871c7212148f191ef83363a228f1c3e723c621c28f6d1a5044604b403480a500823bcc7b291eb846608947eb91691e4946968d291e9849a47868958fd69057204441551a5825a01a47e7819b1d1244ac7eb91e71f2200e48d280411de618647b282f103c220ac408903923c1479e021845f01494696096806922563f5c8b4824d1e4a029422e8fa71f9e19040cc819b1eca3af48d28e88a2fb18bc31a917d1e49479614380dca3c7425c14191e183323af2895cfcf0ece3d9282ac635045e081a253c059045e3b82250c4a10aee129a1f3c03907cd0b06160864f20a941e616090789daf) (ReplayFast.packedGroup 6 0x3a262d78e88a463154c27f522f84a609e2462c59d118948b62de87c0a4571cd4193522982ca149a913c47901f602ea912c21521c1488e3ee88b2a31716cc8c55221874e1e9a90fc3930e1e1e2290dc1e505be0c1a48ac4dd0a921cc427f89150f4d46ce2d1839b0b7a1f0c1dc903d0f7a1efc35391b2a433079418352158d8a1ea2909c2dd061548462bf84a2a41f189487d520d90121e22904c72902ca0ce2903d0090f15395672a848aa40b215c40e51f38c52101a8f0c64f04353c9639987a71e4a1daa8d9c64b20e146867f387a8a31b13940a249018fd624028c5c7310f4d44ce33086eaa2570794184511d89c214f288dc70b0ed9429e2108604a0f307fc19250558e6619843b550318d8a40826dac5ed1b69245e2658916a04f244444a85cca043409c3d44fdf8a9a17527ebc3b30f4e3f3e7f481b09f7f42343924fa789c214327c8c59b0e0a1e227c7c567091d3d9634f8b1a9e7340843c44f258fca246a779c85b123d3af639c87a69d1f0eb4744c7330f4d22ae455891e9cab21844884e3f8c5607d271cc5110a1a381602690ca9b8b188c3908db58bf61aca6d9c1650e520cda6ccc807103d365e6cb8d9900ce01946d94d999b2e37140318db49b2f015c02c805b1d1d336e02c84390c8202248538412943f188402081f690df11748c545e58c3a427a284c61d0c3e3e3a064c03b054240c488e40038bca4784064800310de38146cc8d95096612ac2848027005a00bc0158ef31f223a2431090bf21f5142600180c909623e9c4378e051f7e10d428445e5884e14248f085e510de381401682491de5210e392871f05ba3ce2284d1e1019245a479288430a12000c4378e0509621d447d34843800603244378e0500b6210a46ec7ff070d0b0603982c086cf183401687f10fde20bc7ff88c703c241541c8825306cd236e6cb808886cf18d402c905506ce08222f2c0c9000612c42f2436785b20ea4155885106cd179690a886f1c0a1794779802d0006032424a8f2500b214248998fa7242a236a2f2c0c9000621bc70285e5096248247d345e5800603242f2884389623e9a3c6ce3f223917964378e050bca3a2401580030192125479280590a121d422f2c0030bca21bc70280c9092a3c9402c85090f1a04ec46d87ef1086022246dc003019212548d94843805e00a47c88e39016241a22f2c0c900e201d47d3886f1c0a17947eb843b0f1b000c06484951e4a3af428491a11ec917960018621213d142606480030446484c24ac07320f103263c68f65108621bc7028e5500aa12547c8802f0a12021c3f78fff0fe220bc81d85e51e4a032475e831719b623741028fd707d20a5c9078135243e38e2064c1970191142672a886f0a123812421d20d092b1e3424a429f8c1a00b431a80550fe21fbc4178fff118e078482a820905b20e4414c829f081e210c13c478d8bca484a24ace5510de38147df811b24421252284c11b1f7d125688d84950f1a3f5a24ac7ef212e142471c80c9009a179479280031b32365430f8fbf244242ec7d38459243a43ec24a84ad217d1e363f78fff0bca3c944378e051caa015431a88da8a13032402685091fae287c8c6878c943f1794792886f1c0a14247eb86351caa08bc2138ee50fde3ffc02a88db84123d942f28f2501920c5c0cb8ebc8a1339544378e05022e00a42f28f2500aa3f3c50f8fa70c8210e4284920711b51426064861f017a013487d84070a123f7c25140cb9dca1fc43fc80ca9fbf187c064804d145f11c42034a1f8c3e0324026921d08e2032430f804d08b243ec284921d017a128a064c5e51e4a21bc7028e5500aa3a240158f650456287c08a80830fe240ec06485df0c8218d47d38fd71f9e0f9c8518f9087cf00ac22291f2819339544378e0500aa17947928e8900563d941158a1f022a020c3f8903b22563f5c5178f911f7e11047e787e123e60f9c7798607090a09240648e39008e07da517ce890bca3c944378e05005639547b2822b143e015408a80830fde44ac7eb8a2f1de61fc4417800305423f7c3219097240928be30f80030c8621bc702802b00aa045404187ef212e092446d8670943f3a244378e051eca1794792822b0056395402a8a1f0bbe3efc08d80830fe21fbc4178fff040e0a5c168826b019228bc77940c990de3814744802b0bca3c947b2822b1caa015408d80830fe21fe413582871c7202a406451f190c60f22517c2f103b9287e7df886f1c0a48647b285e51e4a21bc702822b1d1200ac72a80550236020c3f78fff0fe220bc50f8fd7241e0a5c10280030c86425c81d90bb1f4e3f3c8f98f910c3e11643388a2f04920cfc8f8520f85a60b44124826b03be3bca50fc86f1c0a3a2401585e51e4a3d941158e5500aa046c04187ef1ffe1fc44178635211641541048ef3052e0b4c1688343068e079450f4d938c5a364a905c6f505d1481613788db90de381402a8459084e236a8dac62d009e454a8c8c33b010507e6025862b060a07e28b5c8a70a4544960248404a23721bc0008e04a23318b4027840a8bcb39542f2911a8fff1a1c13445e580060adc3278223043a01dc03d800d10de381490d8fa707a23af4111886f1c0a01548928f6504623bcc9058e39005202a408b80f5810a1fc43f790970ffe42e488c80f50bca46d288dc0030c9e39548958fd72272090c03d80771f4e)))) (q (q (ReplayFast.packedGroup 6 0x431c6c58cfb007a18ec62c822700b24a5c0ef460d812e31fc094809d19c214240348c5900e633ec1138d4b012e31fc094850900d2316404e8ce1005a01c466392a51ae114262c68583034e068c08982bb09690d9e04b8c7f00920f5c09480f5013a33840d281a7034601d4089802522ce0aec15a82c51b1633ec8aa8d7d04521b7c4cc40f58b1a15ec0d380e301ba012424e409d812e31fc2c681a50af6069c023809d20d203d204ec09d0b1a160c25b809718fe011c0d3812923c903d624e828701c9027603c807500de3164029809718fe027414380f4813b326408d8cc706ce027467d82491afa18d471e8d1886cf178c1b3806f1a9610c46b84367812e31fc02381cd034a069c834802507b234dc2148d4a813b16342c1809d00e6142207ac0470b1a15ec0d380e523a2127204ec09718fe011c0e6858d034a160c0d3802507b212dc04b8c7f034e011c2bd858d034a41a424e8127218d025e04b8c9901ea274404e8cfb047a177a04ec09d18b24adc07a809d18b2047404b8c990b1a15ec05e84a3034a069c1b38d7d0c1a41a4124882b1a6d183602c81fd00ea01c49534367813a316408e802900b2021c3f8903b01ea025c64c858d0af602f425181a5034e19648738d3720d2419403a846681eb027462c8029023a025c615819f19c203d46be844d046a18345228cfb00b2217c1b38086948b025c64c81a7034601cc15a91268bbf0ad4039907d256103d604b8c9901ea45a467d40f599c203d469b89d1013a316411385de93a302742f1d2bd18b1177e04e8c5900b200a408e80971932021c3f790970bbe04bc4f645df88b242ec6a540f5813a3164014811d012e3264220917110f645a43fb8cfb00b2089c043409d812e32642c6857b017a128c2c1806922ea0aec15a812d1b1633ec25a83d90bc634dc24280f519c2177c6be824d1ae210f48d28d710bc634dc2bd8589007e32c404e850f1815177e31d86df087e08a476b409d807e32c42f18d370af6162422e809d1afa35c42878229251903d60d281a72535025e04b858d0af602f425180f518b2160c07484b70bc634dc24281190346109c22e8d7d21ce21d444d84d70b964aba04bc58d0af602f425180f518b2160c07484b70bc634dc242806f07b212ec2ef8cfb023206941b7837d0b12069c4e88025007e01046588ce1012e35f4478861d1b1e0c3c28a82f709f22f5a04bc485045210fc5b3809713d927462f889d111e210fc6be45e380de010c94e845b0be2101a2efc0f518b203a42c68583232612ea284c07b096d03d6074858d0b0612ec68c85090052046405481a5257a03d4111823d04863b946708d7d0fe2183481d882f03c245c4150908b05d634dc6c78cb1009a142c0b140f5856e015483e92ad00ee352c66383d101e9142667d92b7257a3b9452280a90232015467d90af1b16177c66381c7005216342bd80bd09460ddc1be8ee50fe21fbc81d882f212e42ec6a5864d1b2a082487c85e31afa1f5409c8cb11a320ccc2848ce1049245545ad84851a6d14262c6857b017a128c8b882a11a6e1424026921c9b2b0c5c68c45df99f600a402a92b9257a3b943f887ef2076425c85d8d4b0bbe3ffc10483132575177e2ef86350c7e35f46ca8dbd08b245bc69b52bd889635c295dc7ef212e01540d281a32176352c03c81950a72000c0458d18a15f0a8c31d90aea57333ec95bc22b1a314ad62db81b0a2eb069c0d1806922e94ace304822f0ccd4ac62c68583255a12d2957c13703854ab603d921698f3211c4344c6b98d631e408b8119189531e6616811b18f131ae6188c6b023a3242955c1a303854aa603784b6a2bb10d48ae52a799f6331c6a58d191aba190421a8e3c8ce3186c33852a58a3a336a951c5ef0be20092950c3d90b0615ec2c4819b0332143c652853d198234146848d1109ea4a7e28e89daa53b06940d383d70086009294dc1cd008200927ebc5b71fad4a660c4819c8ff71fec0665297a002081a0fdc04b03f54a563f88082a52716342c184b491b700a446d529180b6104a86ec67f216118060d281a70c024372947c05b046202228b3c1a5034e459a946c4f516e14a2e41c888508294a2627a8af6a50f109c0005191a32220b2942c489088e0fa2941c3e9215a021a940c5b124d949fe1d283c69177169c1cc88ba87bb0f741ec853ca4fb1894311850c90af0f1c42b88668d0b1e04342858ea4f7138428741fb860a07ea93cc7130e32181293bc5af1d123c242e852758bea17a43924e89875a3a22939c5d5023e202e40588c8a4e31074230526f8b0a15fc29f526d836209ee40c85d084ef09ec1ab8276a4d73f9c7f583b3248e06c435e80e9097d450e2df9143097d43d627085bf082e43cc29e872902ca43d2934c3bf0f99499e220843f1c053e367c08de1089a3e32932c2110671498e1c6922e83f718ac0fd5261841a0ce2924c74524912f261a683471791446e1a6911aa4bf19643b4491b92361e9a92ec3c524b70f343d352598ca6086a92bc597116d49561298902a4a713a40a2525180e60862927c517097149366de90590669492e3629246a493062419b5247876616dc3d4524588f202ea810c4c72041490e31381f6a25317d489452418b3a1e2a91fc6f709d948f631381f4a47707fc1525239891e159c2e652378d8a1e9291acdbd097148ce2c985530b99) (ReplayFast.packedGroup 6 0x30ee78487a69873151c80a4c37874e40c261ac5c9077e1ef2618c181076e0cca616c38f1f2130ae265811e9817302c25d4c0f809a42fc907479f8d621e7a3f6c7ed0361302e868807509692f5e1df9188892f0104123819e8927124c24b858e86bb188c86e432b805e182c31980890fe21fbc81d909707d615249484127824e442a194c32b06ba0ca2363c6790d8d274602691cc91e3194c8a7483590de16fc22e861f0a8646a42d284e1097920ae2d2847123ed1f8603686532369177e311911e83c30bdc0f0453780ce14da0a8c3ef08d1025e628809718aa1d9c61f40c9a156081a04bc0c9188e025c62884311895025e04b87e10bbe190c0648c4702a230ec033809d181627423f0cc630192311c0a88c3b0c82019c04e8c3f011620e444284150a3631422fec0710329177e0649292840b314428d8c6282a3032404b858d0b06090c2ef91c7097d032604b858d0b06032412188f08193191c04b861b02a219b403a81a70346109c22c8c51224e310c04b809d0b1a15ec081820504920b1461c8c3f0fc2032461a8c5f0522127c41586b88523025c0228290840b310c04b809d040a0a441228045187230d43f08c3e840b310c625809d0b1a15ec616849f03eb121453b4151987630c402f80970b06163425d867f0bfa0a5c0fa8c3917ae027461f8c5102a20814045831718c636f461b41519862312c04e8097106620d487f81511886451c63591731859054621e815097af027404b842708b2106c20b8c4317ae054441941f5849207d25ebc1a5034608141898195186e0c5c61f45fd812e471c60784591886109c04b867f0c8e02741248c39187e0544419808b17ae318a0a8c03b207620bc0a889db08fa09ac2fe4c0f8c8e025c30d866c98170a5c5ebc9b518cd2d660cc853e948b01a425b490580ce24124edc03b0c32077a4ecc01d217927463209088937b1acc06d86b49377160c1bb837d0b121bf43c787bc936b19fc860497fa0961e2a413d0350f1509160238244813b025c413897f136a02744cc49b58446186c144819f10be011c8e285f3212a1ada0fac6430cfe186c1b7837d039a067c144804b002a07d435a9279061525fe111858d0b0623c62ef91c70975217e027819e90571e3c6334827812e027442f882b104e25fa415cc3f1056315242fc09d0446067c42f8223001a41f4478485f90be315461d822d187d26664cc8c391876089461f4291834e0a42478c5830b1a177c25d485f90be23c24ccc999046208ac665499999ca089c667497f9a2a08d46674827846e209a478cd15045e339242fc237045633da415c233046e30e2413cc550462337a338c6490ce10a4614780dc848b189c14881f6813b06640cd882b10be088c12288f108be1174413806d0139209e2c185890a7a088c1bb837d066625fc4cc8317044a26ec413851d012626d2413c58d0b0615ec2c4882719a926ee4138cdc936b06940d389bb137a00924ccc5890af6143c0d281a7194233cc676899919d123c6111885f0c3616342c18137014a01a403788f1097d25fe1118cbd044a209c65d4245936a25fc09b824492ff339409b897e936b34446528cc1034a160c2bd8589034e117c22e850f1a0a14f4684899989ea14744ed89d9012600924bfccc100c6071c6888ca50b061624052806900de322429e8d090a3a19044bf887d1a1a31c4218914a92ff3444652857b0b12143c68284f50856303a42fc223013619d2415c85f008220ac4bf8d1519be089467b497f92fe08cc1168cca92ff333c1148ce490570104021822312fe26646608ca51a2200348c98d1d0c62010c68280272222110c4389097050620ac6844999808208cc3b38cdc92ff0dbc1be8307195a345466f82f11a6632b42bd85890a1e35b427a8aba90bf088c0d2836f0af60df42c481a710be32b468a8827060e337c11282f119ee073c036929d004a34cc2878d6d09ea26d2495c4610149217e11181a5034e209c42f8233045233940e7806d253a4a84012485f8b1a06942c1857b0b12069c65d8c9f199e08b466581cf00da4a74012850f19a60f641ee8cdd09ea4a7c66a482ba32616342c19217056a12ea413c041033d17f630d86b68bc7186c5ac43e7834a069c9514367834a069c2fe85ff00490a7e03492a8833f0a249214097812e357207bc61705ee03da072d00103bd02762c6858322d244e425f40978b1a160c1b384b7033e039404b8c7f0092027422d81a7034a0f5c03780250be20d9c2c1858d097623c46be84491ae1067e0d381a5012e31fc072804907ae0274037802508b60d9c64c81a312fe04c407a892b014a03bc16289a8813b025c63f80e500920f5c1b38c99013a3384615819f18b200b408d805507ce209c4158cfb0bc6021c14f90a31af920ae0d281a7039e01ec012460d88b245f2072c0e507cf0d9c8e740e5813a338469b8619007615ec2c6849d06ce326404b8c7f034e20ac08a813318b2110402a8827010e18343f8826b207603940228cb107ce35c2413c22306ce0274670858d0b06089c67d807b104d20ae2bd858d093a34dc1b38c99013a338404b8c7f0b0603d4863826b001a00f462c811b088201543068223044e33ec413d07d0975183630c803b104e077a1b3c09d19c2025c63f858d0af6069c0d1812901ea09ac306807506ce044c69b849d052e0aec15a803b0c32)) (q (ReplayFast.packedGroup 6 0x3f9c568896919822c3447c9086a5971bfc3c4855b1d1e2b42964c30116314afe3c08261070d47461d1838f0792218c4328feb1fce3fc458c92bf2592474295fc2dd076e30c40c083370e52194c3d385ab0ab606ec3c4810d0dfe343410e431d83423fac426831d081d46262db9188863f0c7c15347e98fd204828f7c38f18fd474695a8a62978705fc8c14bbd882e119a5a9c06901490c0618083dc935f1a64129827487bb0454168430186020f7416e8d1125950f761dc82dd072e1df43c181a318620604969901b070e07f43278bd70d7a097c94f80e9021a079418392d702aa056c4d780248603417c2e483bf25b20c0407481bb210e065c08a86d1072e1e0c3e782d3186a07943a782e1060d0c061df85c9022a4b6416086bd234a1e0c17587a306020e3c1ee8bc3177a13441e48869100e1f9c09086e900fa020432c92bf16a50f7696c86d1077e172435e839703461df480d91a5071e1e0c3e78c35079247bc4318865210e060c4268ff10956043408382ab04a20e1c16f91d10dfe4b041ee8024a3a30e3c3c491d10b2247da96cc7830f9e039a96bc3a3055a362c7dc51efa3de1d3a965c7b7071e0f249658aaaa5ab17143df52cb90c63fac96552d3872e0ee416e877d034645140c0901b0e861cf45eb929f03ca3434183815502b6057c47c85ef0e3d4b460bc918c91f3043447c52cf87864b367f681aea573215442681ff068a4ae2965ca63257a2c32964caab01de298a14dc36505360c92963c3af03614b167f8878a9db7043c76d52c3834a0b7c806529182164a42960c1ef02b60c3295fc1e5049d4af607783af21fd4a7e6188181253e087295dc0e917ad4a8e1a892a2a57341e41b282a4a56f0d1c56851ef85c21bc41c3830b04a2057c15591ef109d09a60838268a5671bfc3c452b187de49ea957c07704394aa638f830aa06f40dc35052a3868e2d7a950c1c3242b0604658514b8b4a452a63fcfed0791304e1868a1f0a251ee67f681b086032afc58c92970f9e0c0490a47b787460e945964301a54631fc168877d0f721edc3258b15071e46941e488651fe24aac1cb901b05a60c0489683871a1a098414086f118250c0616981e50c960e3c8d283c910ca3fc4170874f01460c04950830c86030c040ce92a78306070a63fd2a30f6e1ee43be873d162a0b4416e864b25560e3c1cb901b070e09841698c7f225a0a046868c1312261fac7dc83c9135e0e945968c3102aa056c10890c298271bfc80387890b22166c1ed91630c0a1c7460952a38f9e30d40e152a182be474247cc1070049088611088f9253f01cc5eb515987724562160c2c111f201dc0dd529b8b8a1ef294bcc9f16314a4e1bd836d06114a460828024a51f0b8437e528d86120c2c02581f6973b1a645ce52498f1642be8578912a4870ef48a2825d022232c416290570585490623b8688a4630b7c012522b8b9205fc0dd521f838648762e481970375485e2d283ef2016143218ec2a5063a06aa90ac0e7038544ae3a1912a8fd31fa443551ef9fe247428f4c585096947963be8e9b0b1e194437b852f0e9d475613182c281eb15ec2c680f5094547466168b04a39b406c8ea8386a36b0b5c1bd832503fa0b0a59cc3a507422ce28d6c04723f146961d191a4a353167457d51a587422eaa8c7c2e1070d462607781b0a2eb17b42f4874ea2e7366418751718092102a8b7c6f70c09459e2e287baa2ab0d94153514b87de12728a3c0b704d145162e483bf0f8144e63698604a2571cf4302504b8b4a412a893c6bd0dd1447e271850ca2230984774510b8742202287fc5b5036143e61d281b0a17b1b347744903871e2314481891321770d7c857c7eb079142ae1db8386a1130984344507782ca48aa82cc04723dd412e1f791c2a06305bc80ac5b5035d3fce34b84cb1fe6401a805c5850939401e34b92409fa30fbc0af85129e4b0b740c083369daf1af41534ebd87de144a71ec41b097136661bd82949b2b0a5412e82d29b1f0aac6c5c84d10c535f62df84ba9ae3105c2a04d5d876240c26a5c3ad1e4934de02780dc91cf1dd44734c5f8b76317a195c42d06551f8611f87e08a6f10cc29b4d338c6a4aca68ec439251d34662c992309a2b10fc76b4ca18762485261cc4711941185e2d68c3883c3185c0f0460d8c3e1832688c3b9249134361cb912a894f113c253485980ca47a23bcc05910b11dde01991708ddf1ddc377467d8ef219f245ac7771169096e0e4825a8fb707243ed446f87a611ba665c5b7199533061d68cc09a1316ec24c4c898b76322267dc5a122c526d632589b48ce3090c3384cf78b36487a679c445228933b61c7900a99d320248484ce59fa233863aa875d0eb63d42658c5c71961274631489d0943f013c8e8424b8496287a66fc45f2351337603d905899ab0ecc7f58fe70b6e332c0d7872902ca14fa669c595098e174a667c9130fd63ee2665c3b30f4d331e10690e0998316cc75e4cbd871a0f0a65dc5b71fd63f9c0d7831b0f4d32c61dd8111037532b6328852f084932962d785d09943463c24f45278b6215340b785270bae157413d4c9f8f9e2e5264cc193235932262d085dc98ff0b741cb9011200e0c1a638d077035d0c7e7f387a90f4a15ac18f840e98d70d141e54c63836236640904c5f897615dc2ee4c5981d206c2621c4710b521ac42514c3f8ba2) (q (ReplayFast.packedGroup 6 0xe5c38c86ad0f354b8e394816525c54bf632292fd0e9523c62a0806d11e14cc635e9246a65f1cc47eb532d883212e2995d2410c094ca62389312a64f06642a053258dae0b0a970c3b30b6e4b849234c598b6a3162991c4b10a814c8616e8332a63f23e48e4531d8ae615dc25f530f872e4c3a98dc71f06114c6623884bea62f19143e053158e663f5a989c417262316fc25a51d1a3a2372a18ec5bf06394c3e0f8861d06114c360ff8f04a61719143a5530980d202940078112a60f197c374530589da163a981c5b5076633040b792e0a6030ebc7f452ff8762462a97ec5ed0cdd4bee7828dcb04623b1a97cc64b22521d2a0eec1dd15c14bde03691d89fd31b148c48fe9248d4bd616b830ea5cf16cc65052df8d16128a806c3bb20190866859853c80ef4964823821900ee15028e8cdc10452380a110c5c9077e08825e2cbc517e141561c787889d471d143e049d98ad61e9a18fc1fd067109a643183ca83bb09a40ee831f186e0e9c08a83c910c63fac7f389d915a20b741da92de863f30dc1d383c9063e218c16e8feb109a2c545558a9523121b141298a63054e07f4618431f986e0e9c3ba83c910c6213458a8aab152a2b443628253063d30de1c68a9493b33f9c97341dda0aa0b1482a81e5044609a48e883990f461f343cf89d902b6055413582eb03ba0b746868ea30d161a9c4b4896515562c5457d92790996084c61b8c3125e716dc53152f195561b1458a4ea38f461f3408a903d0ae625a44b281c303020edc47c81ba83bb4adc58a8ed50336065c6eb8ea300ae00b40ee882d067602242688f4ca0ab04544ec92db0386362e0cb8cb093b347443bd90551b1647441cc905505ba0c1c0f2830b0e321c4c3bd811513b1415697882c525e247443bd82690f46045495192ab0796219c3f287cd03860eec80692f3061a1bfc58a8ad120aa29f2979c39903de067c17f879aa5e309a456892b7074e0f2c4318fe715562c5491bc733246d4bb614d87a4a5b70454169529f8b7e3372931c15f061936661cb8d99060d48ae931838d108a4b6a8f4c41908c540461329240863b47a429e43018d3644ca160c4770d961a2215ec41708c50ac618e8569036109a618092ed056209a41608b1905ba0e6408a82bc9b17045480842bd83860ed40d1818118620e1c15e8bd68d0f0d4453e426985620c0497691d124562c6408a8d8b05ba0e640e183b903460604073838717ae1a1c134522b86024bb415891d116320e646c582dd022a0ee44b4896525560e1c13081c305ba060461880e7186a2f5c329849524f2343290ec5b51fdd362e08a921d0f9a070c1dc82dd0732068c0c08c31070e2f5c0fe825101d22aac54a83a3071a0a946c583c8a453012406e521d8f9a045490e81c2a43f1ca4914521d87720e6416e81a3030230c42e4901b070e0cdc3298261253e34343c883db24f147461808b16a36b0f6c83851a58f421bfc3b542c1993e30a2158c30125da0b048d28b19172a4adc158518383d60c32158c7cf0f9a0ef41e5886510d221144038b1523a216a408a92ab07320ef416a91b5070e098c15892ab2036460c90f8306a3a32a5408a80e315f6132c34d80c51c3e09dc08f81c30f1e0754074921d061946d616f82e106f625a41cc83bd022a4aac80d85a9236a1e3c35286ab23a2181418686d3041e056c76d82c2a36b16a48da51d185be0b841bd92ab03d608f40e183bd0b920f6c30292910da60b0a8c1d2ab03d6070c2e4922b17ae0f6c8c151b587321e84955837b05be0bfc85e81c307320ef480d85c907b649e4369820f228a0b0c32292910132093a8d2c30125da0b048d28b19022a4aac1de900d05c2070c8e880e6a34b1f341de92c30f9e045456883a1068e0f2c955886310d2219c80688550fca46941628a7ca34b1f9c4b28969162a045433091a515f6132c37486bd03860ef48a28729236a1dac94886ff2581469680b86ff0ed641de3948e8a8583045483b82d08443088416091449d7b1c6c75e507786024bb458c8397060241dc58b8b1515a21e7c1a38afb09963d3283bd1a5022a1f3c58a8ad1068e0f2c431886910aa201c169907703854bbe12c86c1055541de0f2839703460efc978838705ae0b7c9798afb09964bbc14a80bd023e03a48438bd720ee2c32977c96512d21e3c97752f3877e25944b486b125e60a52978c3bf12ca25a497852ef83ca0efc9608d0d061a0b7c97752f381aa036c01288f924554bc61bd830702aa056c977c8f924394bb63be877b185127660e181a3030230c41db8387066e194c13089d904394bae2e28498a5d3056c1834bc5970207fc5e252978d7a1ca48a24195832a0672180d29706020454950529786020e3c08a9297074e0f244318fe715a24b9e6608b0d25cb4b2c0e152978f064a5c180448d882e12e20a9c3e10919053e43483c2800b054c002814ea5c7332c970cfe9035d4b7e90a8a630b6e36ce6658db3035d4b765688cc125962c32968c15f05be4b4296dc86507914b660888498a5af06645eb81c2a5a7074c91852cb830632c2964c4891e5548462b99210a4871b5c92151d1986a1b4c15d90870e9d4046955901086030f7455592c9074e0c041c783c910c621947f88fe7022a474496592d725a6070a96bcd0d05a54b4e1c783a70792218c7f388651fe24b2c96081d306e60b7c1d383c910c6) (ReplayFast.packedGroup 6 0x2b845558181246e4eb458287290e8a446c2a48b0ca76f1cd42a4876c8deb1bd410086070e494ece9d9912d08e216a42c78503205d4ed635386ad22554ebe37f878f0e2e0bec17e81d5028e4eba9d6cbd701d24eb29d7c7ad22560984344829501724e6c0ce51b5877e1df40d1901b236a40f29aac36505ae4d541525237877e1df40d19236a75b45149d683389ffb04540e1817703ba2afc5558ae1162e2c541c783a30792218c432884d10aa3fc467b9007160a2bec7fe8ad10f9e4ed27fec7cf162e2b841c78b1515560e8c1e488651fe2401c57d88670fca21a440381dd157e17240d1877d186a1ca40c08707069a33b45eb8f6b0ed603a49d786e11ff94ed62d283a90b920efc0d1877d01ce30d435e8729117205945eb80e9055609441c393b3855a12f28dac6a7236930763858c1ca7631714302912b0da21f029d7c6bb08e216942c7908d0a061c8431184a4a75b07f435e825aa7571d1488b53a98df613a4174417782ee29f29d3c33f26e94e96399934ea7470b9419a539d85b20bea8bcc57322f14da61d39368a73313ac37e52f1803e004406f417782ee0b141ee52dd86fa43125e3c38b25b92eae051846282ef417c58c8aab15c22f1c5d581dd157e1dd41c583c910c63f9c56882d9067e1ccc976856b244105ce41781de800f05dc0038172a46f406c9cc4bc795562c645e381dd157e2b841c592dd10c63f9c58a92f125fe1e945868729246e064c19c80e903fa4e729d0c77b0b4e1384204853ca71f0b6419f938ea73f0e4c803539d87160f24431884d25e2096a8e4c18123914e660d1877b0b8e16a4238858f07b6405c35884e50a064e64817539b807a037a9ccc0db01aa062c98f539785c60cda9c8c68b0dcd4b761d39205869a0f1a1eeca95022a070c57081dd157e0e441ee92dd069a0f2c4318855240a4e44568539597ae421c0b28b0d27271cd445c539199623a2c0b2872911714b765708b19074e0f244318fe7242a4b7295dcfeb1fce4ad492380e925754e36051819c85530cfc1545357807a0672962c471056e12ea95dc6bd0585481690a83dca06306045eb4ea38d161bfc3d04e738de21d2a384c3b91d45179e38087090bcd38fe323860489fb137427e4d278a92446a5f9d2bb023d2f1e1d183b118052eae5f98bab075a2f1a62ccfed17c12f9e106901e97a7316458647ff9f723fbc432855b25891ff612983a3054a20fc0fe82d7186119ee1718cc6857f0aec16842ad89ca138c17442a9874232f2142c2bf0ffd096e156835f055104fe9b685852105033e1d79356815729f409f838903ba045496d81c3179a0e740558bf118020e841e188631fce490c6148cc125963092055cad10ee604fc0ee839d04d62f3408a81c325b60a5c1b8836f07120da41b5912d051a0a145e982d915c22c541d083c710c621947f8900717ce349c7108f671daa103c01980ab019e19ec3fe825a90af215c45c4bd383ba490c5e9413f822a070c96d813f05aa2f9e92187ca97c30eac818413f827e29f217bc111196239140cc81971bae39cc08b82f71c420a1c76a4bd397a62f841c783a10786218c7f392cb19822f7210dc2351ebd04fe58b813f04362f9c3838f6a864f05bc2da8327240a06ba09fca7d15a2077409f8e3f27194e3e1e1892d05f54e365f38341152a075c76a4be783ba2afa10dcad103ba4e3209fc1150386086c53e81dd179a0eec12e81a31a520e1c905813f1961086e53e81dd043607745e68aab261a2b4210dc21b0bea17a43904bcda71a2f341a58be6a71b0d0455f538b8042004c06f457f8afe127a9c4c047008a0c1a9a7d34f10c5390e70d8dcf022e390a9c3c38d04e944e63669138a70b496c1e5528d87324a343d053839c9638a408b8deca5d307ac97453818b6e0ecc0d7537f87321c6c2d387a099770ecc65d537d807a45da95ac3b3256947562fb864b23aa00926e5c22d1b95305e34f8c16a6f71724088937988e21b5c25d5377883a119a9bac3a1078509b61368786a6e7188430e830ca6e3105c10cc5bf043117ce2fd85f30e9d4dbe270936d87de41329b5c6530e9d4da643687a8a48b098c92250ef88ee47da47ac3950d3223d487787869f9f491c1d985b71f9d4d9e31386b4a2931e048a446d58d9e1b54302536589c216941f7850c832317cc35a418b8322062c012518f8efe463a3ffc0b70ffd4d8e1df85c90f822f5c29c84b8a6c31bc433b871ea6bf22ac291535d89d2163a9adc3cd26b30e341e453579fd621340d582a502ca4d560fe83329daf07f476b47698e521da2853c4bb097211dc8534db38b6e0ecc7f58fe71b654d4e183862b061515163948544836b06d480250ab85ba42aa946c3090c4e4a329a8c3951f214d3e7f38ccaa307056c8c15223874e0f22100c2030402488a976c3a91fce2154976840ea69b012487252e7a1a200348725237a46e4b9c5688c9916194d2e1d886c505554d262d2849ca68f197c37553458b8e12628a3c6510e95372621084b497e70ea41d88bf28faf1f5c0444dc3a28e0e1a6dccdc31b7208cc6e453438b0e15e42874dad823a36b298bc643262d4d0639a933f89ba31c62da8c70a66b1b2c99a533d83fa1964127533ba1a200348645225830a48928dac77b186a039c2e4864b236948de1d49236a673193c36c53378b8a1efc3de86cb22554cd63689278a667))))) (q (q (q (ReplayFast.packedGroup 6 0xe949ac468983a61a22a14c049080d4cae6be84249d87126c761468986f60b84995426784ce1a22a06d40b2819509e2d7907aa81b3774a068df8a84b17a421254238b0a15dc288542187321e829dcd3b9123d30ee61d85d2a343468445e541f8b5e48828e4c3b7239150762d783a7071a41eaa0dc5af074e41ea8ecd2db0ba901ce03991d8a83316042c584b4a82f165c4fc415989ca0562a0ac59513dd431617090c4a827111c7ba50ab834642aaa08cd93050e12828b9c0db22e612826e4c5bf1b91503e02490faa817502c7c1842f1f3950362168de4a81710ec2238f6e977f16542c98bbea8130e3c91154078092128a8fdc4e923f550161d19358a8070e3491154018aae2ba2928c5571545476692891d911c94bb60c493209407133c2648ae89403280c9768a00a7ff4194201906f0c520c329fec61d0c420c229fdc61f21f54fe60d893f79fda4d629fac3a721094fce2ca859315ed45ce0279172a7e31ccc5674b438a9a154c5a153ef873249e43d04c3f8b5e30fa9f6c5a909394fae16f837f05c24c129f4cdd324fd4f9e0e681cf049d4f961b9830ea7c707ac02853e1880e004c30253df97c2271a9eec0d700494f6e16e83b90665056616f8158a7b3165c54051fb85be47ea9ebc3a507914f562cb859515fd431638a90c4a7a7287c28783050a194f46007800d02254f3e2cb859316114b269648f44a79b0e3c2a68b10a79715342a98b02a7473e547d4843b1bd947063128402a2e304f40a0819c9d8718948b84ebf87721cf49d14dd3871a0e3c54c4dbf80de01040524819903206ba13dc5b104f606ba6ddc77d05ba47026dccdbf1ba636ec11482351b71374e6df8237045a36e26ddcdbb045e3afa6dfcdbf1ba608941188db89ba73bfc1138dd29b7f3b44761822b1b7d4f260d9819ca78f056c9e34a03899e130450153c782aa23e29e2c6290e3d45ce1cb8049009a45ca9e1c37b06da0c3a9e0c4250bea13b20a2c2df02894efe2978408828b05540a253bd830614f29ddc59720a948c680d9231070d4ee644a85d2a76740241e54a378aa6155c51b53af8bea17a438f531b839a074c98d53ad8dfe42be1c790af20a94e563328770a637180c2f8931aa68f30b41c78808964b16c41d287ec96472c8c2aa8b2496430d1c5904bf58aae154c5fa52ed89922d9a83cc3a920f14b6e46487eb07954aa61d281b104d33fac134526d8b620e94936523d8b0a12fa905c30b0de24d4c954516f912a17523f4c7e9079545562d68522a1430064006816285330ebc0d08298a0d711c406c906aa0e7130c9a3486d874e21b48c54b4d8b4e17148398799207a41fc1b486d10f7d213e1d383a5169907ce50f923d03e6128214ccfeb10aa103c0d5829906451eae36285b703420b641d68775173a094c48c881b109e1eac85082a6842b061410a8338983b0e9491b4bdf8c3640a25ecc38f1fdd2f36315872096bf2d7c60e8bde96bf1c1c5ec45fd8cf617f246ec01f05c623725abcbcd16be2d5c19f8b648deb0e8437a467b803e006408943db87b645bc2c742e98df20ba2193c3ab064d0bde0ff834922aa41e20bbc1a114c505c60bd867a8157077455f81150386045495592ed25b609741dd80ab0ef60e6c1c38171242a077465882f702f2482c7b54171a72a05c2055c1770156485496dc17725b54e561a58ae0a6ab03bc631518987624622976c177022a0b525ecc70517b105de1118176a5c70e2c17e52378d3233b28fac5bf19a9428619081ae9ffb0a3c16849d99fce1dd44ec92ec984f0e2c1e44c19871e1e2a60bc65121412e7e26e83e109f52e761298391107d25a61da820d076616dc66392e306690bbe422883f05de09d242bc253072a1dcc422883f05da26ba3cfc79f18322e8434d8c268f3f1e7c34b8b9c8f3f305c5cf417182e229f21eec39b0f3d05c61ee82c502e11cb67f6937485170e6c1c3417782ee2e540b8c3dd02e20e24555839b162e2b847dc88651fe22c548038afb03ba2afc67b8b0505160a348fa46f5867e215a377c6290e4913c631386b282e304540b881c2855b18a44214203877217149d886cb0f8105c67fe83dd02ee07741df896312ce2afc5558ae1162a0e8c1a6838b0786218c432886910ce215442988070fca48dc56882d902e22bec265939501d230ac09080bd018602fc0048203160a1c2c17e81490fae197c2aa8770840701f455f83bf15a20e2c1d1834d0786218c42a939501d22c5443487e703461df42d382030f421a2c14086eb070e196432f82ad15de102423342038b4e46d41c583a3069a0f0c43387e510c62154426896712c625a41df877d0346406c37f878f271e075414a825104c20aac83f86bd228a1ca43a088b90eda2c340b5854f0fad05c655f8ad105b22b841c58aab07460d341e188670fca2194429886310aa21344b389630b920efc0d481a30efa405c37f938f05fa00dc9ca80e925de4d54582814902e21ca439691450d7a096c155825104ae1bd41c3417182924edc16c8855074622e4192876d0ed6018c0b8820309e2197440b86ef11654d562d490170d624eca91bcae103ba2afc1c58aab07460d341e188670fca21944298863109a25a41df8115246e06045eb93ad01d21ca43a29355161a4ebc6938b04a75f0efc3be81a320364ed40c08bd70b4e46d49d787a08cb71b0c32d86e8a46f) (ReplayFast.packedGroup 6 0xa0c68d46578f021dfc0e6860503da32fa0fdc77f0efa14e4a204089848e088c1bc837f066609240448c4119ce345c66180590c6a1fbc6928d0103f6341c32b877f0efa440c14190231992346a6cbc0590caf236419d865683f7091c62082491a2e088c3bf877b1b2e34840fd81e51799365e3b08d1283f716040e683d70af21e042c583850c5a305c68581fb194e00ac9528d129a03111c21d8d071a16194430747ef848e02246208ce700b2330c1248d170446442441c833b0fde23443aa8d2103f63b8465347ef8492022468b8ce70446330c8848fff11aa18d41238c4105121fbc68d844d236132fe3bf877b0eaa2f3469047ef8492022468b8ce70446330c88488332076091c6208289050e346c6398cbf0fde23462278d128fdf18246738cc322123ffc46a87290c6a234433387ef19931b6c68f4cbf80521824942483789120fa2044c089106e0924637c75f1add20de3ae808885071e043bd82828fdf19343078d2c85070a249b3408984920dfc1bc8333048e088c3bf877d050602248a38c6481130f643c0858b070a16042bc81cd011233e465f8d0100ae194460b860f0c5633ac67f865719ea1fbc3f8408980b202243288d85199246ec41c833b2942113c6bc4657888e4432044c05907b21e043bf877d039a183c302862b011220dc32b8752906f1d8c6cf46578efe16043be85870e9614fa044c6571a6a360c01780890fe235bc3f7d03b19e5195e32b8d35088a35ba32bc44f088e34c2141c24906fe0de4199824704460a0c307949b1b2e1dfc3be86570e96319232bc8370fde195a41bc77f0efa1d2c66447ef862e1fbc15991bb1a911fbe3bf877d106e20e4188833b221e022428c802f0ea634fa32bc77f0efa1d2c6804283848e365c12482230c5e195c67c8c3d197e33bc21d8c6f05061fba637c43b11b60224637802b050e328c0fd876319fd0a0e84b828319e9195e1238d970492088c32b864b1b0a31946648d51087646ec41c833b2943236c0448763190a00ac6cf828703f632e232bc24906fe0de419986570b02161c29e877d0e99527e2278d46a93b35042178c6891a3339c6618d0b11a23492a4dd49b18a6351c2178d30a937526c62284391a55526e215844518915266a4c8d31087e355aa4cc443089234b2a4bcd290eba368aa4ac75b0ece3492a49c75d0eb6344a307c7810efe07341eb862d0c090f9630784f309060f92a48cd491a6a10bc62b4a4b80da010411f80a4947f18a47fc497f898e1a5c4bf4a3d947e292c34f8a3c947f1a6c34c8a3e819318d40644299874a0e2c16c83c30532218aa35c3a70b2e51aaa47c5530b263292a46c3a307920d5c155548b8d8a239aa44c3a50b6241eaa43c34726e9419e2389066a13b186484e5485809a520e021819ca8ff520ca42947f1f45521621c844b1f35520e6ff8df7086237aa97dd2fb045608946e0547da8fa520aa3fc4351f6551f6a3f947d1f1151fe206843128fd520e7b98fa3087a51faa40c287143d46b614391aca16f190485b547f9f0210ac7cd525b874e16cc92d9408a8fb10a47d953b98b5e4ee491045778b0a15dc286547b8b724472a3cc57d0bb951de7d58fbd09e63de251cd4771472130451e5477899e132460654758b5e30eaa39c5a50a19427684e83ec946b13342698a34843b01b410e54719ece3bd41128f26a8df04d4250546d899a3eca674c38b0d3233a27fcc59f1ff13b0693e86b30f023b02a35c38f194a30fc45f88c91fe21faca34d0550eb20f1a7a5c2dd1e9523f647e905488ff154c382859d0ee613742d69233117a22fc44f8ff109f61e243c2835908fe2172903c38f0d32481c9ac54658dce518e3f388c2a82f0d34a2d541588e217240d1877b169a039c61a86ab0d4a1b441ed492793d65054a3289270b2627c4a0b859128c6278c80b86b10e36470c4f383ef07160d344f683c50aae45be8b7886aa8cb0e8c1d383a513ca27ec9bd89dea8c7249c2c989f1282a4d6443588950baa3f7c2ab89f313da51862708417286a0fbc0cc846283e707cc0eb821e924f249ca31859313e2505c3bd94150b22518434589f7099a27b423883ef2106519c4fd946513e620ac148927aa8cf1b442e284b4a8cb1cc4a328643097244ec0748fd713bd51961f78460a8c3164c4f894150b22470c1f79460a8c7249c20c9460924f164c4f89417282a1644493946193da13344fb49279246249c1f791c30d561a94302907f223d517e4f5886d87160d34436545d8d4a3ba2a2dd2db1fbd516635587170f41515e1d9918aa73316b42a685d0a6574cac25c537d876230fa75ec15f1d790cae02d832a9a3b00b468e524582664df285ec265217946a62cb91a883c300dc0f0501182124912173c2e727311b3e3679010a8ab00b410f526b8b6e49aa48ac5b31229149e39a852692ff165c4bf524d80f24932a29caf90a8e2bdaa28c3ad174946862d791a10ba1513e6ee843f1bf1141e1848507060d513656a9277163d512e1ca8788a89311c49f6544786d20cdaa22c1ef060d510e0cb8338a847508c25a54418ca21d22a1fc55314bd09a613492b4a3f705548fd540f8c3e503a53bc59514ed50f62c084b6a87718a4205543999ba12e2963c0ef258d50de2c0858b097550d62df853ca47b15f491e543380f21092a18c017001a0372a17c8190ba550b632a8604a857)) (q (ReplayFast.packedGroup 6 0x1e043bd819f09e234e20cfc0391a5a125c044802b0ef6067c5b78b670d3e121c5a8828718e9067e0cf8b6a83f3125425b419f8072125c01587810efe1dec0e68621033e34fc3228605133a264434b899a83eb190ca0c419f805600e43108d2d092e10340cf848720b231d20cfc7290b021df42c3853b03f100e624b83d1011200ac3c0877f0ef61df40e6819f007207d430882450c4213e42418b771322263c5bc83e90c0a21c431786430c8a2dd436e868d1b3a1cac3e944f9848a18840fa819f028e125c01584f926861dfc3bd871e89f3051c2bc877b0b0e14546b284f9106e2df434b8b7a848b07d40cf8039028e125c044802b0af21dec2c382450c56145439b863316d2359427c8b7d16e21a5c8914b69a11e40b45f147379ab6360c24184f916e109160fa8611033e00e424b83d1011200ac3c0877f0ef61df40e682451ab6120c5bb8991131e2de41f48b750d1a181443886dd0c5e3ffc6c087d32162192c67c8d850e6e44f2122c1f5092e00ac12284830dc22dd2122c63303ea18440cf8039092e0f44044802b0f021dfc3bd877d039a41641228c7b0db612243a98d6116ee26444c78b7910e21a3430287d30c961cac6b342458c2218cc33388d72076423c3a98c7a83eb125c3c0877b03ea13c46af41f58a16067c0a39343092e1034044802b03ea091427c8b6908c23104141c7810ef613c20fac02b03e907e65bc873116e5067e01585790b0e0a0c0fc850d033d2f8e31986e1220509160158d91048a320a41bcb770e0a2dc20cfc19f050600ac0fc8d651a1e1d946ab4753806a20da0cfc2830ea6120c242819f17c53106310802b20b232020cfc04b0056188482c802b033e32025f1c485090600ac0fc8be318e6320c3b18c7c97c700ac0fc82451a3635fc3b18d9096d710342304753892e00ac3a98b70932b1034a0c47538056125c3bd8b770b361df45bc899101122d9c20687810efe16041bc837f0b0e073423086210c0a192432283350a762d6c3828b73075a2452141ccab194e1034044802b06e21dec1bf81cd26860a0c315862126a632dc2308bcc85070a0c3af8cb885071d4c20687810efe16042c389950a7a415c65182830ece32ba141c645050526564ca8b6b0c0a191423047538efe1df428c851d193a415c65190fd06261d4c3b38645195d2f3e3b28d168a1718ac2854bcd96de2da43878b5496c333e4394837906fe345c19a822b06322d82482c7810efa0adc99c48d18eaa142c6bb46a19a3608dc62d408d84560232285c02b0efe1dec0fc93430e3d125e015858b0af2127c122849c8113109c01580890cea125c2858d43086e356a285c4490862352224bcd471ade10cc6ab4089884e00ac2c585790a161a840448dbf11a2125c09984a320ca5262468c0e111a11a8628580e1084e1a84468cd350ea34194015858b0af2217ca4084a28d43142c2278d31292616041ec81cd0af21e042c583850c5a195e60b8d788c7b1d7468345398cf21b6c3504537845a3102044c0e10112315a285c50b087e110c6ab450b81c2356c21e8d6e81c3073431080e0894f00bc847423d8f021dfc1ec942c805708f4015443b8efe1df4329874882531dfc3be91468113313c2248c5280f334f43b08d3080570924015807901121e043bf877d039a04a421d83d90c0a18ac6c184a70a721d22253c7591b0910ee124802b0252183c67c824704463524a48843b05071dfc3be87490e9614641898282825304a4015824919f2088c3be843b0ca2192c6a48d81094e1d3418990fd087235ba253c5191ade10e466d8905004e00a464b8c7d050e0c5221dc02b049201e46378d84860b2f245f18343179d0a0e87890b6825300ac123824918ad03863c0877f07b238fa023c047050e04a4070402b805601e43bf877b0ece1d8c6bb862b0e3e2f34182934282771e042c583850b0215e469f8d2b00b70f6460b402b80f204ec141802b0ece1d8c6bb402b8056142c32b402b80561d9c67a402b8876016c206860f0cb2091c11184670ea210ec01584a7195632a443e863d196632e4304864b0a6e32d232bc40d0cb2091c2338d92894f00a40158c6c850701e4123876718a504ee31683d7048e01e43c0858b070a16042bc81cd0276312460b875d18c904ee09d84a705063532253c13b00f218b41eb87810b160e142c08579039a305c141832b8eba000a09dc0790276160431681cd07ae15e43c0858b070a305c3ae81fba92a35e209dc22300f204ec3078cef0eba35443258d4f03f6235446c8fff06761de46478d47089e236c0008c77022a0a1c0588d3683f7527c699413b8c1e0a0c09d8d4d0db6353c325875d1aa104ee307862d07ae1e042c583850b0215e40e68c170c9a1d746ce86db000501e604482470446310467381fb1a0e183c1958d0b0c8e193468b8d1f197e183c3268d1f0c8e345c03c804f07ae073432b88d511b23ffc19d87791916344c22784a7194e04ec01280b111b631ca32bc60f0c8e345c468865686570cac1248d16865707ec683860f048e3104673805908760cac76686568fdf00a408e80868caf34cc3f7432b8506346c36d8d1f0c96524c69241fb83f6342c1248d17048e3104111832b1a2507ee3c0877f039a0f640fd8d170c4238fa0fdcce70112091c62081fb1a4a18fc1ec8223088e195c3268d1f1b2e440c65fc6db0fdf) (q (ReplayFast.packedGroup 6 0x4b41ec83d71eda110c1268f96825b04b41ec83d7039637642188dda839710f42158de2825b111409641c985ba0e5c90c413b8392072c41f412d87b20f5c22584391ed90386213861b2049032638d8f4a811b0e5434c85970f150226311878f21c501e628791f30a2101860308b7f0cbe2db2030c6610cca304201cc65111a500ae0158d570072183c687875f0ece359c3228d5a808f34a43b38d88805700e4307802b0ca2192ca0c402b8056524c0fd402b80f2011c01c802b00c2117c42f8d7e80f301e402380390c5a0f5c01587810b160e142c08579039a217c6a68d1b01c2305c1958d7e80f3011c01c860f005610343a8948110be316c6408d1b00f236348ae86a1045635fc3248cfc80f3190c23340478072183c04485810af21dec3be80470f8e1772023c039008e183c3bd877d0f8a50643258078810f14f43a64079a92e3622023c0390ea2011c31683d70f02162c1c285810af2073460b845b18a6525462b404780fa00e4307875100f21b7404384670c9a011a043c6430c8a36746ba875f1a3d01e601c802b0ea201e4307862d07ae0734043808981c207d2043c07d0f02162c1c285810af2119c11e8c1716c2361203cc07d0072183c32c80610832119a030c7510071011e37086dd1b0100e60158039008e4ab403d8244808f023401c80e100f2018404480c91a6a33e40178611090601641f4887b0fee011c043822b1a2d011e01c80e100f2018424b811b023a325c0238c7c8193023403c8061092e022401587810efa1b84304812d19d608bc69980c911aa0a5c7ff813b090e31d482c80470bd232343bc86d91a7504ee01c80e100f201f424b8089005607da096c061011a1b8403c8089094e40ec46b8d33025a08dc673412d811a01843708483092e00ac5ba408d807203841ec87810efe073427c8d7f011a363432686050c5636443b18d1a811b13e401c808d19fa00ac95686bd03f1023627c8061011a34e42428c81007203846bf8079005e125c044822f227e011c64d408d80f201f401c80e108d200e40708079092e0224015858b16ce0a0c6bf822f19fa4ab432a807b20fa0ad49954039892e00e404682831a99023601c8d2b011a3524030807900fa119424b80890056120c5b382371a15023603c80391a5600bc03e8061092e02243c0877f039a188427c8d4d0c22120c1f4887511be0234135812d1a9e190c302846313a504b636e8cd8811b00e4695806109f235342418079005e022430883e910e23ffc310802b0f021dfc0e691f9002a181432286491aa233bc0468d0a80f301e401c80e11892092c1358d2b0c42018424b808900561e042c585810efa073414190591a9a31dc30884830ea621d446f812d0dba13c46a7412d8f021dfc66c8d4f0c86275c3024079807200ac03c8c49008204b409b892a825b162c2c08a4480f301e409684970a1604ec3b082831b2104ee1ec87810b160e142c08579039a35cc6bb86270eaa195a096c079092e0a0c6bf407987b2018404487810efe0734096813b00f234d46c0864d0c0a18ac6c18d6f07ca21dc4088199033633146578d1705ea40e203cc0791a621d9c683407980de00ac03c92ad048b41f40fcc2b5286d01e603c8d750ece347a03cc06109061b841ec84970f021dfc0e6864d0c0a18ac03c8cff0af2161c2868cf509e6305203cc497005601e41168b7480f307343bf878107b21934302862b00f2344a09dc12d07b21e043bf81cd18ae317432686050c5604ec63041f788d22d9a09dc76118a504b6030808900561b740968c57188a18c409d8c2f1a2a439c43a889b03ee30cc29b8c3d056a4ab20fbc6dd048904ee35e8497008e50da096c13b0c5604b403c8d770ec6344a09dc12d008200ac0fb8287007207340fc863d027507e6020802b03ee09ac2c083d9039a15e43c0858b070a305c3048061090614e4470887921ce32143ad88d0825b010403086dd0cf202240158d350c22120c09681f720b209ac2088c7c825b18ac6c18bcf1add03261178059019101e63b087671a41018601c8d4301c2356c26c80391a8603846ad83d90f02162c1c285810af207343158c171ace1d746874039892e00e40308079025a356c20681f909b335943b18d0e882340dc3a941f98c160224015858b0b0218ac14190591abe31ec244875310ea237c208826b0a7235840fc8cf1045a343a208c62b005607dc0208d0f046e313a096c40d283210343c086430b1616043be84d880f310343c0858b0b021df44ca84f1132a018403c84830072125c206802b0b16160414181f91afe33f41168d1a80f326540308497025a0a0c6bf86110112241467c8079008e104463e412d892e1034044812d08c23032096c995120a125c1418039081a00ac2c585810dc233f41178c5b025a12da208c4110ea513e624b8282833f0ec42cb8c3e80c3125c3c0877b00c234d4310819f0d6634e20cfc0611a6a34b420687810b1616043be819f0dba34ec278c64309b31b6415d84b6833f26540308d350c4234b424b87810efe07343218605033e31d424389d6833f00ac03091ad1a6901e6206858b287901866968497011200ac0cf8c8d00c2220444d82831a721b841228c7520b218ac03c4245890e046426c419f8cb200e4206802b025a31141178ceb092a5062096c04100d204b4495406180c23b8a01cc039092e) (ReplayFast.packedGroup 6 0x4c6a65ac7a90dba174a659c70712e132be4b88699127132ae19f83ca995306fc4974985874a0e9c4c24ca7927203144aa4ca38026008406e83dd271532769ef89b8993725b44ba89231fd224f264bc5f9039e180c0e9833306720ee43a44c8f8b6a4b32646c8630ab64452645c7cd2079321e3a28e8a990b0da41994c83876a0b0a51ec71b23f9283e1069062941b031454d4a09947a28245068697141d092e2c185890a7507e67ef8a7a8397092ca0681cb03f2376206fc017001a037a640c5bf082e1c8a63ec549268131ee0af8ff898ef0e9463f92c684cb0994a2e4c758a96133c2ea4c738b2a0e9434fc69f18b931be10c84b902ca1af49704c6d8c3a40fa405c80b024131a62d68c14831b13a40c6853e98cb1d0439d860498c316c49634c5d871e492262dc4172869173e2a384dd0b9e44bc27f4c5787c2122a629c5c10f7531262d188e8988b1f0c1cc879c8f7f16f42d187bd0fde1efa620c6d10d96181211ec44104790396016822700b203941044c3d8c8a1be430248998a12473a049c09b012600922bfc5730afd0fae85990f2806b00d41f544d58866135444c8ee2986700bc2208059250500062228000819702a408b80ca8fdf192c81e867f0fdd30be33f864d0c09305e1c793d6982b164c2e84c118b6e0ecc7f58fe7256a1ea407486bd1a1130362dc918497c705ec0c2898e903316c440c85ce979f171423b86cb09752f363a78dbb0e912f0e0248ec308162eae31487a0802b0054a0a4b99802a4f825bfc01527dd1a2600a868896fb00549694b7b802a4f1a5bcc01524612d3600a8b4c96ef00549da418b802a062a5bac01517852dce00a93b08407005410146d5802a1b525b8c01522712dbe00a933496db00548534b6b802a4c7a5b4c015266d2d9e00a8eda91f3005447c4b61802a4a425aac01523992d4600a912a948b005486e435d802a0d7251cc015209d28d600a927893af00548d949d3802a430a4c6c01520fd1fbe00a90708c0b00543024025802a00920a7c3a310a2053a3e9c04300de116c21285431056101a3bbc5970b5e1f4a18ac045062919c602184048bc700f4872437f8056178c1bf8cd08bc700ac119822d199904a631a8800810f16043be85870252021a2c5c0b1220d0dfe119822919cd0cd61268674808f011c198c77b0efa1f1a11ec777215a1fba099cb9d10c9011e0998d29008e0e0c6d1875f1af504ce0998047808e35ea099c335039e0cc46a9823d1a5200ac671813318d208c4016861d0c3e36846a082a1105a21e46798d7a8663005419a81cf0f021dfc1988d890c92181412185e28663103419a877f0b020de43be837f0b0e0cc47f1833686630cd41989496866b0c4c694802b19c604cc634823106f20dfc6818335066636f46a9913d0b1620e22f1cd290056338c0998c6904620dc41bf861d0c3e4ff46d0949d05e62d522c5c33b1a3a35ea1c1c77f0efa4c2a099cd29026636243b38d7a826700540998d290056338c3c0877f06e215e43bd837f0b0e09341c18d03044a26342c58da30c8a181430e93fd0c3e36842868bcc8b170de41bf8729066a424a1c1d2450ce20e0a099cd6b0266350421e8d7a826735ac4e9824d0b1615e40218cdf1af610c46a991e30bc604cc25149d39b1211246bd43839b3635ac0158ce30706162c1b885790946321c14a848704e22e624cecfb91fda46224cdc4d320f50db61bd836d060d265635c8625093d26460eb8276931f005406993dc92a73b0c37787a0925724ac4a98e290906388a4a9c48709123dd2495cfab1c6e12147c24905952a1a6c58a48e1874a09ea46bc35125b523561a883ca91a31cc491048819e123f7a43dc4d323b121de39486168d43165c350487589a61752439c5bd0f75217e2d78ca0907f134c41bc3b1291520462a9927687af16bc1eb480983ea3a2211ad1d1044e08d479147e3846e08cc6e047d38fc61e2a3e2c3a307911de6a3285d48ebb03a495a4753876646823a8d2671f191cde2d486b48e5b0e3c80346a1871e4212346c33f07161cb45f046738b2e0e3ca4446578b2e18f61c787268c5f28e42638a348c4f12441e34611873640f2307c3470795182e1d793548bef171436c84b88bdf00ac8a94539876e3c9229bc34d07951456804927e8a1724043b844f987320c2a279c7cd015513c61c7920c89b30e4c4048cf6894f170c9de44979f021224719446587624682208c3a7187d0fa645f8ff119ed0f961a583ca87b3079405243d78992174a141c1650bad07d678485cc825b168c2de87c30bb9005600a85f70bde0f641eb866d175619ba00ac3d907ae118400a8952803b16e429e4015802a07d400e8427050604b20fac015084e17dc2f783d90856110c21e81f50ce63e5a141c5f70bde3baa00ec3d907ae00747b884491ed9007621b84311eed005609683d7002a00741268282865716e42ee42f583323ab200ec12d002a0f6400e82411e1500761ec801d1dba00540968f3b049a3e740cc819b1d5239dc8dd90012115007600a82470259005600a801d084e21cc096428385063dd42168fa8850710cc2148f828497502c21c844f088a3dc2122c5c10b1d07e621584371bbd04b609681f883f700ec84e41f987b20f5c0fc8ddd1bca10a46f641f987b20f5c0fc843508823dba0fcc3d907ae3dd42178f9483ef16c41d5942e83eb)))) (q (q (ReplayFast.packedGroup 6 0x252a010c94b0042000a671c707215d10067f38feb0b6e10040d74cd9872e36ea2a2c1650a89330e34b859d074e317265fc59718b9248e7f58fe7270210069048cca80430084491404b943e012c28943e7a17e10041f347bb8b521e82315d1e124b21eea2f7c06d008218ac2f74cb7827201743e84cb380ba02a48cb4ca98f1e177a653c2e324a5328e4158cdc81ef04e407b478d89c6419a017c02f088a1e3264ec39527661e2a646c3a526b232349034c9b90c650225b6c34d0c4d29de2e08b6c83f329dc2c981f914f131fe35e91ec938b0e2c4e24c7d87524ae261ec3ab18f923462d788d096e7068c8064b6d83124eaa3f0c02b0fc1008e1cd80228657167c1954b698b3e23a2517c1d3187906362e1818c93bb167c7d340c9873203224ecc5a928b1273630e90e293971aa488842ef87220bba100c1c704010bde1d482f69393194c8ea48dd834a23724e3c5bf274127161d0938e937f16fc5b649b9874648aa4dbc37d27d526c614494108deb0e2c37a49af856a4b124d6c3b916e5257e1ca89ae85370ea414d47fb873646d21b8c3b916d107e61d293d90ab61fec431886b1fd63f9c44a81b1135a03a453d895f124e4f642c881f928ae2a0c53f84cd06e2171424c8a7528b2427c1f780a108d11fee1d287fb202e1c6c6138a6e935b0e942ad81b127b21dec499895f124e03a44d3c82b239e069c0d28423131e00941fe909492fb170474d826518c91bf617286fc92eb138462d495f822a25160d49042927b3f7c78494568ff729aca158a7286e3164c53c8a77126616441b8836f09a6133449384710b8a29d42c7908307de028423184e501ae034c20d80248c4f189c2e847bf8f861efa145c77b051500ce01987fb03bd24e61c689389253186461941b99196492a0dbc33f05b24b8a011c1d1039a269a010c929022a1dec010839b00464aac80d4023873e008c010839b0bfe17e40e881cd12be0eec1db81b9036e251436c8c7f12fa0a54345896d12ea24f44c2c5af1ab925f60118929022a1f346514945925227240ee89b7071626b44df833f0786218c16c802313ba1ccc4ec494181de2c92154c38b1335008e010839b1986257a010c1150026008406e82a90b5211c424f8929055211c408a92ab0ef617c40098023105643ec98982bf1901008e15485a912be171c08a892925561dec238858f0bf2006c011860309da420c2128723057e44ea154c11512be25146618ca707320efc4a081cf03a20aa4517811f01d24c94168495f9252417a4a2c9410ef6068c4a283bb145e406c1c489550b2a252ca0d8974928b255449c8945071a252a4a2c4c9129616544af942712e925064948964855325044038869125224e408a81cf03a6070c4a58c31055225121f5c41707d524a64948c4892bf0e9c1d189b0925306fc2ec87c3022a17e4301895f139627344be83b3125226146658fd7123e03a4410938102ca26e43a58c9d222e31bc4e28417138213442aa8fb09373073c0e990e0930b073c0e987290e661cc44dc8cb3138d257e3e181bf130a04544af8c9b1951257e3e189750f8606fc4c281cf03a632a42db895f123e248441087eb035e0f2c0b2834721c225124afc1cf03a6462c665895f0e521ccc4a28cb383120ed419e4caf8cbe32e2641c1cf03a2320a4d3c6b1052924a64d38929139625f47f489cc98ff1264517c4c909a627524cbc34725b6334a4b8c0ef25511ed61b481d1039a396c2ff85f9057204bc0de82c7059604dc3da83b912b307043e647b58bfe17c41e087b5097611c435987c30bf217c433781cf039a25646dc899692b324f42fc85f10cde073c4b68933128a255426381ff0cc23c42457c397060d203e1a283c68e434c8c8a242fd8cc232e2002c38f22161e22001cc7f128a0e841a382fd000a1ccc4ba800319b10bf663f8945068e25c41d085f90c061d2c001934712b1000e4b88c7f128a0e3c0e68003035232a4a43896510ca165c7f893bb116e1bfc93189408007000c63f8945068e25c41c785f10c0624bc4078721128232cc16c8cf912ca3fe40a382fd10a62194a43480f800631fc4a2897103a607340af830d060e1bfc1b78cb712ca13842e0877d12e2338c2ce906712a900160018c7f128a0d1c4b883a1039a348c6928cf505d632bc277815f1ea60c3473886ff000a203c4578a2f0b2e13c2517c4e109de14642f8801312ca15642dc859f084e143c517858e995f25c42f8860312b21c7c677400398fe25141a385f90c061d3c4af873519ea07340e98cf102be0c1c1cb8cbf000632bc4b64cf58be2180c390894119663da247ec59b0e0a152447e4ce3868e25c41d0838f290e33644328ff91fe24aca65bc38f2776244c3f5948698ff25c467a892f18fe257c0c48cb7128233e44b281cf03a634448708975127a26746714cb7839e074c0e6932106d232da67cc5970a2b0e3c1a68515116d33d60e781d3186131fe0e781d318fe30c44974cf38b2e4eec64bd035273131fe2da851912e20e3c64b8165074a31fc0d74cf1928a257c4ac89710bf217c4301871f0e9e0d1c39a8cef8e0a3da2675c5b119cd330e0d18cc298fb05bc63e4ce78aa63052671c1c11245336e2cb85d099b325649a3897099a316bc3d44ccd8eda24041e54cc98b2e42ba661c77d077e406a65fc5ff0be21ad265cc3c712021dba65bc30702be) (q (ReplayFast.packedGroup 6 0x16744be89569367229c4b989bf129a270c4bb89b30b2223a24e1c8a712e626fc4a685db0bb2270c4bb88a712e625344b0925b0a3e4e047f58c9a938725dc4d9859d0b36255c4ad936509c20fbc95881970336057c29f89cd08d126fe2db89770ab625341d289bf13822da44ad49bf8ab625341d289bf12b6270638290ae937f176c2da85ab12c2138420b90f31356447423b81970ea21444314927a93671dcc0d083d507a621744208907123241543ab8cca935b0e3c3b981a107aa0f4c42e8863120e49fc3b2905493574c4c3d690f2933f1d142a048a792e625344cf88a712b5268e050819c914f229c2cf89a30b5616dc4d4c3cf07a225dc4b089a70efa13846a28f6f0a76163c1fa84770ea1269e20b89609347167c4a683cf07a2268c2ce895707de34bc6988f6f12c216e427092b1083e163c23a80f693471dcc0d083d507a6216c4889055116e1bfc4b08c7b128526862ce8956933f0f3c1ea87050b364294616499981d2264e20b8c6e931b0f541e8816f0a4a22b44118be0914f0f5445388ab8e6a0eac0b78c70914f251c2da81a107aa0f444c687750e62148c45388ab130126362da81a107aa0f441e9899312e61dcc420885b10ca229c48885250a46059439488b7131a273c4d983b911c9264e4b9859d129a25dc4ab838f0382249463b8bd9127e263e074897d8dae3422455c97d1156515a4c6c38f074a51a24c5c3b90da926262e1911c83a307440dd49878c8e12e2115cf5f1c0608ac79144f985ba13e24c1c3a9247526061e983d5108125f62ae855b0e62148a4bdc6a5004923be37488ef248d25e603a902a92db168c3d0408b844a022a4b2c04308be187c66f882b21f525661d3838f28d6165c1e3875f0eca3ce4a0f43d78b2a0f5a25fc46b097d255613180ba92970dcc80e49399fba12e2499c86b112a218c7f383a70b5e165c65a8cbe925f1a5c67f49298b7644d247cc6230d020092001c00312f9234e00189a68127000c04947ef80062f8a3dfc003185d1ed60018c408ea3000c632473780061fba36ac0030f7d1a56001898e8073000c01c40158006005230cc00316fd0f6e00183da8c0b000c5bd460380062d3202dc00300b517fe0018b768317000c0c545f980062dd22fbc0031359080e00182028be3000c4e4458180061b52259c00316e1125e0018b6e88b3000c4df437180062daa15cc00306e108f60018b66844f000c47c41d180062d820e7c00316a10736001929c81ef000c51c40e1800628d2065c00313ad017e00188d28067000c4c6402580061812011c00300490086001867f0c9612cc1ed401b89ee00dc07b401384a64d2a001c0210bfe17c41138023026e04d409781d105960b240018013092e1ada009c021022a073c0e684a10572006c4ea89c3134626ac1c683a30792218c42680331e4e004c77a403384a61a5436e82a7006609c46e08c331db100ce7098dab1252389200dc4a1039a26046418013090e120c71240139cae381c71d8f9300be08f2001c01b002617c4001802308162da401081d1059625940de892e80372554001c021026a006c8b185a90005006e01081d1059617c42ff86b50ef604bc16480cb026e008c2fc80130036038487d8033084a319c41540e188b2032e2ff85f90bee1c8a019c02103a20b2c345847108fa00cc164812f044e17e400d89a913422704995825313720e8c1c683c90d7a00a4431884d01960aaa019c02103a20b240978135026e008c2ff85f90be2004c00d8603084e011c0198b9921f611c42d2932b22c61b642e28723084a20ac1bb8d6918ce1ef422680e11b0d00ce01081d1059604bc09a81370046089c08a85ff0be200cca3784978e6e4142019c5ff0be2073435b82b9092e3e4c7238ed91c4a184c1388487015200ca24bc1cd088237046d58983090a268a15cce33043e39447c08fc10152186413884970065074e7c687511f76111c6fb41d1844e24ca011c021026a1ed400185a900423404113916320a2008c4c581d100460084113898b00061ed42d4916320a2340409785f90bfe0ae41bb847100361602011c7b5000616a4828916308e234042ff85f90036008c0e98377057233f42c0c5812656116622c93e683a7008401180030f6a16a48b190511a020746097877b0f2a406c8e790a327cd008e00180210f6a16a48b1879500461dec11385f90be2073c0e8860303a60b344c3810319ea0e344cf83a70792218c49c8b552576068c4bc4939844e00840818cf5133e0e9c3da80030046261c1c683c910c63f9c2ff85f905720eec1da897b23da262498189928047036401147b5800600844ac87c3044e1ed44b281bd12aa24be2ca894b127225b42639489125d256668187cc8f6b1ed401081d1039a0e6c72d47b5804217fc2f886b7059624ca2c0c5ff0bf212e439182b90b0217142dd91812035089e0108137004204bc111822700421ed41668cf512b11ed61138021133207440e987b50516000a681c1c1004126660e781cd1331089e0e781cd1a024bec7828ed5044e375a680c1370041320e0e78c8299ff167462e4cfd825e0082641cf271e32385c13884871345260e6d582711c0d260610f8e13090e3bd211ac23523a23b1c1178ef092f711c46848c831afa260c4bd89810e72507a67ac1cf03a20ef49924cf18b2e134c34c8ff499df490c0e140038006) (ReplayFast.packedGroup 6 0x270c3c4431f863e0a924c0c01109d925de35e8973899a4c1a4b7c3a71fca32824b3c7cd07b924ce4998fb892c33e4481a8ce692b70e8c83d495783e20c224a8c863117a241c1e38cdb0eca4eea466c2dd12d11c3674783cd290d1c0e08085b707660e2c1e488631fce1ea43d38637199232fc49987030e1a23324a6c9332811251e8a284b117ad250e1dc8745079d24fe30f87b48f33169c0198798926302f43459162925b13848fa4925874e4d6c65048f78832273a42dc471210521061dc873d0f811c86273928e8ae311dc35388f688a70fec1fe87b5173212621eac7570f110f4e2d289c88203114c080896687a31f3c05543cf8b8a216a18dc31b255107de04c81710122008a080c1f70b2e25cc2c9895b0b2a255c08085910aae15344a8896125623af49b2814712861bfc4a68c33069a0f3c53b894726ea06de49681b6879f07dc2c9895b0202155c4a8859512ae15341f78453079e0f443e689a71ee50d8e3908bd683ef25bc1b184d30202155c2a9854d12a2256c4b0841709c216fc88e84a702ca062449881f7128d0d8e4b78101124a0d8c4bb877d037a24c44a685530a9a0f4c4ad896101d22d9c59284c712ad0f4e08085570aa615344a8895b12c2028420b83eb0e760af425c83f50f690d8e4928c7b02020d8c4b085af0eea15c21b1c5af0eea25bc1ea83d3037a24c40d083b31082246445f87a9194224fc1b18cd312ad24ee2008862926b49bc6be47378f5a1cda48dc423286922b634c8c9c8ae30f541e981a11de60ecc2b8485b8f9e1ef218dc0e91901040618d896108a6259c08085950b26165c4ab895b12e61dec42d45258206234a1b1c6bd020647b2080c94d08a6259c08085af0eea0f541e983a723be0d648424101929a25bc4bb810112620e9422989670b620d8c2ea88bd11923fac3f581b1285603a449d8525124a4b1c43d893f058a0d4449a4525820224c42298967074a16c43be831b12c20f241ad891b0b2a164c4ab88d312b50d8e4bb810112620c6c4b085c108a6259c26384cd12ae254464080e924da16442c989a912b5040618d89610b82114c4b3836312de134c26384cd124a255c4a88101134e1c8a1b1c94d063625842e0845312ce175445e88c9109a1fac1b080e9022224fc1e5948d0d7a1c241a3894686c30efc843431b929a114c4b385ad063626344a388ad06c225dc1dc83a507aa0f4413d85d106c6059445e88a522aa1ca44c043618eea246a18dc8ad08a6259c498831b12ee0d84435889519490c6e456845312ce0efc2d683d507a20d8c2e888bd114a4554292872902ca0c6c4a3898191ca319a1b0c931115a114c4b389770eea0e9c1b089810e52251c0c083b711ca309c4a148ad98ca2494229896707aa0f446389155115a1fac63d8c41129931c64a68c65124a114c4b3859712e6164c4ad8735128e03244a1834d18e231ee0de893098e3114c4b3894d0b2a164c4b7895b12ae165c4b98c33079e49fc43588950baa13344a883ef1e5931964a6845312ce0f441ea8c65114a45542d6852512de164c4ad859712e621ec18d89470192319e1a6894298cb114c4b388bd10ea25ba620c45312ce164c4ad859512ae165c4b98c330b5a26341d28947019248144a149818b660f541e8873926be3302200c401041a0b5248dc3d507a606848ef43618b5a0f541e89155130222a41b0891a98670e2c1c6894316d624ea1b1c3d507a617441b188bd06b60d6442e4c2f8b2e325c45b4b999732419a5f1c6ff202d0d8e1ea83d30c4e0d841b191de973313941134b7f88be3e725bdc043241d2dde03794250a850ca60ff832896eb1f0c5ca498187aa0f444c04b7181de30aa229c4531299229e98b866c88a7229c229895090b7216c4154453837e114c49849cd8b72445a229c45312dd272623891f709c2069c0d289bf030e108c88e49bf81ee008c1fe850e90b706940d383cf07a23514697842307fa008a229c85b12ae27241d281a908a621a41e583c9068e0e241c7894712e6262c4e6897688a7134408a84710b42229c023865f0b760f3c1e8888b0fce114422986eb0dd2153c4df80810d161af44b091f7126a33ec60582c501e92dbe60891f096d71c6c80b4b67825e234a5b0c59b18b92d4602490028ae315c45a6c51f199528e6023858e90b7216c4b749bf8aaa256a4d0c40713b926064c0916a911f1014201800d2849216e447847d10b5223e0df893090b726844ab885b12e6223c2dd859f137e138451e8cd51286218c5e3485b90b616dc4b9888f825a25da42dc85b025a25ca42dc1a1114e0f3c1ea83d107a625444ad8977098616643ba885b10ba247c444888f248e122c36d855508a128d61de86d4934326841c788a7079e0f4c4a88957200e1a5c2618e54914f06fc453893093af0b7468849d5868e4d1a4e1c6ff0f161a2c90b48a7914e04b44e18976939f0fbc8a580330d56447c3df49c3939225bc4e1894d139b4c04608886328560f2c1a8893b127e0b1449a49c39386255a4e4c1c11249270e45389b3137f06843ba85b7137e24644c0859912c225344ad930310da251c0648942937f515c4b0457183420f541e98571104606ba4d9c5b70766264e4c980e903623f5c4108729123e4cc420b8505262526b61c7927e92fb1a5c62e48a7914e25cc4a6838f038226fc4d9892518ee3fbc4d6893f01d2))) (q (ReplayFast.packedGroup 6 0x2bd42d78bad187534862d785d3117a3f9c3d3922119752f9e5f380d50045347e1c5895a94533c3c18b8f40944f289c1f08a289a3b119c231861f0815346e1d28c26927f105c98982bd127e119a68bc347000934562e587cf1a2718bc7d947ed8b621fb2688ce311bea045c7274d0fa08e093c1694cf5843e071402a94550fad2f5624a8cf497a343b45ea870517a1342e26984c917f1340e26394889a030e2c393499993323f5a67fc57523fd33f65198a4d185a291a0d9c1b3131133d616e833c99df1abc354802497cf2f9c0114237846e08aa607c49f181e128a405c80b0ba913fe38284fe99af1074334846099770ec4a284409844e13a4204943483a30eec0e84ca58aa2175264dc68513952f9e4e98cd696e7098414a4b6fa47a50d259fc18924012cae211854092bb1fac60b48b3868e21ea446c17d18b5200e46487eb184d05f60c3817c85170b8c14547fb8b26165459f47db869241e20bec17d00451d6e42289908d3b4d348e14121961e27cc34e812115be2dcc3c4812d162629843ed8c1110c61d6a3edcaa926022982397c5550e161dc2395c41928cd04865878af913e61e2434e8adf02421fec1d3895d0f461dd42658297037e29840d0875b10c621a47f58fe70fce4ad49c08ccb0cba03a407680eb02ca1ca4418872b0e6648045b78abd248e1cbc35e86bf17ce22cc4468a7b102e44cc0ba869b0fb51d6ea1583cb15260d443ad47fb8ff62e5458947fb8f862c4a090cb0f15f227cc3c4869d193604844018aa882431fec5898adf165627cc26587890d3a168c168839b019625745548a61207a2b3c077868b068e04823fdc7890d3a168c16887fb1625326e3e18aa91626200e98081bf14c1048695483cb0ab6218c43488031fd6201c3f380bf018606ac0b3812098f7006421247db8fb60b6c2074b73837e1a724a0d08d0ddd1d6e1628a7a80e70b745b991c903020edc0398c308d3b1a7458646f58b8a0efc0d1877b1886419c06d80d509ca17e41b8469d961e1bd43c489f309a62b7c34e8a9316260e9ca0e93590b2632f4431886910d62c0c2388fe70fce2254a0f88750eb6155c3758aed0d16452a34ec69d12ce25025b7c38b157925062698cbd162616bc1d3941b0ba60e2c45e88c9157a3f9c3f5941f07961ca44a08a610222472441849419fd606bc65d816524022b3a34ec9670d391bd658786f513e62b7c5b78a9312820e349bd8a610b623fbc07485c526f12dbe67786f593e631ec58786f505a12506549835f15f11bd656f89f30f121bd45b786b1155229844a085b101de164c9548b0326fe326a5b7ccbd12832aa44a08a60912f00243eb46f587361dec65288750aae154c58185a707362bb444b8c9b157a0f2c43488670fce1f945b786f5021a041c07b8cf514f6028c9e44cf58cc244cc751876a8deb47245eb8acf02ca1bd2652c3bf11921fac1e58c9b068e2b3c0c090ab11ca472416e8261194a073a44bc5a702be4b449bf871b0d5a1a9c289851107ee138c11387b5004a48f43289144909707941b6400b8622002a247c7b518150d7e1c684d30b2a031434d8cf519a6159c24788970fd6212c1af4cf5871a22fc46488450fd60d7e13c835f26b109e6062869b04f133a637b814109d932f62ca8af88d3b2be42ca869c996f1ab435380249883036c6214b6f8e521d6c89391448cbb197434986ea968f454437c936a8f131e2458846e78d361b9a090c1210dd644cc004865f0fad1ffe2f691868f1331043ff878915be32dc1c781bf168e2c4c5b78a60996f0a5c0df895d14c22c4c31b8af88f1306fc56f838f196e298436b8e8b12520e9468480750ca210941e480e910ca2f647f8855b185a1e245814cb7961e298457c8cb5874a24ba659c6e9252e1daa3ffcc4115be2c3c659838f13e606fc59583c910ca21a47f888070b422aa45308c2d01de1ffc2388b030d16128c8a580bd15da134408f4cb3837e2cac4978af898832c340e18c4115be2c3c4a68b1299370d3455e4c4195be326c4f98cb326f63102659d24319372c3456f8c9b19660e8c5544cb3871e0f244328ff1161e02345494c9b9936070a652c60526a5326e64d8ade993b114c289420184020c9264dd2ab13e6165c34e8aa9161e1df41df85c90746332465f892f0dfe1a2c57c847119362af43878b030b4a419c2728453094a144c06d8c9688a71df42e4878d08a5326e1df82d325820794686830d05be325e0cb837099071abc38f4c7b89a62c3a638c78915d920c69f88b128ddb19841a78770846f08dc6e5469d961e1a7458946c9872a258234ecb0d107e2aa2348c0e9037518de2db83a5125e16741c78c5d215e0f2434e869110c63f9c91092470c6e1bb436488311119319e1f891c2968f0e9c1d28b469303260487d4101820232da632c10119651f5e08087d68bcf04042f34201820208023ecc1010fb1002e080800a8fbf04043ef47d182021f42446c101111922ce08088b28fbb04043ee47d582021f52620caf912062a4a3ffc38f01de1ffa595c3a507462caa619c65f0edd306667d920f20b92f3667d905d27a2483a402d1d309ca08f2401c0ef023e200c4028feb11223e3c96349c99fe21dcc60c89c921352c961c783a3078621943b992070d32094c67489c98ac60bba4e1c3a304a6363c65e49a985b241e24d3d18f179926361c9897e8f13) (q (ReplayFast.packedGroup 6 0xffc2e581c30306170c270853d0efa1ebc25287ce944f194432284668c5f172c0e192cb0c5d272e0c191fb06e207bc960836d0e32125c3c792410ea24512317c5cb0386001c25385cb0386060c0288007146e18bc7d98ead0f9a275c11089f127fe28a45138f7493131eb44e541b38b4a13844c481c280a301440d98c998b96070c00385a509c226260d185c3193613840af8183209241343fa8039131106ce2e592e50b96070c02880070b9606cc1ffc7cd11764f5427081832092316c39483ff1a2906ce028877d094a172c3e780e706c2014425881b296770e9c1d08b3a876f3264302839705ba0edc0c99253288a0dc269ad29704b533ae3238540930b134c4c244a98aa62c22128c34715a901462e581c300a2094446487eb117a3f9c00392cb0952320e1b08107021a0e5c8fd8605004607bc06d92c1060e366417086b1190512a62e587cd07ba33ac69d40518b96070c0288007094f105c0d183970306129c25485750b0e0b7464c807325d21022028cca51406172c00391fb00a20d843e68d1280a303a4302822703de49cc40580bd00fa4ffc0284ceb9a6a25346754d3b96363ee45564d3595623ee458f4ceb963e217c5574251800e172c1288ceb279e4fcc80b83dd2652125c3e64ceb9a6a34ec2698ceb1a7935062d4861899d733ac5324d3d9a76134c5834d359a6a09440038d3d09a62c1c6a0948f163935069949243155a0e8c4e08b1b092e405a69ec5d30baa16bc2a98417190211c40038b0b28ce47ec253822709ce33fa69acd351a76132452e8ceb15ed34ee2e985d50b6250fa69ac30504a2174c2ea85af1a6a001c0c189d709510946128859315d6133c65285d484a332942ea85d10992133c2d88d3b04a2296a652c5570aa62baa128c00704a234f42e985d50b5e329469f9017092e1c648a289cb93961d4269fc55715e509461288d3d89a634f2128c7830346011c00383970b96174c2ea85af194a490c1b083bf24a203a40868107079e0e8c7dc87cf0e821cec664886301ce33bc37f884d0d7a45cc155825116f1329657a8ca5161534f65788ca5160d34ee5748af7194b133c6524d398966000a69bc5530c4d34d62a98b0a9a671d1419c4d318b2e2b92697c59315b934b61c98ab49a570d0c3b64d298e8a0d8a692d47f008651f2691c1a30306271a690c3af0fd930ee7f292208d0750244fc40078b96001c27086831876105c25381c2987713842df85cb008e070c9558183223a10842118c3b0b4e15c42c74c3b8b9616fc02383d30386060c88e87af09c2412439492cb1a264f541ffc55707fd2eb602190ca8f5f039c25883608d07172c3e687cf219e12940e145718b4e11dc23c803301ee144224ec39b0b4e13842df873b0e821eb465b8571093912961cd85a709c216fc0d183610b1e11dc25591450e761d0465b849d80661e821ffc62f1875001e2e580070386060c69084a8805f0e8c6134007800e00bc51b8d1307ba1aec5108fd283cf1c2c4f3402f8b96070c2e587cd000e28dc023818306c61ca43d6873b07fe1754317831d03ce00ba1ffc8c10fca27c44f5911b13cd074e1c789f8805f11c42df87cf24d216a45e48370800f172c0e1802f0b7e074c29e84e70b12161c2ba8541000e12741ff8408893b16fc1b093191932408a1ffc02f0b7e074c29e84e70a82001c67f864b0639074e2e581c3082e108c210802f000e12741ee92cb094a1bcc0c687290f5e17b4341873b0cda43ec1ff819b03a51ebe0038423094a1bcc0c68729082e4b2c210849d07ba2eb425880e70f5d2eb61b08c990e9512969658417084200bc003849d07ba129439481e70e761ebe1ff84cf0aae3eca1ffd3cf15ea1ebc5d68c3f12422fd43f5900f0791079e06d842119de0ffc0f34cff8aea33bc06d91628f5f2bd42d78bad0f4d1bce1138be683cf4b2c0f3908687ff33bc06d84b10942272c1ff802483cf0da41ba829503ce0b4a252c0db0b7e33fc29f84e719de458a24ec00708e216fc2e5802f219e1f343e786b1202e16a48548bc9093a1bcc2a087af06e2070a24ec471082e1294801849c979306949ae44a581b6129401c894703851bce80b90a924ea1ac406d902f07fe017c39286f30a7512d623884b518721ed2003c5cb000e2f240e18d21882e062462d84e9076e0dc404d913708c52f2600385cb005e070c254cc5b09ce105c2a0845520460c7222acc5b09ce16242c385850aea0d84204809b127d0c1626484d315f905ce20b831c805f172c9534007a7e6172c31780071f66070c965802f21023d343af8304805f172c317800703864b2c7d982d30306011c9f9802f02e61ca4182c557187505ce2e5862f0386060c7d98d210a8100be1118d690b7e09ac28c80e7186a0d8411086cb09623c643a8853d1f361904033860703d215d420a821f081221fc0138172800f172c3e6800703121d141b181c2800f172c3e787cd0c5e011c28c81c3255606a4965818306c20d8c11087ad063a103425485350f2200bc2ea8ead1f5a3c3c461863b11160c145148f41000e205c41c92032376020422a4305860a3d02017c55717ea03a45e483cb0fd221a403e8807023e00247a4819d1fba41bc111802f1e5534862e5862f0386060c75992cb035214648238f191a42018c31f8321000e205c41c820904460b4a690d3f3187615446908b0a9877) (ReplayFast.packedGroup 6 0x5bc39a832706aa365a079ca63161a2a545688c592855031e06387cd15c20b2c1dc81bd14c62c545868a7d074a16d446a83510cc2218c4338feb0fca06bc0f0816503b62c142a480f283b716d40d781e1077217142d382fd03b6233c7ae42fda62e38ec33741e18ee2147c3b541db87361ca42ff91a481e71dbc385872911ca2afa063c7cd018e03ca01ac03501e706f40798e8b05921ca45708a63120a2a5453e81db28560324432875b157d03ce5708905152a26e455540c7837a0454079829705922b845318963161a2a5427e8a7d0b6a0e34063835118ca365a0edcae114c62c545868a95160a29f41d28549071a0d4417e40f38f9a00d60f080c909de06f427e80a901d22b845318905162a258c5868a9515562afc2da942b071a031c12980f3069a21944348d97108a1f9c0b4938720e61f543e881db03ae2bbc3f888711dca028401a8bcf1b9a37541fa86b689fb2b845318b0d152a0e94240c5b527f107860de8177022a2b845318905162a258c5868a9515562c141d285b528560e3406380c104a6166426e886310ca21a47f58845113e1f9c0d881af04ea41cc079816915de1f743ea80a1105a1fc404282cd044607842408485189a21720f0c4dd0a9213f40f084fa89ff137427f4e5183de008a6bed24b07160d346be89209c9f167c288480f98fa218c1d1880e92130d449a3413387460cfc16c813312111a7e2ce869e9c8f4e945e344fd8a9213f271fc1cf0f8138f607e86d71c7938ee1cd86ad0c3a1e82439cf771f5211146f7428b84ba0ed4145435d86ba194c439469f87461a7a632c16918c938de1c58cb90eda1b841774e3387721f0476b833c8e2f1c4438b85f69c63218c42690e89c4b0e346814e2390f62b4a5eac39b05ba4afc5ea4c35877e068c1cb8c3501ce17cc8ba864b004a269c378827d25252f5616e83b91c45062e0f2877d072e42ac12f83b905ba068c95f81f103de073c0c5914517aa2f5a711cd0d01c21d0c10990629c2f1ab43c786a70bfe36ae8eb85f69663098c6d54b2996525014598446b88d6477a6d3ca9d058a29ba17cc38b03ae4e1c1b282f8904f1a2c4134959890e369a4a8d2ff15410f561c783a70b5e51ac4ac895110ca3f9c7f883d5283d384e26685d49c0f164c3134dcb874e0e945a04dc1871a2a3a6c1c0311b0536f636b811126c536ae1da90b49b47131c2ea4da1818e31926cfc38f14cd3676a158a8699370e3452848618fce44ca180c4c70601212634d84c710c2212491748618b2a22544309238949b1a6c7b2473b8b7e105c270853b0e76123464d87b507ea1c742864a11949a2314508464f8c9e4aba2a2cfe71fd616fc9359381199616142a24d9b81c24a3a506ca0d13f535ee57e84cd15d108be238822e8b9f16b42e74d29a25235ea0c9c1931a51114e0d1845298d30e5c90d4b7f88b62dfa2f7c54718d108fe11f85ee8f1b1dfc3c643b787160eda59dc3a516753666003812096ef116c5bb4a0f876a283a3fec38d0ff90a6619f82988b9f164c2e74d97874a4b3a00ac5a70029364607491d319a91a1624686850c960faa6c7c38d0e4d28761d183a7143936362cb838f0c4d36261c78afe9b0f0e64070879c9b0b16545524d83827231926c0c697197d35fe8b783c888af197c1f0845692130e344844d7d8fd62422404c5af101111ee2ca947484cf11ec1334d7ba1be1efa6bcc73313d135de0cb89749aeb191c29d4d7382ca1af439480e9126935a66728fc88c571704840862a9acf010c2054d659d0608b47304d158b2a3452232c6c508c9358636287529abf1e048774685882e473c20b85bf091a326c8598684825308b40944d5b830e246a3a5c74b0a81355e24481fa9aa71f8c701467f8cfe190c36c4d519f763d343b38fb2946f16fc2558a36968b1c2c5a24d4f8ef6169c8fb4077a55a01dc4cfc189133d09163be8244883b107432285408e1317043844d4d88ce118c6a3c61f213d351627384b49a87427c0b946778bda19da3a5c4e70e9534f62df87090e8a4c8a01fc043007e143a035c06b00de44721e9c5bf07a5344e0ce891b01ed32ee2cb8d3e994f1cfc01246fd89ce1bf264dc41720253266335840a831f063c6534c838b7e12e425b850508ee320a37ec73f0df9320e32590c097eb150427390cc965715d48b149cb8842190c2c29310846f010ca1d422f99de452a115c22b046e375c1178f0491ff17a48e543ff8b120ffa473c6811af91ebe82388ff0a811a1634286d8894f43440388b2a87ff161c9d48386876f0e4c5724051889e110c6ed4007800e32642e581c3000e4b2c1ff4007993601444f589cb094e0f749e785cb000e070c64183b700a234ec5738cbb11ce1af43d7932917e91ebe0c1800723f630fc39487ae894f172c0e189cb00a2001c2538bf51a2534ee2698ae29a2b131c41b4cff81264f220e8c5c30306074264dc5cb25c928f62d38a3c948f118402184669397172c00387cd03860d8493487cf0c0a272a51bcbc9047918be2ba900a894b057c9b741b387420e8c50a40518b96070c9658051094a18bc64d87290b96001c0d981c3124e0edc3e683dd26c2291c51b92f92651291e2088fd3148e1c145264c9b8b96070c0c1800723f61ebe824854109ce108c2108cff0de518be2e581c3000e12940d98c82894b172c0e192cb0c5e0ffe00385cb0386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272417c8991036209540188101027220340a64055806a1dbc06c826b16722d5c26c877d08fa01ec08a875b0f9e388409b812f1bae391401480a900aa03343fc87f10106021421386630cea3d7a3adcc1b07a61d6a3b7c0350cfa0b323adcb4918461a345f7472180a21c8239ec36b2355014639e805110e51cf621e84490896377a39bcdef274610dc6f14721a89e37b238bcb5f1ed50dd61ba919a80f701ec01a870981b2310a171c36b1909055e1718157231901ee5708b1500f62a52347c3fd093d1a1e1cc8c8a84e74e1c4988272848b11c412241db8b520b740ed9421251a04f450741db87320ef438c81da8b831a3c80f45ab8a9e30ca1e1c3b9109a229415381fd27b6487c83143818e522cfa079c54f195d01ee079807b070216dc58c438187020e9401a83c326b2218c7f58fe703621ea427cc0e918fd0f0e03d8b18870301ec1d28b19161a09969ac88631fce462a122cbc9040716fc8f687231a52108c39e41e1963216dc58c896f155501ee01a867d00f5000e00186a50d5634e43a887130e41000e2d49421217a350438c86d3000501ee03d8035186e080c0f0423f873217042d4877b08e2085c5e480fb01fe1a540119163093e30e402686a5009e031c3a88c530f821e3c9f242178b8216a43bd847109321c8c5e48bcf08461a542518c390f6a1d4427389bb048907862e083a50b521dec5558ad104a611c45e492b70786218c43481e10fce03a424c8c810e461af457784230cbe1a5496f86e4840701ec1d280350b524d64431884d0e121af43a285c11556062412990e91c6603a417282e304061c8c211869483b71c4c34384b320c6099410b80e080f701ec0ed40cf93b217142d48499179e1b4439b87b500664b743c6407b80f600d406784f9074a08fc0b2935910c63fac2d5423f89f20e648ed82dd26a60ee42d4932111ca1d0c39b81cf28ba0e0411f819c8b5706bc0d585ab01d2125c24c40cf806a19f4067468f83fa08e2343c5a90e6e09940e7467d8b8a040c9bc40cf806a19f40678165074a0d349ac8c8f17b912069fb81ae819f0ee41d2834d17ba2e8c240825306d61a1c9ac80e9019e218a327c13d22c512061d2864f01d2120233ec67d00691a1e23885c5096e2f3c2e2847106de0dac1dc85a906660cdc66e813d18ce016a33ec3a5186e0f0c431884d1fd60ee45868aab0b6a43fc1298d9701d217140b28499179e1af415381fd0cfa0dac199467d8b8a11c41dc85a90ef6237439b867d1c660df417293048cfb16a439b868680f7076c03d8034827b1a9435581ce80f70e942d4877b08e2171433e836f0b1e04f49ac877b0b5211c42e2836f0b1e0dac1dc88631fd61a3c0d881af01d205945e78499096e1c5c3de833d0f2a01ec39ec69522c51c5e39e8ee7039e13b435586028cfb0e9433e93588d271e7481e862305711a3e2da8b0c8d0f276438b8daa8cfb17140cb867d26f2193a33ec8631fd62f4a327c5c508e20ee42d4877b093212dc39b88dd06720cdc03d82e50d2a080e61c82028c571aac6a044fd84a6501463c93868653130c62b43239b42054a079c1bd14c500d657d8ae1006a0c8c19482c701e511b66a1867481e729f40de8a630b6e258c14b83a7022a30dc4828a950792040c43188651fd63f9c4228853270206c466581650e5203cc9008abf06960be46c1899086532c540de8a630d0e06e4555432385920c8a079c3a714c62a5407993590b7e218c66a8fe70a8a14bc92385310d7a24d2191c035037a0b2c5558b15186e4bcc4b742fd85ba0e6c3a181cf01c2255a160c5a70f421c5c130c26105810ac6047802285330ee483188e50c9e1f0212fc5710975054e261815284771f5494a41e382aa056c01141e19fd60ac201acae1037a00d45318b15162e0e948d4897c806b00d457040c78d96125c3da87510e4102b612f9226806b00d40638b1915a207841638aab068e02b4165862b261a29f2056c1e1058e02b43688421059624e2056cb1515a207841638aab068e0f2c43487e7107a218c42a884d04d6258c0de8a631672045414c8abf05fa0ca435e82cb14fa19840ff823b04720a9c12d802d06ca02b40f1832286530b1c5558ad1162a16fc3e08375059629f433081ff04720754163839b1fba04d45e791d3052a366c65b42fd858e2aac1a383cb10d21f9c41e886310aa09ac4b181150e520b2c53e866103fe0ca463e823b047203c401681e285330b1c5558ad1068e0f2c4318feb037a298c59c85bf05fa127488b8165035e15a414c42fd858e2b441a383cb10ce1f944318855160a0b2c56882d915562c5453e86610fb63f74397872907d62bba0f0cb15120a2a540de8a630b7e50ac43487e720e62bbc20b80a1057a119c32c861f0dca1af49898fe10ea21412063cae1031206f45318b1516320e9453b8c870e12275c5828aab0d7a2afc1c5834d0792218c4348867109a1f9c3f280c7059629f4330872f15de105c0508d4c818f2c544828a9520e643a457780e926e100d6063803515c206f45318b0d15a21a3455f88bb187a2c1201acae1018e2c6458685c5172a0ae41dc85ed0bd217ac3de8035196e1ca41cd93330f361e6455f86ff160a0d342a48ccc818f2b8406381bd03c1078e0b3816d0faa1f443f88825010a078c349907284b311b4360868f04b219f20f0ca6303b72c3456885b5068e) (ReplayFast.packedGroup 6 0x2ebc68580c501d61a6c0a98277024644cc01687d686370e744eb8a3d0635125e2a98aa6863716c42ab855317622ea45dd834706350e76556823f13ae28f42d88007073a285c50a8a07036628641a3838d1c0d0e7600384d30baa23243f58aa128560e720f4c1e917490f0e3a984f925010a6e1c685930e4d0886a158a8483d350ac5c1407380e607a4550407380e607a455a419f8d321dda0c5c705157501ce0de82d103d2067c03987dd0b9607d40af818b0f9e30d20c5c397031501ce4f587dd024234bc2a685ad072e0efc3be81a30b962b8c56e84d3246622f445f88c1114a227c7f887e50786125c074860504422f540394221914a15341df8221158e1cd414d861714e605940f28c690ee60dc437f809924be3fda1e1cadd09ba0efc3e783cf15ca039c27f8f910d7a1b440a3835706a60f0c3a782e12415125e1cb83bf17ae05940bc81970c2e1ca48a284970ee60c2c0f882e10f690a6e39a829a8fb71f6c57147dd800e0b423edcae515162b7456f808d206a17ba0cfc1bd033d1ef61d88ae315161a4456d42f78e6a28b214dc855109a0d2417b829b13050d662a68358833f07a40cf479b94523ab20fac71b26fe0a24931419f93d62b9c2d7819f15b61654264879b000e07d456f479b899216542d78a8b04a6495457287bd158e20242a6855315be1e6651e8adc833f172c3cc800707ba2b9c56f87310a9a067c572479995ce27ac2e58a8b0f322b942d4879b0d0d1e663cc8ae28f371e6c57147bd87620b748e48539186203a439481fd0f4e3fec152479b8d1626120fac54d03ea4bfa3ccc69913091e464159461008d07a60de81e88edf131c9dc4743868e2f2a365cabd0a962ada350cabd0a8e2aea348c5af0d8a1a6c810426d8b9609b467382df154d193e1fd934887ff15342ab93cb1d7a2bb20c5c18b23b50d162a88e1283c307844354285959e0d1453d41e983d20a1454e42df8f9a22ea142c1e913ca07a414282df1b3215340d183ff077e2ab443d8351068e29b45ea8a9e87ff172c1ee8d85273222f47f388d115610f762d486b10d0d0b7e16f83dd15090e7651e89d717160e745c143dd87322ab4269835f154a16a41ee812128b60d441a38a6d153e0b748e4853925d2439432743dd947a275c5538a9f073b154c45942df950a2ac41c683a70792218c4358fe7112a462ca478121147a2a9a142c1e9050a0e5c0d1826d077e172c3e780e70da20f3c00389a706f636642d686cb0b8e2abc5568597071e25844bf899b154e2a941d0878d02be2a7c9a985f6850b09b42e587cf01ce1af46e98a85155e33c4556426d955e0be455841e983d209b44f341e9850a09b42e383a305be0e6c6cc85ad0a9a0e7455c859509924e64842945b117a230c1ab8351068e3f9c426880714de2acc468818123922b1407482ab054a047c35e81fd017a451442083750e8617fc920802503d20a521cec5c70b960f746218c41158249a405e80d509a617e4348927285bf2a1ca02886b112a0b7c55d83ff024215341ce43ff8ef6068c691882b06c22ae41eb8ac485bf154c1ce428584da279c13682851b3216b41d1854d0d422b0a142c26d17221f1443588950b960b7c3e780e7050a0e7643a8ac0850b0efc1ce85cb0a9a04840c1894306c20a1425883ff28690b7e56182f9158909b616f826d05a2001c09085ad124e11ac2e888c90fd6235400381210b5a249c2e888bd1fce234446487eb03460f2c4fd89e1068e0efc5ea89e88eb7068c29a89468b9f249c842838d13c511ae2a6812086b31cc461f42df85a209b46cc85ad000e1dec1d181a30b96173c3ad93f30ede0efc2a69399210a2324182835b06b21faca2d88d5068e1e445ea8acd09ba11ac16f479180e629c216fc3bf0b8e07940a682df136e1dcc3c8849701cd1dce9608c9706191dbe9f98d9907464e6445e88c9060a3f9c3f5945b231623541a38b0b15062b5c16e814c8eb73664064871b060a516c1a8834724c6079453845cf8b8e1dec0d185a90d620f742388c4326fe49a44db912c84ab4fcc57b8b0b04aa2a42183d329194909b613689f90746173c6cc85ad071e249c18345cf93f20e3c49383a30b960f246648cbf10c6219443586ff1fe222544e083d5273204848fd81830b9e1df41df836113ae0f3c1b88a0901d21ca48c183d3140a31f451545cf99fa28440af84e10fea2902136c2d11b32001c13683a30b2e16b41c783078a9a4212136c26d279e4e644648b090fd623541e58b1b15020d1c269814d05ba2b52136c26d072e068c2e5815f0a9a2c7c1df83cf0f9e2c6c073887b0da20d444d3884b150109b61d1918b0a9a247c44a826c85f3165c1ea426d90ea2c6a12ac4c92839078644a85ee82ef2a6c6608a88829b07941cb83071a1a051c37f85ce82770a940749344810b0b641c88865010a214c9ce41018b4a26fa066c7ef02ae1a52042c77310c621942078ff104d900d601a8ae0810741ac3c68cee80ab05ec9cb4035957e01ec58b81bd006a0b2c164838b0f6e0f24432817700aa2a5455588571629015658a8a95164a2aaa01ac03500aa0b1c1c58b1503c2298a02ac085006a2c544278a6301062a5201ac76f058e1edc3b7803500aa01ec3e780d9057230e42c88ce2810b0d2c53e408387161dcc1e48865034204ec7f88cf710a621144318feb115a323434c855b14fa)) (q (ReplayFast.packedGroup 6 0xeec2e587cd11764b2c16a879d01c6044465890110bf2460c97487190e260dec2c082c3041e1a2447c879703691e7645d83990ef61e72425c16510ed07e64668a6a81f3218446140d383f229ca05dc26301f211d406980ba90572c445f08ad49023145c478480d8ca61502404c103190118ae2f485eb0c551fee7d98eb30a3a3e6a3fcc4351f391fc60f684b28e971d2c45f45219d5a14847ca479d8b521e746588471036919a6334866b00491fbe38e87150b0106d60d181b48fbb0eec0d1914901c20c2a3a5cff1289a512c544927715351a561078ff68d1f1d2c29e40ff8b96327a07dc5a508e203fc07d86950d1e008a25ec77d0b8a12f23ebca8910222a42348ca5114d229941d886908f732bdc580881115950ac64fc82b113e11b265478aff0d922bda158c6c913c5025604a82b0847f08fc53247998efa2d9a3bbcd3f05be2c223b9c55715b11d061d186548e7702c401146878b2e299a32acc9b2109157e2c98a5e8a8b165c588438596262494549423f94a2023453341238aa62b72063c0c7161e13e42af80c715be0ebc2d88123047e4f341e4886510d63fc444a8cd327962c4457c85570b2e31c211fc6571621048e27c839d0abe031c56f85b102464f2c1ff80c915f2265c567412387322b7c1d785b10b96048c58188bb0f9a08fc65e8b6b019e2a4c07487b9280908fe2e888c901921fac3078ace824716c42c98c150e4e23241c687eb152623541658a7a818f13e42af839d018e048c11f85450709186602383d28a8b16c458d838f12c212362ab8b0705be2bc21c2c3af0b622c6c2cb8d8d07aa0d1c58e89d715a508fe11f83af070a154c2ab848d05be34fc6c08ae8891b2bdc6c08b08870b16c41c2804716ce32921c2c3af19024ca407486bd0362094640f8feb10a2218ca46423f875e16c42e58657047e4f542e8846511922c7c3f5894304a20f2a11fc23f048a4f3a11fc6570b6249b413d85d101d20594461937123da1f9c4bb8af282472b8c11f812285bf13842df84170142118c1fb888d08f203ec25b42458f220e145b3423f8aa6155c56e8ad909c243d420b80a115ce118c39d83f701f62232091c4f90b961f3c1d78ae50b2e09ec940816501d24dc4a368ad8818f157c27c839d0246031c11f8553147a2c1a11fc5b1047e28f49f985d111921faca028a9711aa0b2c53f423f8b96085c11f80e905be49b40a9c593160d031e27c824502a628f465284170142119c231861f0aa628f49f983af15ee131c3f6883701d2031c5854153947a4fcc1d785b124da1c9c13d85d108ca03a41c681651186232444587e70fd60f2c9b88a3d06a20d1c24689d702a62b32246ca9b08a30b2c541415393ae2b245658a890cbe13340a9424587321dec27c83af0b62172c2d485bf042e08fc238854501d203fc07d87cd0d0e2f240d8869500461e743528feb104241440708863123e0fcc210940510be34945cd412382462b8a10bc5bf0ef616a410b8244824713e42af839d0c32048a063c0c70919048e27c8a3d1a5e0ebc2d88adb15ba131c66985530fda20dc40c88c301d22b9c0b2888b0fce4dc456c865f20e60f8434d845102462a2a30cc6190aa61e6230cc5cb047e0b7c5738d2f1ac1157e0398a6100e613e41ce855f14b21864532463d8f220e141e946198746186452e8d8114cd18661d18a670b2e481c65f89c114a21a2c302d06b14bd157e03984f9073a157c5328a3d287e28f430287fb08ca29a44eb861794ae29741a384c723b118163848a65147a185ca1f87fb08ca186459489d70c09186643588950baa131c52e4617874628f48fd85cb0b5208fc23887cd0d0e080c34586a501d203fc07d8d870d2a008c210905126220fcc35e8617164638c4a0246178ef2133452d4605a80a2c841e5455f80e629622a2c23f07b913e60758a9c892f0e3c2cb8496894b056c0ce44978a8e1c9a110c3a50abd07be5589303153d05662cb808d099a409a075caad00e603ac8218a530b62165c110854d0aae154c24b839715420e941c791ef035e06c44bf816501d213e40af8159094a476c4d1819d03de2ee40478be6894b2a9455484e102be12943fa8ba70dfe345a27ccbc126e22eea24bc5b10b2e2a841d2838f240e25fc5c68b87171612945c442218b2e18f455041e189a624f20a6c593154d03ae075814d0a9a2aa20a6c07301d6294c5578aad073a16c455082211b0a23840f08aa902de36142e888c90fd623545528a9f14da131c16e80c9029a2a9a110c1e115520b2c5b58aa714da235c2f741e19552125c55480c90442078455344978442218c7f58be1153d0e76039904284ef1244a1540eb80e6294c5578a3d092e03aa136c18903d31d1c19c86550a8103ae075826d0fba16c451e8bbf0ba223243f58277073a23540f4439d8b62174445e8feb176e0ecc93b8c3f27022e9439481650a8a0ce418dc2cb255909de2d88bbf0ba223243f58221154109b62e580eb147a0f7413b85b104da23243f5822084ef34bc5db83b3078503ae51e8497147a275c18d80eb0b622efc2e888c90fd62a8446a822103d30b2c536415387c21144091c40d0cbe41cc374868b0d7a098498e91430e821862075c5b1177e174446487eb000e07a41d5928104f601740b380eb17664d645c740eb91921fac30788c30fce201c45f8891108a26945d88a17170a) (q (ReplayFast.packedGroup 6 0x3ac1d7804b0b2634bc9f98a910c5608aca028acd10c63fac7f381b1035e4bfc074816516162f3c1dc81cf11c9012e1758003018e14649e580eb075e16b413d92810ba205940b780e9117a232442688a50fd6012c1299405158e2b741ac84dd15ce0ee49ed88e503fa1ca415385230d7a4772025c2eb0006031c28c93cb0b5a174445e88a5109a03ac1d7928101d209ec0b7816503422a245488a8b09ba0d6454d83b927b6171447281fd0e4e1ca41ab835b0a460a9c8ef840d0d7a12fa001c0f30006012c07f810b14a20e340b0868714ce0f542fc4161819228f452b8a6107420d1c2a6873519720b245328661149d03fe079804b14b103f656a822b162103ce001810b02be17c41ff80ff074a03f40648dd302c24d644318feb0bae059490089a30e520ac42cb854527b2416c58d835101e50ac600180fd0216057c07f85f1074a0ffc064816126b2218c7f585d702ca268c4328ff11b1e0c0c69f416189922a4c53588d509224e6207ec0ff074a0ffc07e816126b2218c4328feb1fe220ac1c08597240e2f84587416181fe0ffc0b040fd87fe17c4001810b02be172c3bd85a707321c6c45d937f01fa1f320b0ca8905fe2a4a07ec3bd0a26144450f86250afa162427193c3061e12cc3e085f3168e1adc4a580bb02c203f45be40ff87fe000c30b80c91a6203fc9cc8ade81ff000c30b82dd01920ed454588bd117e36cc7f880ff0561185e1ff860f958e08ac56f43ff8be2000c08585b102be28f430783a507fe185c2cb92070caa336c2ab8af118e64dbc57e465591921fac9f4835114fd185e1d284e126b2219c43587e5112a185c2c893d527b2144458d835126de198437f8cbb0ee1185e27785b10eee17421ffcdd3074a13241ff85d71532185c54b85b10ba60594270897f099a305c4328ff127761bfc3fa836c8c2f2574464460f8006042c51e8d3109c2057c5458ae5072a183c488889515c634c42d885d112fe1dcc4048ada8c1f512c462808d0dfe1fd45fc45f18592042a1ffd1ef153108ae2a6822a87032b540468ad28563301c0468c088007012c0018a510562000c29342b18b62000c5488c1511921fac45e88a505622a6c54588d514d60e04549822b0be22a221c0c9d70c1e2a22158c0031522164c1d98c3f06b21f5c3948b3f1525076e3668a688007012c0ed855f0562297c52c943f009629943668a69000629849cc85ad117a232432a88a50fd60e8446a8a570be2293a001c9d70006185a0edc1db07020ffa254cb1326e22bd21c0c3a506462c2c9ac88631fce23447448ccb16060e0456643ff95ba164c0ed8ae702460ecc61f927704f61ca4563816524010c0635e817283b716c41588301074a0c8c583935910d622546698af70006076c1ff8b0304562b32191c5930aa6363a180cadd0d2a0ac42a985930b62174445e88c3114a1f9c571832315be30f456381db0be22b6c1808a72864725242d885930ba222fc448829713ae000c5638adb07564a0413d80e902ca059c191937115b10c8e34d83228563012c1588a510da612a41588a971536253454546d3895216c4158869513c62a5c5458dd312fe19f454744a995320ac602582b10952299c52c80ff28d629a2366c5af074e1952364c96115b912a615893cf0b62174446487eb095250ac57244a985624f3c2d885d1117e3fc41ca808d0e4e2b8a158c04b287e16c434a82b109520e549e58ca50d9a25fc40486c88d9b25845834695822a042a344cb3b079117e607f8a688be30b74507884b198d149e2a98a9082a717542e884d302a513262cb8a98894b16fc04d8093082e08f4808872301c50c0e181944a80570c2401581d088d71c1456e436d92ea2ba2181c6ff18250bfe5f0881d1152149a118ce2313d108ae1d5816f1156157413d421b82de365a107c517101a453a0f5c1eb1aa6375a0f5c1eb04363b520f5c2310fc63bc20e8c2dd244a04140f1410b8b96012c0e14105834e2cc2025c1bd009604142e5811125ad0416025810b073207ac0e8810517ae065c16a820f228a1b4c36680e10fba0c3417087f0841f2f5c0cb839922ea17cc107822b23061a54070422b82fe05e41dd81a30bf217c413189a6841f0e642e483bb262e28bc3ee410b81fe012a082c1050216078c9e441eb85ba06049128bd7279204140f141b594e20d1c539404ba42a012c658874b01c640442fc91831b1606649f181eb06da1bfc9658111036a0eec3dc886107ee50e416141d1830612940e8404b836a1d2c9ea80e319624b2c6c59011033204842fc85ad04560c3402584c9041e215c2e9422ba596362c08883bb08d61fbc115836d249e0b0a115d2cb08d61fbc38a871d024216b4658817f022206d42e587c90776068c015830305fe2d5434484190a2e40ac1158a01041d1a2691e931d27a511ae09084c908d61a2442b85d48e9706d42e587c905aa4b2c6c581210e9a16b442e8861061a07b42c090c508d61d2c7ea87591ea9218696581b50dfe1fbc3dc485d8b8e4b623dcc1210b5a11ac3a541d1a3f607423ceccc113d11d2e9e7874b0ba1083e9ec820f0ba5132609085ad08d64fcc2e8879d09921ee242bc8c90fd622f47f3885719822354563485791aa2b9a3cec8bd1fce27ac46889fa8f2f164c2f784dd22611a26090854d0baa083e46487eb14e229cc5358a83075a4d620dac3990ef6) (ReplayFast.packedGroup 6 0x297c2a3855104290a6e00a813b002a297c5328255068a17bc10aca5b190229820f9c69b113e224419483e10ada15bc17784fa83cf0e940019359150d05fe0018a5482f307cc539414d874a068468085610aba164c9e78a9126b2218c4328feb109a22942eb81650cfa171424c8723042e053435e840d1606094c0998b9d054e455456682d703fa1ca41dc833c8277000c55d8a8705362952073c163034a43da044c215076a01540114015837a172c09d81e7002a0b446de8e8b0dae2e540888d8b242a32c4071817f02f2404401185f30f9e48d42d383f70a26143c01984192479005609d81a30f2204ec2d281e7077e17240d185cb097a1e342728015079e1f3c07386d10e9e06041af401583ce04ec00180150346169425e84e508e2114c1df83ff228a0ba45eb837102ba144c044902f007a4f22174c3ff228a00540d185a5097a13949bd83bf0b921df40c0817f09320ba4083879301ee32721ffc1a30b921e3422984710f6a1aac9f642e98be60ba46e142658b4a163c23a810083cf0ffc13281e7037a04ec0d181210b86060c270853d222e194448d92cb12ea1244039841114064f5439485af0ba64ee4a3a88bf07623fc492b8bb488230ffc09d81e7037a04840d184e10b86060c29e91170ca2246c24893d512ea1ca413289eb08220f542ab8a3a84cb2a6c1ff81a30276079c0de812109c2170c0c1853d222e194448d84912596099458f8ab124aa2c02248c4e10ae2353a1ffc1e7037a04ec0d1879102410f360c091c902ae041c08680f719fd0d7e1b8831f82ba0ff49ab919484cb06f44fd41e783ce06f400183e5063e0f342698265158e48547ef8f0912a10996001835f074e099218fcb1d09a60c7a1f2c9fb28be279a1e6cac110da2b8a1afc86d150d0c7e573941715890c1e1a187350b55079e18985190e9a172c3e6854d0e6a3f520bbceb11f6214747cc413b82ee2b7418f8177027606f40f3836101d227c4548807304aa2a9c1a689c30d7a2c1c1af8875060e2bda18fc17715ba4b2c0f3c177037a000c4f88abb27960d3443d8b0682ef05dc0c181bd0b9604ec1df800303ce2ad4091870b063e2b9467b83cf128624343948ac70fca34aa18fc12313d62a2c1b080e90b921df40d18ae309a649cc05e80c515b616a423884bd0eb63512118c74524c1079e0de817702760d84074831f00e6079c12a82310a4e21d454b4231863e01cc0de813b02ee0d8407481e704aa060c69e834d079621942a98ce710ea08c42b4856b155a0b641d08b9c83cf01cc00189e313ca0e8ca028863109a43a435e914503ce1ca41a6855319990c7e965817684ab0d3496d417784aa2a2c18f8073072209540bb813b037a048455085470bde094c45f88c3118221147f888070fca33dc572870b02c21e5c56383df03022f5c0748ae309a609e408f8adb017a16a4828431f84aa06f40018ab5024217bc46087e502c2485456341618e160582187c3a1133509560de81210bde23243f582550a6e01ca12ac1bd024217bc46487eb0a6e06f409085ef11921fac0018a8726b20e8490a8ab282ef06f44f581bd13e617bc46487eb092206f44f985ef11921fac2a3800313ce0f9465589e113d208340c0833903ce1ca41a68ccc827705dc0018abb15222c2c1c885af02762b749658aa712de2c1a09dc17715ba05dc5818b0b037a27c45488003157609541d3830326b22b3443181811fce2134a0f8cd10e521af419c81fd242a2a9c129813a82ef05dc18783cd030247245508ae7151603a412981230b5e0ec42c985d126fa22f4394884d063d0f361878ae7158e048c2c99276861f05dc039838b061e0ffc8e480e90792218c432884d079a15a42b585af15361ff4558449193c650144f243ff82ee01cc1e685690ad616bc54d8ad702662ac21e6c17700e60c3c1c583c910d62254673430f87460e9c5584177837a05dc965812082ef000c2f788bd11923f9c3f5921502ee0d6c187838195ce3304563435b958a3304559430f9956500c56b430399820f3465542ff9636134c4fc416186864eda085c0fb01f3069427284bc81e71a6c26380f90b99012e52c8a69124a2992001c2eb0006031c039804b02161a1c9cc88bf1fe208fa025c0f30b2a012c9bf868b02160bac00180c700e6297475e8a5b14ca133432f8fdf28c61baa079c2eb0006031c2a6816105d6042c00180c70b5a01cc07585d111921fac079416185d6042c001807314a1042e1758003018e15340b0859702160bac00180eb075e012c0af80c70b5a146469884c927aa03f46e9940518ee173c4318feb1fce175c0d892ff02ca03a458f82b188e2268c9ed85c519ba12da0b0c2eb0006031c2d685d111921fac45f8ff101d6042c0b09405039f2b940468ae282c32a647dc8a8a82170bac00180c702c21534085416185d6012c9bf868b01921c6c1cc800301d60ebc0d0815f018e14642b0860f02c2094ca02838d09fa218c20781d525e905861158a8882170bac02580c9000603ac1d780c70b5a174413d88c902de1fac0859405158d042e02580c9151103fe2698b1c8097012c1758003018e14649e793cb05d6000c075804b018e16b42e888bf11923fc43f5851901fe50143ed40ff95322a446168a8a80970bac00180c70b5a146403980eb00962d0c2af874114b103cea028a5880970bac00180c70b5a)))) (q (q (ReplayFast.packedGroup 6 0x2a1c542838b044225bc6698a9b151e1e640bf408d8b6250ac435889519a6076ca15886310ca3fc4046838d0b6215340ec87990b4a2c442ab84710b8a2f3c576872311ee12ea0ecc1d9070a25bc10b8b1e83b32ac44968aa881a70764069814d0b6201740448a9715fa09dc2ca85d30477130457882df03e7153458741d981a602ec02e80890a9a2c3c0ec861881a7053402e808901a607ca11cc80319a507ce2d8800303e62a3c543822119a507ce2d8942b10d6225466981db8a9a2be416f9400819b033442d40d3852e053402e80890006034c0ed8a87126e2a6433e87031535076ea15886310ca3fac7f38ff10bae023433e8b1f125a507c28f8b1081a70174044877b01a614940bfc54d1525034e3bd80bb029a01740448003071a50ac43188691fd63f9c41e85d702ca05fc33e85250a9a2c4c1729247283e522435e87290932474c25c858305d2328c576901f05922b3c06982850642075c331823883b302841f7936f08c6107c07b417f8ef619f42928ac5157a147ca0f414d80ba022400a814d14ca05fc0e7c003002a29541c5813b14a2297452984c70d22256c2b4856b0b5a04cc5308a7714ad05fe00a8a5114a650144328ff1047e1dec2a683d314c1053600a8a6500ba02240a680150006295452e825519a616b453081698aae0b7c52d414d80ba022400a814d074e05a20a6c015000629541c583c910c621947f38ff1047e1dec0a681698cfa29a20a6c0bb0b5e1ea435e852523a612e453082e90a96296a02ec05d02fe03c40b4814d0b2a2bf20b4c3a50b62068400181690ac216546c28dc115722a3c129940512de04cc110886310ca219c5808acb0baa17147f5884d081e1f942eb82d702ca38cc1a687291c6d05fe02e8089000603c40bf859527aa2bf455c8a8f044250ac2ea886310d235ec7f58fe7107a175c16f816515f205bc56582c901a60d2c0eb81cf16021b5c2e28e3d23a64cb412f41cfa48e507c35e86df0e5217020a6cd01029905fe0b480f08277165452e40f18006005414d8a5480bb022408a80030b4a04ec0bf81a10b620e940ed81cf0ac22ab44b58a971582094c1c6935910c621947f5840f108a175c0d882db00ba03c413981d903ae0bb4069823b013e37420e7c089027605fc0ed85b1039e17420edc3a50b6206842d2816905de0e2c11083c90baa218c2668feb1fce175c0b2832903e60cf426481db15190cf61c583c910c6229426685a508e217143cc8bcf09321c8c368833d068b02841f7904b08d2273c5ef433d881a15742b08aa320b633745768133019e148c56487290e790ca69258aa328c20c8e4368aa885df05a42cb85b10b4a000c6ce8a8709f22b0c435838d12de225456285d508e217145e784990e46133436889cf156d05fe00a817f14c9079e3be83d282ff005409d80890b4a000c0bf855b0d0e29545288a53009609542ea84cd14b6076e05083ef08e217145e784990e4647a44e7417f802a05fc00a81db0efa095446985d10b5a298209dc089027605a40f3859716361dec0018ac10cfa149458e886d161d079e0f382ef044217542668a8d05be19f4549886d153508861c5822085df079c1d2935904ee218c2ea8feb099a175c0b282e50cfa07ca172c3a526b2218c7f585d702ca13347f380bb283e491c39486bd093247b48e984b905d22bb434682e485d34db420d80f685cb4a7c80f8ac883e712a457a868d01420fbc42d8ad7019b118c20d80cc83cf0e940018d9d10c621ac7f58fe7112a175c2ea8165099a2adc4ba867d157a462c56241cf9a02000c13b8b9282d316c42e888c90fd634040f3413b81120054001813b14aa296c33e82df14d221b4530413b802a04ec2668a648277005400185d504aa2952060c01514b1022609d8add011204ec0914089839e022409d8d2f002a000c52c81a10b62174445f8845156a2a2c5718adb15420e4434d84c71092094c1d7827510321fb406081f303aa075c0b28ad926e2028456f8ded02d233d20e7c0890276005456e81cf0aa2151c141cad919022b7a0e7cd2f14b22b742d885d1117e3fc444f88bd114a21340018ab515162b8c55081cf04a60ebc232827b15ce059423882170b8a12dc56f860f0932103426e870b09f645541ef8729289238cc35582e50f7d022609d8123027634bc00a808914b216c45458ae315b603ce07982c914e5022609d808915b902be7f58fe7169a4e02044c0890276151c2a88ad910122b7a044c0bb08fa04ec697801512922b7452c8ae3034216c460a88bd1fd63f9c33e8ae70eea0ecc3a992b52702332c1e186bf00ba1ca456f84dd070205a48ef8089015e11bc01387d882f32a2c0bc8ab4842b0cfc10d413b842a04ec9f9814d07160a0c5478d03152d0a0e9f9814d1a0209dc1418553160d0a0e9f985b10ba650ac669886328a635ec7f5828326e105360018ac115723894543413b842a04ec0a68a910a8e15445498c811519053610a813b029a0ba4583942b10ca3fc40468b090cfa085c9e542e98aa604ea0a6c21502760e942d8814d161650ac4318feb1fce175ca0f87a902ca147c39486bd126a2c0a0a6c323042904ee1d285b1002a04ec680814d0b262c2c548942b10c63fac7f385d7283e1ea40b287290d7a24d44368b02842b085400a943e842b085400a813b053700545328a5d04aa368a10ac0150536) (ReplayFast.packedGroup 6 0x25bc1e48b1f10c61e647f58c39105605263e782b88277023406880bb0b2a15841d285b103420e2c009823b027605249f98d8507920d34431886904e6365c95487e71596059416c8215081e32f414e897306d905263848012827716542d88709027502ee2d8838b02d208ec0a4822112b6131c05d4221955e2634552414982d20e942d8838b0026036411084cd07921c9c4318feb035e06c40b280e919f22bcc42d9371029108861c5948882d30e942d8838b00260b1c384816912b6131c6bd80f101822be416f8af682d308e4552413b954a25bc58040d181a204ec0de86868277034400981bd0e1204ea068c08d0476004c06881bd14a6299c1d18d81197e42bc52e868b0e1e1812068c08d04760e2c06884c7037a294c1d1802f01e221ac530889502d21752068c0130e1206f452e408d802603442d883a5011a2b041cb822116360e3c11d80eb12c233cc1158b070dfe3d2c56942219582004c3848afd0b2a08ec075854d06b208ac13d8b1d15a605941dc80fd84be2392046c0d1074a16c42e5823f011a16542638cd3117a22fc7f5884d1fe206bc3968165158608ec27c80c712b60994415835707724f6c3e792d503fa1af4110408d847e03441d285b1002602345618ab90b2e0e3c8f781af0362059407482c709f2256c65f8657099a1a2c55b906b26e21a82046c23f01a2004c2e5823b09f203ac063808d0f9e09d49e793d50b2e41ac07e86af057109d600980ad072e0e9413a82dd057207c498793530612078c37f808f030a42bc0f593db04222a0213ac0fd04ea13343394275874a09d48f78cbf0cae2f843458547159641ac566427595fe2bcc56a80d910b605bc0a4827a811b08ec0758013074a09d4046906b05961a2c65f8b1f15020d440dc4275a79e09d4499814908c909d658f84971615099641b8673163d08fe06885b1002608fc66988c90fd6099446a82cb14dd09ce1cd85a70d26385c1cd82c084cb03442d8823f19a623243f5823b09f21654263895b06ae34541d288bd1fd606bc0b2884d002609942e2827305ba097c71942738796235416581b484cb2354228423f80261c2455c823b09f203ac11f8b010a9a08ac56582dd01920ee49f988e102ca0cdc12fc5ff04c20bf211fc85f2606247c5658895019217bc57b40d1837a299452a823b01d6034406385ad074608fc3438a67071e25fc857895b210a297437f84cd16863f4452d423f847603ac2d680130e12297466988c90fd623541658a4e84770b1c00941d987361bb4899870b0d160b0456e41238ee60b7c091416982d250fa080c1d9020108861d182a6842f166c27f42038bea0d720e7c555039d05e62e3817881f3169407c4015874a0052063c519018d08060d2828a81d70bac06340d185d603aa056c0d1015907ce021845b2006140c03781cd0c52419c20341db875208020ebc1a3081100a60148896839f130c22b41b78b8a12d20cfc59b138105e60d18b9882b3057440241578fee236a0a6c34f272905265848547162104ce38584df02923462085c41b096d040e3858b9e81830e942d880c081f706dc9d340f18b5a03c2079c3a3165d035ea1580d710c503c62a68b6c81af0ecc20040d387d217ba00ac3b3075e2eda009c013002a410a02ec18902e5012e7da8f77091238aa009c04b00262b6c57184c7002a29642ca805d01d2040c6908aa0802700540258a590b622a2c02e80e915c6004c573877d02062a841d781b11fd622f46738add01f60f4c066860e802703a495a881f10a2040c0098aa0819b05ec0ab404b802a172c0e180cd002a012c02e8a6501e2040c0e7943e80970054821804b019b16c402e80e9074a06c47f588630006309c6ce404b802a000c52a8a5100ba012c2b4856b0b5e16b45348a610206294c0998a57031234f2025c01514a2000c52a805d009609540818a53280a21947f8823f0b52339c066404b94a2012c0818a52819b042c52f405d802a172c02e81c281830d3469b40bb99f22bfa046d3d515fe0f545804089864613e202ec05d15c6022402e80c1011a02ec06685b100062ad45458aa115b60e44129869b098e334c4c688bf11862b942e288450fce09d437386eb03ae1af432c8a73013e41cc56c8467265a474c25d841b0ae1033655087bd15cd02ee02e8ae300ba2a2c066808d018201740448003156a02ec2e28bcf0f321c8c24c8adf0da2152c0698ad881772a842d28ae70d8a1eac9708ac702ca055c10180ba819f474c69490b2819b0234060805d0112000c55a8a8b15c62a840668ae7179e171424c87230da2034c3cc80ce81a711c42d28344819f171424c86d10d7a1c8c2d88ad92866337426681590ef22b9434580cf0c06183c3d6873c819b217c3d5891f158e22542ea84cd15b202841f780cc811b0174044808d0ee6153416f8ade8177153456f408d80ba2b8c06085b1011a2b6c545859501e5023633e800300ba2ad4545839115c62b9c046819f15c9023605d80890b4a017457180d3099a2b6423880a107de216c82591e9011a118a069c05d00060b240bc40c180ba0302046c0d70d4a0ba44e7880480bb022402e814d01a602345568a97280a0e3443181db163a07cc57e8595047652220f9c79903e5076e7f585d71fce24b4a0f851f161d0236069814d00ba023404441d9834e09920bfc0390a2102362d88003011a)) (q (ReplayFast.packedGroup 6 0x2b042698029158a04cc00980f1000e07643658ab90b2a0f5c9dc88bd0e7202bc55983cd14a9034e01480d1158a2ad41d389e71582134c2ea80d3117a0e347f38a87283e1cc46cc413382d2034455d80d1005216bc2c989e71582134c2e988bd1fce03c4099835a82d303440148ac482470eb439c84d328e90346068854d01e1034604680d1026605a407885ad005206bc2cb81230ba106be572830315a905a607885ad00522b5c58f85970ba223243f58cab15cd047e1628a8081a7134c6bf40d181a2034c08f80f1002600a40ec83050baa048e45e88c91fce1fac5e38380823f03c42d789270ba222f47f3879c81a7004c0ec80d301e2034443680f1005e2b6c1eb88bd1fce4854a2b8a5881a703442d7892713d60e2c9fa40d181a600a44fd811f01e216b400980290ba231d40d986b101a1047e0c2801311921fac0b4802e82070b1454140d38206047c0148b0b163e034c0784103826603c4081830313d22b342c9812315a5040e2d78103117a00a47f38380823f047c0ec801281ff00a407f89fa823f4fcc08f85af0ba223243f58bc701e24fcc08f85af0ba222f47f38cc1158e04ce01785cb2541047e9f980f10b5a174446487eb030a32ac08f813282d323541628168826700a456b411f805203c408f93f30b5a06140998a69242a00ba0b4c029150504ce01483a505522c72063c47122bd02267f8872c805f03c40638519005e0222091c5af074e0aa2078c08d02d1031e014802f156101ce8e1904b07fa04ca017c12301e201cc08a80131b3230bc08a80f100e6074401788631fce06bc06341d183a2031c00981d91a6220fc60241d1822a004c6cc80c701e201cc43681150026366406383b115b605e62ca83588267011c0bc4123818e0ec4046801302463662063c08d002636642d680c701e201cc0f08597005206141d181d11a3e3174267868b01a202340098d9901a604ca0f0c0c70052004c58f81d98052172c4b340c781e201cc04681b3002636640c2838b018d0746046811e836700a42ca8b0081e30234078418580522b9a0a9c18524c903c60a980f114c9054e0b481b302a603c452984d31102217a0d9c02901e229a20a9c0f113bd048e493835881e3054c55681690246078407841238246054e0788c611042247c0a981af80264bfc6cc4157834e044a0a9c15300522c720a9c0f118c23fac45e84d31fbe05a2099c029161503c607889e4824700a4558411f805227ea078c927075e07644f9802906b227ea014c02901e2000c9218214820b0e5c08281d105ba476c9128e50805302340148ac1023e03c4014801303b2048414b89e709a6516c1a88da6823f00a408f8b3301e2490c009411f811a2512078c08d073a00a60468029042a06bc0918013023e03c418281d9282e0482078c1af00520764090811f0716085449380f104e6490c0d9411f805208540d7811f02471bd4009411f805208540d789eb15c6004c08f83430245047e0ec81211a16004c08f92431541047e009839b0b4e047c091c273158d047e7ef88c30fce196c46087e5100e22f442a854d0e6a0c1c091876d0dfe047c9c887a0823f0b641d486c1064a071c15185e71016055c08f4029811a05a42a685ad0052040e2f7815313e100a612a80291a7627aa014c169035e3f7c4f580131186201c10a8029202e16a428c85c903461df42388c43200a02f45f940298a9a3f7c45f89eb11821f944618807113e34bc56e8ae312922b6c385810302c204cc3768ac7206203a4615880b017e00a210ac08d20850766003801281e70e9407941af835e02340098007185e04820d7c013011a001c090854d15ca0d340d7892710f62c6a0d7c08d000e0484572834d25b64e620b4cd9900250536238878d0e5608ba09dc649067103ae075883082470d044d440fd86d6511a075c7310e6a2b5a068d04b15e902260448aa08183007c06040c7874603c2060c1e318d102ee274888c811b004c0468ae3037a29642d880bb018e03446988ae5076e263456d80c115be1e6436440c181b2034c0608add0ba2209c83540d1818e02ec04681bd14b216c4571801307360b1c55083af0e122b6c2ca84c719a61fb445e88c3118203a47f587e70fca06bc0b280eb15be048c9b88ad920e61a2c07e814d01a103f637f870b0f42169c56e40eb8b62004c3848adb19a623043f288c30fce131c28c854d0c1e0764068c2cb14e5031e05d808d037a29642d88ae300262b9c0638d3115ca263456d80d904762a8442f8465106e247c06084cd10421d7414140c795ce004c11d8aa11a2a1c2456d40bb811a06f452c85b115c6004c55a83970176034456d84c719a622f445f8feb1fe2031c572869721321bfc16380eb17c22b1c7a5847f15b9031e2d880d115b6334c45e8feb156a004c16384f9018e183c1d783b9035e059407e40d1956a004c06c82c709f203ac1d787091a621714060928104f603a40b2816f0e462b1c18d93da8183152c2a38ad910b62b7205dc013011a2ad40de8a5915ce0ecc05d8d31058e2b9c55a835901d502ee0468ae715c6004c2e583dd15b634541638aa0811b023405d81bd14ca030467c8b1a818302ec0de8a65011a004c06085950e122bf2060c3a50b620e2c1a680f10182189c2468b0e817702341c580130b9603442d883a5017616442cb813b279e4f5406c823b155e) (q (ReplayFast.packedGroup 6 0x4e8c22784391f2d0d6e1dc8e3e86b33c0c1148274868b168c71d43439e623d142428e1e8683144c8f4807f08d10b961cd86a716e500160e0800485b7483c20290030f750b2e0e089f6858f0e9c92e42ab8b4631120a7c36506aa053c15542b98092469a151c2db00f60b920fcc1f914a206fc15141f985460ae416589e303f22a6c3be87c3058e2a2c54b8a99074a24bc0cf83c9151e2a444318feb07a62a4c95e90ff131e2a120fcc1f9151500ae16e802b242507e62db83b303f22a24183c34705bf1ccc9c241f98596278c54b9301150a0ecc0fc893b079507e616589e3152e4c04542834d06a207e2163c2a30f86374c54541f983f22a1a15cc2a3152e2a2c1d282c7153224bc15c42cb83820a8a163cc4905450ae66448a8e855306246b8428988e216ec8308d29097509f62d0869d19f506462f4819082af068c0ab423589ba4d44819852283e316848e1417b941a2c020b4ca8f0d322bfa0a4ca97149a2bf209bc1a50b0616240d3802302fa01d429e40d9853a013c1a681dc815b0bfc151821b0d3e0a72027c08d0505001606c82c7006a06f4056807b053a000c17f8005032e078c0af828b268e0d1c1a882f904f608449ed4005853a01ec17f838f009e46a406c82c7037a0bac0018035026e0be4a43834710c600149a38feb0dfe0a2c5f092c1061a0d0417781f105be101a09bc39723b607c40a440d9837a013c03d829d06360bfc10a91a912fa09da04ac4e11a25023e8d48c5c810719bc84f932c809f013c09781370469013e06c804f01060a248b1812f22f1020e02782c705960364956807b025e04dc24c91790b8a41443e591570129013e16382cb255a00d406c80ad011e020c2509157009e05166dc827a809f06f416380ad006a023c06c8083053a000c8b185910af615e42ba84a120d60b2c956839700f626c4027827d08362df45bc81e3004605140bd830b07821bfc3d9830702d1020e256864d058e0b2c956868b0d5e0a2484f80831b720ae2041c1bd058e000c165807b010636e41544083859631742cd827b051602740414235858e0b2c06c807b0e46404c25c85c5242230e43e591290cfe0a245228095846a09ea047c0a1011e02548fd910086830e940af834105f20d1c00286ff0a250d061cb93ad1e950cf622f804321f50cde1388d568007000c3db407b800601ea194c00316bd0c9600184d48647000c279406180060182055c00301550c6e001884e861f000c3cf430780064a8a182c00316590c0e00184d685ff000c58b42fd8006156217cc00315a10bde0018bf085df000c58642ed80063092175c00314c50ba60018b3c85cb000c50542db80062e8216bc003164d0b060018b968573000c5b242a980062e02151c00315290a760018ae08537000c4b1428b80062c12141c00313e909ee0018a7c84ef000c58a423980062d2a0f3c0031805073e0018c28822f2b1c00184e115a216e419581bf0102295c56a83a5071e24bc1e48acb10c633540f38ad68103000c56887c315ae2b1c13d828304ee295c4f4800315a216dc1d385b9050a2b2456984d10cbe4c044778a9f0d7a02040748c6f1a1212ec8e9842308422b2c2c68cd50922222456681cf07c2155408b823881032b4c2688fef18c64aa41c68081036a0b1454442858b6e264a141c003037e2b4213dc00315a209ec0df8a5684f72b3c13b89e915ae0ecc563873128ae3f5c49080ef0fd607bc9ac88d515120b145384277800607045684233846608b476242759e423bbc1128f5a84cb33146b7851d1a91097e05881252735095600b847907cd08fe30d916c8477000c0e08c0084733dd48928e28845f1dfc3c080248457000c58c422180de109210dc0031555085e0018aee842b000c57d4035800600d20f0c61b22f907760018abe83b3000c0e0807a83a30fbc8a5878f0a1906ce3d682670ea106be0d78b350e0a2cda0d7c707168906160c28d6919ca3d6c3af8fd8830b1bfc4678ce51f961d947ae40518e4201440c2887308823e0a0c2c44d2825060600186bb0e2d05e639080511e9e111c796416980063c148578bc4805f000c511802f149103ee1c580fa82c3000c1e8408587420212099c161120232aa091c5bb0b1d040e1da820d24c20dd475f8ee7058502161c983c509e2158c04240ff874e462a078c5491142085a069c3470435023600181dc805f33dc52140298e620bda009c549042d001e2da8c76800703fc08182f901fe03c40038cc1123e22547ef81230026023400180290b960c141ee82fe800f03fc08183a70026000c017825d011a001c10a83bb01a603c401485cb15aa0f740bc8aca8247040c07f8013000600bc12e808d000e08541dd80d301e200a42e5892713f227dc4f483dd0e721dbc4f741038206165c07f8013000600bc12e808d000e08541dd80d301e22b1c571812313d5040e07f8013000600bc12e808d000e08541dd80d301e200a42e58ae5158e2b8c4f583dd075a1ce4269847b15b503fe07f8185071e165c0098003005e09740468007042a0eec06980f10b5a00a44fd8ad7061e2c7207fc013000600bc12e808d000e08541dd80d301e216b401485cb163e2b9c56b80ff07ba06cc2e988c90fd631ac08140d3872e42ac0c0853908764c82068c77b04020412009c08d02d2004c0688ac1129a2ad2009c0d11586034c0688ab513ce) (ReplayFast.packedGroup 6 0x3cc1d782e881e7023c01a859b000a11bc3c5890f108e257c0ea87e7120e21347f3806104a60a5c0de82cd05d2492c04f81e70b8a04bc24c86bd0dca4cf41534061811e00d42cd800507460182047c1bd006a166c002808f060a06f416b807b0d320ba462e8c9f0635023e00280350b360a741d28061a40e07e201ac28b011e018413b81bd059200d403d8005043604fc11d823901e6374c1e4824510c60bb47f58fe7202a2f8487f924b02ca0bdc07481cf02be0ac209fc29d00c209dc0de82c900060014047821b03f21a641ca85a500f60f2490389b910c6156c05e82eb1fd63f9c65090f922c6414411580e921aa4baa047c06104ee06f4164807b000a0454187813f05820a8c001808e827f01ec17f81bd23520a740019206826b1004375406180c20a2a050cbcf0bed0186002807b006a09ec3e7815f00c2028409a8341027e287c1fa830f0d7207ac708947080c301ec13d87cf0cea01847af8351053911be1ca81f8888b081c41c8885088911a61e6846588023ea222fc1a7034a024a22bc39b196e365222ac04306c111464978a8080f3010c202859f00f1113e7c583851f9111362238adc8897105c4cf4427884e199a181c42706050bf621382fc8827109c2094445884e42e20c9c4450325110e2218192889313140c944478aaa064a220c4d1032510fe2208192887b10fc0c943e387c6064a21dc44b032510e62a78192886f10e40c94435886e064a219c435032510c62198192885f10c40c9442d885e064a215c42d032510a62158192883f10a40c9441d889e064a208c44d032510262248192880719940c944018cbe064a039c5a500e505362e2814c87030d441c04231831208c205dc01f01750f462d383d0824b04942f140c1803203021ffc1451b0d0fa62998ce8867b187c19e42ab8556013a1f3c14528410f6e11783da842f39fc10b8e0e870b10f40c942d3870a0bfa166c2cd000a0b4a1f0c0ab05050f76275858085970b2c13b43d796564844251853f08e6329a1ddce43077636b470543d580ce4a2a0e5c1930a7640940e543d3883a49c21e8c711223d0dd61ba805180a211a40c943cf832619d402843cd8986064a1e2c0cf0b02474a1e1c48725910f068be89870cd9013e03d804e828b05142d1804e805300a44f943bb823604646d2418d88ce06340c943b7868638642418e1a8377068c2c780b903750e761f08192872314ac2b28528821f11c42dd86d71d1624a425d810f19590dee1d28cec86f311c43bd90170d620e6c8b191c301b641b416d436d9ff2108401942cf8b6e0ecc7f58fe727021e9ca2b81650e5227340904105a5860412163c57528f109a60438af6842f12242438e748327085c0c98af3058e085c0e089ed15b22bc413481bf14b64c0455182cf12421fac1e588d5068e29d44668ac8859f2bc410b81bf14b607044f69301154616dc56c826928ae488457687290e662cfc564426995e2085c56c8ab7037e296c0c98af304d22b2472382c7825a2bd2134c21715b206fc52d81c1156e346c43189ed03262bcc13482c715ea4c04491820d15450b1e5ba80cb05a109a610b81c103262bcc1348af516ea032c1674269842e2b640df8a5b156e346c4318feb1fce0d341c585b710da0b1c1349381248e35cc576419383262b621b2cd930a0d064e1b2836d15ea0de41d083a51592064c52d437986ca2bc4497819f15d218f4575436d842e0db41bc89ed133a253c10b94090c6e218c6088ae886cb2bb410b837915e20d941b643798382085a1b6c1bf14b50d962da83a5071e27b4003892f1fde0f245518ae901d2218c2dd8c1109321b5c57a4361880e28fc202435f877a48b202fd0030c52017c8368473080d0d7611e8be6869f169c1454111822240c20c0c181158107fe17c81ff04350ca60ee838b05390c264658cca83af00bc0e1418d86ba0d941af836d1bc9060e3858b0883031c1c3858c1e82f319841a7876a828b168c03d41238b4211c4091404d934227740268ff8818b100c8e08baa815b167c8fb4095a2d20cca043c0c503f100be0df81bd005e01f61918282805f06f4027808700fa06f406c802f012a085c126839c812b060c5eb807d037a0a7408380d9005e02540568179042d02b632c83cb10ce1f940ee828b0e5e085a043d2cb037a0b4a03ec18308a900be0c19485005e105c62d85410aea161c27381d723920d848118b6e805f06f40df80d9030652142e1802f23920d84843837306d20de403e911707a619dc203407da006364c16d830900f900be0de81bf01b2060ca4292cb020e089c8fd84e9031a50d4258802f012a0ea487d8d930c3e05143a2807d0ef60e4203ec7c9030100be0c19485044e13a4a1a8421031a47ec07481bd037e036496585c3034601f40cd919924a6021c1b5837b03e625943e9829d0c4a18b401787911a46432414a80ad042900be1e588651fe20b6c0178329042e1fa47a884491eb50ec6355897a875b02945a98423096d05160ce90a10f5e093c0a243a9a0de520c202439d873a3cac79684491e5d0e761ce8f41087e3d3a1cec443087a3d0a1c8c1a308e216a429a913a870b1cb410a43818cc2142c46a43758cde47a433a43719e8e0dc47b086e11eb10dc67a383710dbe3d5a1b8c6dd1e8d0db61b284331bf10d961ae835f089210c46f3435f889a112c3fc435d8e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x51408a816704d601647a08f751f5e0bcc01d84ef13ba144c0fd892b008a049c8ad801703d500ee7d78f411aaa00ec57e8181073a0e5c0788bfd068e2faa01dc21f044609ac4ed882d10f220a446f8f411f5e0bcc01d8fab1aaa05a41f687590e0a3ec435187ad0cf23eb20b4c697073a2ffc5ed8347072e03c45f6405982ce09ac0f88145044605a402c811503e210e4090802f02da060e2238af682db111c52f844d011732d45844059822a087c2e289dd0aee144c0cd814f0186052c0ef8cdd205625e4412805301be12ec7ff87ad00b2022c6884169822a05a44ee816b887204820b4c447160d059e0f88167022a087c07181f9049a053c0b581691c5105ae138947704d1059e08a85c513ba15dc289819b029625e425d86d705a105860b0813d0c3618747a28fbd0eca3eaa0b0c7c70c36187c3e681f10c4204f410f81670c3a0d140e080e302d60584714416b81c605840b4c7651c5d059e09e861f0cd609340a7416184e207e20a7cf2b1e82064c6e7414982923df202ccefb1e2a1d6478b402d805a4644150405780b2015c748414b82963dd46ed84371ed9052e0a58193085a3e520a5cde3085237b20a4cdf303263eba0a2c7c3237d04f609e866b028a2bf422482ca828b186c30f813d03e209da09ec0090cd60f3422081c113de187c30d81f0826735542088d6c822337ec2198f9e80070704001410788c632640c640fb83062b0a06cd2cd0d11030e10f94550076376a05fc5912082338c55c40ab86860f0c1db408d829207e434d8168810b0e340fc407d9c6a3f1c2438fa880f737b44ac8dfa80e73f342088fb280ab0154724804e80ab167c0eb404f809e3e247d9843f1bfd013e0278f8108763782027c385032637da019c2f7038215d40c4857305ee14fc2d0859f0752051416e803300a231b41e78cc71a1a0b42019c2f70bb605142cf81890aea15cc29f853d05ba066c905836925da45fc8c98c5e8013000c03e81c3009e07e40398009058a086a004c0d900aa0854141804f011a00cc17c903100e609dc265822301d20ca40ee829d05360e8c3e2886310ca21a44268853100e1f9c12c8c2b0fd2196c32e800900f6451435e825b029e039410482fb1076179a03dc283011a0ca414e87c510ce1f9402781f900660be403d81dd0e521d141778d2704e60a2a02ac03305f240c41dc8283011a077402781f9053a01ec1e588670fca00bc086810704e6310417780230516349c394805480f70584141407383460a0c04681dd009e07e414e827b069609dc042807300f6110435783f1248611c40a6821b27da0a2c1d184d905fd021613b829d050602340ee827b06960f2c43387e510d21f9c4328ff1009e07e410a82d309960e6c89982e90d161bfc385834f0f4101ee13b8283011a077414e827b069617240d1804f03f201cc220924308e2053410d828b0746136417f90170b523efa039c283015609dc14e808d03ba09ec1a583cb10ce1f9443487e7009e07e43e78be305d100ce141808d03ba0a7402781f90066086c03982ef0d1a490c17540738066086c14e8283011a077465588670fca218c42a804f03f22e5474587291172059413b8c9f058a01ec13d828b0e1605e2019c29d050602340ee8cab10c62134042803304f601cc0e14085853a0a0c04681dd1956218c42a80e901de0bac0178bd705de05949c9403384460a74141808d03ba32ac43487e710c63fac19f82d907420ca402781f9053600cc175868d12e206840d582ef0ab6095c0b2816d02ce145413b82ff015601ec145870b01f627140a587d1104a077c46386130dca0c04079407b8b8a127488b4033853a0a0c04681dd195600bc17788690fce201c432886310aa213419f82d907420c4c02781f904ee02ac97787cf0e6a4e4c099816502d60a2c37a82150066132c615865d0186136c05f81db0e0222d2039c29d05060a5c189808d0652203c0ff8d34809f0c0c13b80730506013c1914073853a01ec0de82ff183a0baa027c29d069a013c17c838d050605840e1903101d20f2c431886510ce213442287e5010a086c1d1825321d209e435e8215005e45141778729027a349c039828a810b013c17c81110385013e14e808505fe013c0ee8cab10c6215403d828306460bb4182907711710c1604282ff00f6070c0b28cb105db021417f807b04d60b420d0c1a118ee15a4207408585da0a7404681dd067e0a7438380848607077417bc08d05db000c14142e98cc232ca16bc7ad26510b3e42682c98fd65232160c6f10ddd0ac6074921c854711c49898d71136a3222122c6310c121b1c4718426847716e47f58d91256905de0bb85210a3e146c75340bb813602ec049420fa0ae083a11cc069031908ae11e812307ba24a20f5c5bb03ce44048cf41e78b761c8c8ce8a2483ab1be43a441cfa50e1fcc44d8302837719041ea413f858e0072019cbd70b920efc0d185a70ef6163c0dd84ab0f8217cc08680f70a2217241df878f00664c5c1b84135859e218a097d3d108b104169738bcc81e7110409a40f1a52636ea01ac69b006901861da8104806b0f3409a400380f60bfc030807b000a0c3c14e81bd00060a74030807b000a0b2418786b90f9e09ec1a88f668007000c5b0803480c301ec17f806104ed023e0788f9080c30014030808f0d320b02047c061000a0b04030808f037a) (ReplayFast.packedGroup 6 0xc8c1958257238205a40cc80510c3604ec21081ca82d347040df8a5f01e6000c0ce830302d20ce40968b4f16820cee223846886731ae40d792c107b20c32182c3230656066c0cb8c5b23820c12195c24709c209dc6bb8e388647095c31183230656091c27082991ab61e3c35c8dc50d663b041cb815f06ce0df4a22432b9952177c194c21904650c8e3118257042a09cc238878f0c7a4ebc81f871f09ce42348798b59027604ca079c25b074e1e8c345825701e61e0c3e382330b223172079c1bf0006277c1d381bf0d16095c533821904661e3c0798a650996434c37588f30fd62f1c46a93590796295452781f9068e343416e808081e706fc5328257043208cc3c783a7037e1a2c52e86b1010a488c43188691fce1f9c07993290d7a1e9467086e4823f047c6e9423b9fce491c35e823a86371384179416982d2113c204843d1f0d0c3e30d846c818b0864062830580a20c0e09d814519d50c0600182d485ff0bfc7ba8f6f08623e0a17fc2ff1f2a10ac7d442ff883e10f47ce40b996c62fec1a4803317c9002605c800880ef01dc004401d803a0022061c0c30011045608a8008805b00b400441f183e2002217dc34500110be622a800885ef51ec004413f827e002203cc07900110bce8db800883d707ac00441e783ce002211dc23b001104160828008845708ac00442a385460022087c10f00110bbe1b6800885db46bc00442eb9c9e0022174d1bd00110b1e163800885b70d84004404d809a002216cca25001102b605680088247048c004427d84fa0022144c2890011080e101800885a72dd400442cb9316002215dca3500110a864b68008853b24a4004429ba0c2002214cc32b00110a565b480088517303400442838daa002213dcc11001109e64ee8008825b04b400442779ff2002213acd09001109ce644800884d333ec00440cb8196002212dd05300110966820800884af16e400442538b760022123c59f0011090e2de800884731f0c00441bf837e0022119c5dd001108762ed80088437176400442198b46002210ac5a1001107fe2238bf683f7076447f41e986be00220efc73100a504c6098805083bb13ac3da414f9d623a040a78fc283b700242d086ab18cd075e00485bb0e460aec49441c383324dda0e0c41708c106f6002803f13dd0686474800882db417400441678f621eb414c413b8cea00043364135a05600348d3412f8332087417140fd8996182a05cc0b901624112073c6251acd02de846841b0c0101de67d84bd08e2417460c87ff132a043c86a812f13010076274801c808301043e38055889600ca020c00300660f840c482c718b500fe1e6800513ed00ce02a8189001207a401f8003016e02640218041007a417401980770f8e0b541cd8d9508ae32a437e407783121d146998e8b00ed00ce02a80b70086002401e905d007e000c2df81890bba168c019813b02d90116022823304e9033e6fe8e01081237ca05bc189027601540c4948500a101560c4805508460c7410c803b0471015602a80b713ae0024163818902761f1c0678399033604d2067c2dd007e06240c680510a5e03f41b240b7807e000c0b380b7014a0f3c16d839b05a902de0c4805502ce15d401f85870b0a16fc07384e90046139c001819d019e02c405b81a1073645dc1238339052a1d1c65b41a1847a0b42067c009058e1f0c2c2803f0b7e062410c84bb0a5e498419c80fd019e4ce4854896c82cf062409d816700a9064e297818482cf00fc35d81670e8a06120b3c0090f8e0b1a02ac189123601540b38181834e02fe0d2802280ab00242df803f000600bc2ee803300aa02fa0b4cfb71efa110c7d740bf991216fc2ee85a30d7605a40d78bd114420e9486c8449017d05b635d8169144200146a841699fb63f4c2048fc480ab00240018c890b7e177401f840500aa062448d824d0149015602a805082cf00242df81890a7e007448d803f0bb6011c0638535080a11e4011818f03360514028403f8012062406684e11236011c01f8023034e11e4056403f8012167c0c484e102ba00fc0ce413b8cea00040a2813b0cd9058621d842f070a37620a7c01b043d052679e833d1e51051633a80012049017e028805f026704cc0a28d59083a312a0a2c43b08123152099c13318a104f61d883e6826b0b7413685b903124a648ed93530382292c19c873f004a010423b82470759049e1d28480822b128c59584a124de11cc01c801c81e30e844ea40c3826a2f1a02cc8a7000219d202bc5812625014e2d983a7187501161ac8ed2807719d4000917c805b16848b240058882112457e4001849a187c000866b009d00060b080090c3a186c0a2813d0c42187c33586070446087c0f88045000a09340a780c302920a84416833b0002000c50440019ef23eac0008df0800b0934002866b0c3a187c09e81490c42087c3038223029e014c30d8161001201140f8814514420c34121803b1bb6065c02b802c80771d9401d405384d6181c335861d0c36187c310813d02c2002402281f1043e088c27789dd0b3e15dc289850d00a603c4859886f029e171425d87ad2166337443780591e0e3dfc6ed863f0632039202cc1930ebe0162078c13d0c3e19ac4bc824d029501662e290b3097621bc3d68df480a73d047ba8faf05e607ec4958127216621bc8158ded00a600b2022c1f1043e)) (q (ReplayFast.packedGroup 6 0x6640b680bb043e031c72c8e5f042e0c5c076c22516b5031e1c284f505e2031c70a83371e25031e1128a78813f02641c28003009601bc00280a5007a066c18d816d017602ac9448e688133105c0254091823227ba025c04b0382066400e804b286a15d42a080050006095c32280bb046611b430a8091133e1f1c15082fb094a04ba048c04b03321504a1a857504ae08cc2c284e7219a4c4a025c0050cea00be0178409031100be017842f070a3dc2017c1c31eed005e0078017014900160178091000a02640cc80bb009650d400e8b2b004602c414d404b8146001410a8257008e02440e68835013202fc0f98192805f02ec0f880058336028c04c82db063600cc04f802f000a031c0ae80ed03fe111c5f4834700963caa076cfa908022bf2063c0ed1e82031c56d40ed8636060a002c0a3000a027a063c34d0e85027e0cd80a301320b6c00189ef037a066c18d80a30066000c04f8f2b1eea111c5158347146102fe12b81e1017e031a04fc09f005e028c1ce89f080973d0c2218f40805f0934051847d0ce202ec0d9802f1256110c0e5402f814606c423e8671089206cc01780bb009603b40e5c2410146112411185191e0e18d4795819b033239d44008ea481db027c23e80e304d64e6c05392f10146112404c822307c60e742218a5f1c9603b407782411e1e071c31a8207106620bc3ea89db043e07940b18e7b02720bd20d9c0a308fa19c42248f77073a06cc1208f108367028c0198f4303323abc18b8acc809711f4258825f0312012a0d8c0a308fa19c401980bb04ae06cc0d841c388523e5a0d8c0a3089200cc04f847d01764e6c0d841b3889211f423c84bb04be06c6495804b08863dec7bc86db15c602ac1a38ad283130bfc21a84431ed900060f68001049d057602b81078c8e04ea02bc18926e606240ae91fb007202ec12b81b300ae19141c18e73028a4bf434783e70361015e0d981bf000600e405d82570a8214ec2828199058e139c3e383e7018a4c4c1f580570bca4f442538269020d015e02b80c48367062401c8257025a06cc2a0853b0332139c38f830d0386092433a41c384ae14ec2738505127d06ce096877d23f619140a2866f271a06c6051818708c6095c2998c6d061a44640f090688313057401c815b0176095c001819b032e50d409f85410aea16142c484e70c8a4334347830308c6187c0d983db0816078c84494311655057601c80bb04ae06fc0198189133e09b416e9435027e150426d85750b0a161c2c484e70e5205740cd815b08c60f7c30f83db08160f5c23687c7198e0f9c37f814704fe3ba442186bd073e320407481c313322c2c5588ae704a206c42ad8501113a0b3c45141c384b629a452987a5123a248442882c882bb09b40c49373271a19ba079c19b00a1017e13b827909c2095c6ad8c5b01ee011c12a804c8073138412b863d0072066c0cb815d222e0bdc32881c3008e03cc02f8051009a356c12a80f6838735dc01cc63d0532138405d827705e618a401c83f7038612bc14582f70c8a06240be81b31ce5070e2708039082e072a01cc4e105e609dc31e82990006091c01980f305f241940e581331abe0bbc01c87c71d16343a05dc25701760c8c08284e126ca51cc13b804701e6124c0cd813282d302149114105817608fc35586b1025a1dec10a81bf000611c40b4858909ce0ec41e28421053a00842c0867f0a82070c082423f84ae02ec10a823300061f1c11f861b0c4a05a461c81c1021e3ff211fc2570176085411987c7047e11c40b484e719de1084a33423f84ae02ec10a82330f8e1ad481480bb08e606fc0018169179e4c4c08781048477118c23080a32389078610a81a7203102ee001832301760314073c1bd21b100fe0018323007e27dc4f780bb079a4364062c0f3139604ea05dc1bf0006095c20b80e7047e45346ad853b0c36078435b86450432471405d8232807f06fc001825705460864119803f000a105c073823f229a356c29d861b0d6e178405dc2c5136a43aa01fc2a3025a0c8c05d83a50d160b8432c861b060a00fc0628b1d050a03cc09d917d0b0a372201fc68b01760a8c09682e10cb20c1447588f304761faca158d1b03f200fc562430595fa2c04375823b11d50b8619190d885470c8c0f0823f000a436211fc41701ce072a0f0c8ff0c3608fc09d86b30d024c4a062c4cb21a61baa01fc6ad0d4e095c10c82330f2a1e3c0018a3d2582102c062837503360664185846d05c2436401283d3007d03163568a3d04ae0864119878f2582102c35387951a1a0794170830d004a066c0cb8cd70189072ea1a8199031903ce12b813b028a35d205dc25701e605a427381e1082e4ca4640914d0396066405d810905450786079816909ce09cc191803303c20a7401d90cd264e06320f0c4210a5e04ec0c2416988e2085400182571ab605a4023858f1792069c44c8023084204ec09981cd007a05b20b4cd5b08e209cc10a800304ae105c99490f318b626ac8a688990c96062433b83da81e70c8c19580f30b0a039c8e08169033214c402881e1262105a6191832b01ce47042c2800304ae0c0c028819b02d2003404883ac81cf139c2c283230656095c20b9313229a072c0cc80e701460c3c0e041cb882e2ef43348d4c81e703cc0df82570396105c8798c5b229a066423186250ea229a20e5c3051ab6) (q (ReplayFast.packedGroup 6 0x3c4958063031a01f402184070c52436403284310095003e0078335013e003c0178043080e18a486c40659c4e10c471a400f8006009c0c69065234e003c00681bd13de38a410f8fab270609c40fc8675037e0b1408940638c3e337c832803b00f6018c7ca8e29043e3eb47d582710c2618e48a081451e1e3ec407283191e81018e0888433090e389a025c4871f3d00be01782fe808b011c01381bf007a085414d91c300d2434430d8509045500de28f8120804f052c0b0814b004e377420f8de48063190c0018031053a06f2018c6451f623e6421b83351be9009e0a58433087e3dba00ecbf52869002e12b817d0a66069c8bd400580060664002801700d60bdc2a09435003a161c2c484e7004e00c400580b9012600dc7858b7f10224bdc19782630ec60ab47d04037800a005c0cc800300d60bdc05c801d0126002c0188027286a139c2c48587067a150401b881125ee0cbc13182ad0ece1d947d240378ece3c32005c0170006001403580430336018c28c819b0332005c001800500d60bdc19e80270062002c0258045286a139c2a080bb027e01b478e8e931e363c3c30480650c661b8401b8413110a23641a4842680db1d9c74a806d0c72433478f406d806e0d240da404b9cc21d9c7314045801606640018005002e01aca1a84e70aea0bdc00e8541033600cc1718d330e8e024c05d813f008a476c37787a10f8d01163168a1f223203541eb400b806206640018005002e01aca1a84e70b12161c2a082f7067a0074021819b0a321f84036881125ee0cbc05280230626098c05382ad008a1d9c28c800b0eca3a1a005c00b0eca3bba005c00b0eca3aea022c0451d6a3a0c776800b80ca04e40054045808a1d8c74240458c6600dc3b18eb8806f019404c4031804e005c0cc8003000a01ac17b833d0336146401880371dfa39ac74e8f3b1e9e204409c80650c660c4c04840378332000c002801700d600740188093014e009ca1a858905ee0cf42a083df0336146402281491dfe39b474f87e1102204e40328ed10626002e15781c5006e002a022c1990006001400b806b003a00c40498027286a139c2c485870a820bdc0228ef910224bdc1978263055a1d8479f40458332000c002801700d600c405d801d0126009ca1a85890b0a15d42a082f703361464319804510220c4c02582370ec23d247508e6f10b201948d1404b8ca6095c1f883db2326099a022ce8d1df63c0403286e10ec23c0c11b847d064900c601380170332000c002806b05ee0cf401988111dfa3be421a8efe804f06640018005002e01ac17b833d004e00c40548045085e10d47a14045815200c43208067004e071c0cc8003000a005c03594350aea0bdc19e801d033614640498413017621fc44188b105fa01140558e9e808b146432080670826221446c81fd067a1d8404d82371ace44647b190d9008a181c025409b813600b2055c0a7067a39b409c84f70faa3d6c01b8237022a02ac76840a98062190403380270332000c002801700d650d42ba82f7067a00740cd85190172024c20980bb1106221c188883b0eca1d9c054831705660abc1128e871cba08dca408114815301aca1a857505ee0cf40548eba8173005c001800500d6010c0cd80628063005c001800500d6010c0cd803100c70be45a9829a806300c401380170332000c002806b05ee0cf400e819b012602ec03187671d55018e05381c7286a15d417b833d0a32018c18b87671cf204e415788130eca1f547d28037046e045476f80ab81aa287a018c0270332000c002801700d650d42ba801d05ee010c1ef819b1cce3a640a48031012602ec3b08f3f015308dc08a809b81aa0b52018cd9320063b2c79f82290035009e0018005002e01ac0cc819b004e00c479d406b808601bc22d80a48063010c12b851900620294035806f067a400c7ce87631f4100c622d8b7f1d5204a473b4027802e066428c840d00ce190417b833d004e3a7475a822d0062104c05d8ead110a3adc46c860900971b8421340319d6a10c47564027802e066420682f7067a1904033819b0a32009c20a831703fa220c4438311107605d410481391ac9009e00b8199081a0bdc00e864100ce071c002819b0a3239ac09c80270826024c44380a70fbe00c401b8e1d29023b3a013c33d1e9e10c47a04017813602ec0258027000a0664001817303e20c7401980171b7e4e6c49580a91e1e3d043cd80ed043d02a60cc80bb013605cc0f8809f800606f204dc0bb0096009c0028199000607c404d81c10066005c0de939b1e8224ac04f409b8c8600140cc80c508da026c22e8c5b1ae24dc42f5813f0aea161c3d68a370db1027e7878fa90f3608b45ad404b833200144088033082e066400288110336063c019809308be000c2a0943525ee0cbc19685850b0e0ad402540998272024688284128097255489682d4804f0014001804b00de0264052803d013e02e470c816d004e390405d80ab01223caa013c0030096001404c809f0172066474b80330a2e3bdc28c81bf0336399401383211e6a341c68293bf043a3cda013c0631b7e3b240e2813900de029401e8e19004e0abc40988170faa20e40548e41261212c414b8f330c76082a05cc19b000a0c6c04c80330a32111c05c8351068e2d7204fc09f01320e14001804b00de0014052803d0066145c6df819b0636) (ReplayFast.packedGroup 6 0x504090414b80060eac5718add08d630f43c28121120e3fac0a0412595c6132c34b8783226619844758ff31fd60492043c00315c6132c34b878308fa021a0a1c82304b6000c3be84cb0d2e1e0c23e8be1257a2b1c5508061010f038c35c80871c59049600184cb0d2e11f41a98393071e11bc55a812515ce1df40a0878917c24af45638061154105064eb814102ca061c0d580e901de2a8436b825d077a3a2c16182c5041d05060a08975082e001402b8a471a39050600b83030802012c7da412580060d4c3d1938102ca049409082850f8e005a092c38f0b6e1e8c26586971aba2a84092839308de2ad40a080610f8e35aa0a0d303158d049680389071fce515a07ecb1d01fa2ac208ec6b1229502fe07b817f05e5029e0fb819c813b100400181bd1f5210e401c81208137000c91440218a9208d200ec18d0006007401b829d08e2094c25b8273004e04841f98021034a026c11e91608043000c00e8037053a09cc3218027029e0fcc1f8812108e2094c25b8215024608ac01081bf0cf613b484686fb225204b43d9809d014e09a4896827c814f03a43ff8281070e0e241cb81af243a2f4204ecdfd1c12146c6f4409b840a311a01bc29d0076063200ec01d006e025404e8097188e1a2c21881f10136315204ec0a7012b11c412984b7042a2ef415e83f318b647ac3228071029e02fa01bc29d08e2094c25b803700e209cc2a0818d004e1eb43e38095202e015c160409580060afa01bc4e909ce0a742388253096e08540c680270c86187c0598094803b000c238821504a6312c6278123003a0fa40a08037096e0a7404e818d004e01c409086430c3e02cc2738095804a453425140379bda313c6258123003a0fa46fa8471042a094c29890050eae37ca00ecdb7003a02546fa8003006e37b204ac273189e312c091801d0042194491f81430dee1d3c3a491b904ea0ee409680951bda01446f793c50ec237ca010c29d237209ca00ecc4f1896048c2388043042a094c28c8bc9029614bc98884b71bc6063401382730c3e007408e8021062609a409280b30422371a0a5c4711b6e35c42a084211bda052c08282ec829737d40a5940f16a237bc3aa8df28297313c625847100860854129849f181e364c6d8821f003637cc1378def0ece373a09ac0031af227ea008c38f000d0036008800d07fa4f02098cfaf083a37ca059c0490e7501f61358b1d016601f418040b38006132c5808c81017609f203ec1bf163a2b9c534942b10d21f9c0518bbd0cb21bac374869b0d7a4ca4580407b8efe13ac0914079842a077425e407381660a4a033c64100ce111200bc00300e6013c03c801702d601ea03cc073009e01e400b886e80f3000c039804f002e04843fd81bd042a01142bf823280e7013c0cd82c704e601e2027c07d009e04c403981351f7610ec7014135883a10246fb407380fa013c09880731bfd04c60988257053208cc10a8e48826309cc09a400f8096003a092c1bb227902e61218840813b37d46f6851b1bc501d668880b91c1a046c6d4406b871e2b52021c2230086027403591570262003403a841b04ea057409286250f7d049604e80430446455c035814b042a04948b1415d84a617b487d81330f1904c61118253008602742388215026210641f883f300060b3416a815d0bf618041ed908d05ce0d720aec02519de1b3a098c0470446010c04e806b042a455c09981230262458c61c80bb084a44042fa827513020ff44028fdc82630274021822300d6455c0a58125a90236e204ec215044607c4828809d0262444a04ec22303e2010c32391c480870a7410a8223024a458c02191c70319010e0018215044602740929163017604840b68c390536052c03491e70332010c0ae822b059905761bf8264824b0a6c0ae81f1004e0a3c092415d837e000c14d815d031a01a40eb90d082bb351c14e409d8536085411181a5013a1a2c8b181f1009208f4166414f845e0fc4023414b8446052a035c00300d5052e0a592ad04a626ba0a5c29b092a0a72013c463004d05269e88d1c825f08e4097413f86d60dcc1414019995a006491f413b95b629745808d89269e372c1e4413989da0782097c1450076459a095c1e3115d03ee07d8707031504a60b28390823b190c09d909f0c3e0af2054c219047202a481e405b842a11c402d829c8233000c0904115837e277a089d0c903cd044601382b9031903b600180df084a40ac2f4942900a2097c01e81ea81cf4fec5e4818d0846008a063c00500a102e66888119023a36ba055c74d0c961d2437c833281530da494d40a7808e048a048c091111d026e2c6857b27f6501c724409985ba33749269320812309a4091804921f617b42f48c7b09d901f603e80911bd610bc6fb4091887610dc7cd407d9f6637fc2198fa280f73f347c4843d1f6501b610c903c809b284c8488a1a809702ec026821b009600ec03680271c0a470409d88ff0f1e508a036c04d0096186c812821b229a1acc0ec81bd024206640bb404d817601b4026878f020e086c10e813300a247042818ec080db01343c7806f11fe1092026c107009a17a4312805100de005c2124063837e044a026c10700c601448e090cb009a003421281fb01cd01960a78fb080c701940de806280cb01bc09581fb084a0764359916d11cd018e08390d8809700bc5d6818c801f)))) (q (q (ReplayFast.packedGroup 6 0x452011c00313ee00244f78023196a27e44f389f10736030c4fd82bb0599008e00183a50052242401189f88053000c4f04023800606a44fb89e7006e2784385834d10ce19841c087e5088e15243b581210e52008c05489b313f5005e001839b0ef627dc004801702d60a3c143806d054208e437f871913f616dc01482cd13c201841a886611a9627a2014c00313f61bfc00480df074a06a44f78599058a4cec01582dd039204ac0a3819b00a202d448a83c105b2105c090401780520794172802d027e08e415588af02960ffc10181970e26066c1278669002d00b6162802d0e5200ac018c1e505ca0b740e48d0d01c2084ca21402d83ca0b94162802b05ba0724686819b0e260384109824f0cd200c2015c00313ee27ec4f489e5068e06e2014c00307361dec16682bb00c2278446a88631fce27ec09a8cca8047002401f401f800627e200ec0a3060100660118be7016200b2004c003005211f40218273015a003400481f104d20fc41f9801904c2035400f80250046024c20d829b053a007411e80710f5a073c253817713e5009603d8079004a106414e401f84a6068c00f807900b6451200fc25308e21bcc113810a8033000c1298029001203d410a80ad001a07c41f8827308e209f424c84b70f5a1ed4306908d030900260018029015a0034096827308e2010c23e868b003200243ff8191224224fc00f84ed02ba0dbc04b82d1039e3a2c6b1874f0056288200fc029003206948b8815c801306fc00f818f005202b4006841919de1abc35480190d1604b4004800313f2000c510809b0f0e244c3f580378006277c68d89e68013094c01480ad001a105c20d807b04e61df4004819500c20d6c0e481668013094c2388029015a003410a807b0832106c0ad81e30c022f9c00483db211a428c0c2401f80061abc014829d00f20a6c0c780ad001a006401383f3044e119c32c8d4d0dae09cc3d686bd01d20074345812d008611f44fb8105039e27cc0bb86e30bfa065c47588ed11e607244268ff10fd62884a46804c8033000c01480ad001a04b413984710efa006414d829d28ce01a436b87b31132057400f86af19de01e437d807302da0fcc4e9828d070d007e5ef90d502c100660018253005202b4006812d0efa105c20d841908b605b401e80190ffe037400f813880330354677807b004500360018063001a2dec0b6803d003201bc0df810503d602942c590d08033000c0228160801b00dc001812d042a041c028813310fa483c0ae800d0a620064273842106c633bc03b406380061df40f88269281e012487d85e900c604cc0c6815d0122043c274842301662f9c168406380c600141104063800609a414d829d016201a436b8062815b094c014847101f202b482581f104d2193c22983fd0306069c1bb802300b20a7c09940ad84a600a423880e7021a02b40748499096e0f0436887b50f1a04cc31e8220821b17a40a783fb0c361384028822102c102b612980e7005202b424c83c10f6a1e346498c9508123242056c00304a6039c01480f9021a05b41fe823d015a0ddc0ab805900d204ca056c003005205b4229812d08e21df40c780ad13e6026c90e89de821b094c345849b030e05743c681830f6a45140868cad0539061e001858905220bca0c1c253000611c40ae878d021e123a073c003005204b40c7946113e6039c0df809b03120ac4129885b08e2126425b8bcf0f6a106c4de86010f19039e1f78186805300a40c180e707f6061e311861b01e6144a0c1c00304e600a43e3937f0c7a0f944f940e78052063c13987c701b61dec358878f03f20e34073812305d6066c0c381d7020e04ca073c18f04e61f1c35881f9071a1e3c01484e309ca0f1407383fd047a061a073c16d062a144a06dc27308e2216c0ed904b07de04740c1878f07a2144c18a83c48137000c0e94029832606fc0c580290136094c2388215000a04140f8826901b603540c489b3008e039a04dc253000611c410a8005020a03d40f8826904fa026c02484b71902007c51c81630a6206720c9c0030052064c139810503e209a413e8c8116a20f9c3e34193800a47ec082826901b60354011842300ae06320c5c00313f500a600189fb037e00a40c4c00313bd00a60c783a704f6218c9ac81f90316063c13d88630312000c80b86b103e209a4314804916a202dc074823d1fae080401440b784a611c410a8499096e02dc2c0418b84a6000c0c783a704f6218c9ac89f308e2062c0fc90170d6207c4134862901aa302c5a886bd22523f3c970872501d2059425b841b0a86078c0ce402f842a0a6c0c681b7005e01a4059418f800627aa0c5c00313ee062c36289e48317000c50e85b30f5224843f5818980061a0a0c3c003037e02ec090828901d248740ef89fe81b306a406c40bf848e02fa0c1c24703a105fe64182e882fb08644a9405f8c7a017a0bac6db048900361f9800c80f3069403c40318c8e00c20b5c21917850066297801882c31184017415d842a12f20a7c24724f901ee0d2807a829708643084143848e1432081c23102050506001814107660e945194141800627f41d389fe824b096c0a0812514e505060018ae3010e1a5c2ce878302822b1c4eb82dd0f1234340a186ff12261e120a0c00304b6021c0f28ae309961a5c2ce847d0756052c93186ff0f0a241c4898feb0286) (q (ReplayFast.packedGroup 6 0x1af4a158073188607e2003c1a900020054558806d15ce2c040348017004604642da800700ee02d406e8357010a0e2c1c6881f04a20d441a38a83158a21443f386c303ca0a9432e80e5043d005e0008015156206a4009802900da1004025801700ee06ac08c8165060603cc0778093026e271a00bc40116022b9c40f881d1fd6201c3f387e510c602cc01a83cb11aa346c05e80031506011c1a38ac503ea0a8456b8b0b0dfe00c4223876880272b9c3e3802d04e62c02000c1a900022a8400b811900ee207c3f380130802032c21c8fa90dd6041c01d812f053a2b9434b8ada8027000455081a9002e046403b881b1fe204b4572801315b600249cf8ab4802704b45728aa100ee206c7f8889f008629cc0098add016e0112009cc3d00264d4467b8ac7028e07e40e48ab4802f005c20b803902fe00140498d1d08e20254273893e802f04b45728401001a2b6c0048d2d00e100061d28001002e0d1c1e588631fd62f8408c8045005e032c200804c80ab2c244978af6809b03147a1400d8c7a0032017c1a9082e00e40bf800501d2024c5de82bd0356347430f816504e626246b84001825a015408c85b5074a00bc1ab808507160e3c5618aaf05ba01b403b80b5103e09441a888510d7a2a041529159039234340fe815f0336000481f402f80aa04642da83b9074a001c7f793d7155e03a4431819f125e3fac5538aa5202a0334021827304ea059453687ad02a6239418f8a9d17ce48dc0fc4017953e005c00387c50232219409681171fe22b547c88acc802f04b4035401195c6005c08c85b5005e2ab4008806d000e02d49978389068e2c741658ad2805f005c08c8ae3005e2c74a2b930310da24845698ac10fd6233446a8a7e805f005c08c85b515c60b4c58d838f005e034c569402f95c60b4c58d838f1d161ca45ca8017023216d41d2804d087200bc4d68d971972218c0b284031fd629fc87f80e9020500be1de80590dae02e41698b1b15c60d441a68a7f15820b140b8809903f200bc03c8afc809b1b5c05c8ae305a62c6c1c78e8b002e04640268351069a29fc56080a3041a000415880a0809b1ca400b811915c60e9447e89ad160e218c7f590ff01d2010603191d309722f3c23c841b017d005e00b804115a600cc643804c8083005c57183a5068e010458e85b705bd010657183a505a62c6c9a38039160d005e57183a5155a01b400b8ad3068e4c5495483cb163a156c4318865025a3fac7f88b1b035630b48578165160e1bfc02f40178066010400b804d93662c72024c3ef26da144c31786ff0d16426a023c39b03f1006e139804708e2010c10a8039014a003406287c7000a04cc01980bb018e063409182690186364c21085310a6a139c5a88049027a058c00d80cb009a2b04067870b15ba2fac7238c208037087c032801b0eaa04c200dce7d1d5e3edc00d8fa8809b10ec02684111ca501d608c8731265e03a403a8301008a1d3451381d512d101ee0ae84db0176025c2da90db032208ec2068471042a06a4051805117be09d403980e901620c54745807b014e1ca40b2852d20ea06b2015c09f023210e471480ed00560442079c09f1c9903be04984050606031a02bc005082e015c5de40e78196119205bc14d10b6412c1f7868b030d01be10a86b122c607c41f98471023a076c80b839b053609d464080b708362ddc894818117ce05f403781550339038e083803b053903864e880f281230e3c04840df82ee150408c4009824a0022043c0870011037607e800881af094c4a0407d80fa002202cc25300b1035612983788007000c0bd40cb88820022061c00304f9001e0038008816b25c400440b396e20022056c253020101d603a800881530eec00440a584a62f2204dd3830011025e00187888127000c9e84091922e0022044d301001101ee12991e480f3240c0044077a57a0022039c00304a6302a038cff3001101be129900480db03bc004406989960022031c2530975018600180e280b7094c7f0404d82360022022c00305a100460048b1b00222ab201fc2c503f100de3d18219007e00f401b403f8012085412c8a5d133a2a9201ec009007a2abc9808b1a807b00241d3892f133a2ab201bca6514ce330c534402d963a24bc58f402b800600f40894009800600244f5402984a60ca200fc68b003d005e11c9080801306fc0018017005200240fc808513be16dc38680d713d1007e37f82a08013000c01489df0b6e007c0a089f7001227bc49789f90ef600ac4f383e507160d34723812126d227a435e805d006500ae00189df002e007c03080368053000c00f89fa8047000c3428417007200140a440178006007c4ef800313ee00244f789fb13ca492c48c8ff10e5a27e449087eb1afa279c00b88d502d200b44f0401f800627dc00489ef13be0e94497812d13f1005e01480030012038c01183a5007e00ac1a889e10392057c4f8819f002e007a015c0030012038c16e83972712431c97880df13a633644fd83a513ee00ac0dc80d113c900fe00183a50012038c4f48347005600dc11c828f029500de00189e9068e27ec09a83088047000c01483a50046002407189f713ce0d34015803713d2032c4fd8d7d058a279201bc00300520e944f3834d0056391c09689fa8057000c04d800913de27dc1e38865011227e2011c0030012038c01180298006) (ReplayFast.packedGroup 5 0x2416986d704ea03a400a8a7315ca0a742068e8b0e52001c162817103f2030c11e869900420fcc56e816d030e01ea00acfef17b2047a004c2730086000400381190b6a006c3e380db001200a400a8165024e00fa00ac20d014649848708a2703a9002608c8ae715ba0ecc3989303265e152499f8ac701d205941da820d04ea02ac9304003802200040038119002a01a400185490012005c10c81a100322b9c56e8731260602bc56388eb11f6032455a801d07360b1400f8a72803b018400e8074803304642a48069003200a4064802300c200740428075243a2b14074834d015100a61d285b501d602041a3816f064e0d5406c40238736152400c85b50192008c562834d1a360e2c6cb886910ce147c3f387e5058a2a0c00fc179003e44ca011c0af058a218c46a801a80332c2c398930310da014c04080191575005e3e3829501162b72004c01500020b4c7458729002e2b942ce8009010e2ad438388b7121a0b143f2817914e5005e0008e8b0dae0b4c00a8007023216d41d28055008203a49548fef06a202141628450802b0004003811915b60e9400a82d30dae3a2c6c48aff243a067c074804115ed005656d81a916021cc4981886d00a604ec56580191571000e0088001000e04647d980151f52198400b801b01460b14001401b8f8e2a0c539930310da077c0408a6f0033034404240178cc2355414b87a305a61b5c745801b1f5a435c12e81751b6a23fc3a782c519b229cc540837b1b4d00560088001000e3ecc6aa8015083221bc851801700320b4c745801b04ba0b1403f866f1f5e45d466c80fb028605641a0401b811a1ae47d540198f8e000c17d82c50cdd000e0308075000638a200bc6d709621f1c04d806105f60b1404140158cb200440008007052e3e5400a86bd0dae005c37482b711e63c3c3f588d500cd005e4778ae6802b004400080071f2a04642da84b900b603a4997801515b62b9c1698ae50d2e3eac30d86b2802b03a414b92a906a20ad40338f0e800f046420080cb08723ea4083803b053a046421c802b1f6602f40074001800202240038aa5002a26cc01c80c506762a9a00ac08915422a9401e80690f460464a2b873110da07bc0ef8921153a02143f582dd019223545538a6d0a9207246868fb1102a0382003c1a901122a8401b87a3008611c413d827314da218c3e3940307962f1c0b48047068e2a743589017153e0b7406480c122c607c49748b5100e600644d9890b02a500060008ae7002a2ac40098219000e005c03b81190046031420080cb0036356406a40238176036c0ed807d2652015c02382a122521c9200bc47100da06a47f5825110c6))) (q (ReplayFast.packedGroup 4 0x2c3628a52801f001c000800f11aa05a41628a4e801f002435e88631fce215407f81190002000c0b9805d00ae059452b88b914a9002e0008a6480130004004800b000e1e9448e88510fce2994000800b07920d5c1e58347000e2f1c46a81691b3e293c52a8a570ef603440f281c914a6066c153948d03fa03a412786590dd2032c034806f14b9002e1d380068013000400483a714d1002600088631fce1e945344007800229a2002c4170a0a43cc2738d71033224fa001c00301c6000c0a28107013e037c0028e490332009a002c003020e051404f80df048e00e40d081990232044421c800e800700040df800300720012001c001037e297c2238002800b046421c800381ce2992000c0110002000c00382d3172a1b5c1de8e8b0efa002420b8173000a087402d800b004e0fe43a840098802032c0068059013a3ea42238b0915ba32d457b4007800a00e405d80071366105c02b8bbd057a2b9c5858ac50cb20e941a68d1b0e16004c43382190fca1dac03e8729008e141412580d70541001e01c80050802032c019804f018a1f1c7d48081088e0eac56e8b0b0b6e0c1a001c0110002001c08c85b50006010c139833100120b4c36b8e8b053a09d420c841b01d2005400b85f322ea1d3c56380250dee30f40568adc802f010c00081190b6a) (q (ReplayFast.packedGroup 3 0x1440c6811907be103424585670ada002c2914005800229940048a671b3e000c6679006800700040048a67000e297402184710006293c051800514a60e8c0cf8a5f016e216c825815117be01ca002c00114ba001408c8043149e00246cf8a6714ca001c36b8e8b053a09d4394840d0212003452f8c2d01e21524047890714ae051c4528129014d003636b82750212000c14e841b016e216c1f780f703f202f428980490dfe244c85d88f480171b6c3b3876127661e1a004c12d000d0016003800d04e60b5c00240078002002400581190006001c39987290552295a005c0090e62001a004c00114b20004004800f000e) (ReplayFast.packedGroup 1 0xdf800114b200040038a650012299c00180910d7a001452981e90e52367c03884010cc2293c0519007121e224c48388a50cb216740348697177a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36075 : (runProg 6 (evenMask 217) (s36075,get4 s36075 0) p36075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h96 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s36075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z953,Z4789,Z953,Z953⟩,⟨Z1758,(R Z5745 u96 96),Z1758,Z1758⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z160,Z3645,Z160,Z160⟩,⟨(R u88 Z1125 88),(R (R Z5086 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1931,Z6084,Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R Z7270 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3864,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1343,(R (R Z5164 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2161,Z6444,Z2161,Z2161⟩,⟨(R u60 Z2950 60),(R Z7583 u92 92),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4230,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z5410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7747 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨(R u103 Z1808 103),(R Z5849 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3710,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1166,(R (R (R Z5104 u14 14) u78 78) u96 96),Z1166,Z1166⟩,⟨(R Z1973 u104 104),Z6182,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,(R Z7350 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3886,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z5210,Z1380,Z1380⟩,⟨Z2209,(R Z6524 u92 92),Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z7620,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4330,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6708 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R Z7779 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1021 88),Z4875,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1831,(R Z5988 u92 92),Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z7118 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z257,Z3760,Z257,Z257⟩,⟨Z1193,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1193,Z1193⟩,⟨Z2041,(R Z6250 u92 92),Z2041,Z2041⟩,⟨Z2791,(R Z7493 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4138 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,Z5284,Z1415,Z1415⟩,⟨(R Z2239 u108 108),(R Z6568 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4514 u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1604 u96 96),Z5566,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2420 109),(R Z6805 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R (R Z7811 u64 64) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6020,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u60 Z2646 60),(R Z7220 u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z296,Z3816,Z296,Z296⟩,⟨(R u93 Z1287 93),(R (R (R Z5143 u14 14) u78 78) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6382,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R (R Z7539 u104 104) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z505,(R (R Z4167 u14 14) u78 78),Z505,Z505⟩,⟨(R u29 Z1475 29),(R Z5359 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),(R Z6616 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3066 60),(R Z7723 u92 92),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z907,(R (R Z4752 u14 14) u78 78),Z907,Z907⟩,⟨Z1723,Z5646,Z1723,Z1723⟩,⟨(R u49 Z2494 49),(R Z6847 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3397,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z960,Z4804,Z960,Z960⟩,⟨Z1762,(R Z5752 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z6881,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3652,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1134 88),(R (R Z5090 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R Z6126 u92 92),Z1943,Z1943⟩,⟨Z2731,Z7285,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),Z3874,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1355 u92 92),(R (R Z5176 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2180,(R Z6498 u92 92),Z2180,Z2180⟩,⟨(R u60 Z2961 60),(R Z7597 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z548 76),Z4266,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z6672 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z7753 u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z4840,Z993,Z993⟩,⟨Z1819,Z5868,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7009 u104 104) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R (R Z5109 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2016 103),(R Z6204 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2770,(R Z7363 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u88 Z382 88),(R Z4006 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1384,Z5221,Z1384,Z1384⟩,⟨Z2213,(R (R Z6532 u64 64) u92 92),Z2213,Z2213⟩,⟨Z2999,(R Z7688 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4382,Z724,Z724⟩,⟨(R u29 Z1564 29),Z5525,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6729,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3235 u64 64),(R (R Z7797 u104 104) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),Z4896,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1835,Z5996,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z7137 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3764,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 Z1233 88),(R (R Z5128 u14 14) u78 78),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2045,Z6288,Z2045,Z2045⟩,⟨(R Z2810 u39 39),(R Z7512 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z469,(R (R (R Z4145 u14 14) u78 78) u96 96),Z469,Z469⟩,⟨(R u60 Z1422 60),(R Z5303 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2245 60),Z6580,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3046 u124 124),(R (R Z7709 u92 92) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4534 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z6812,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7820 u108 108),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z5072 u14 14) u78 78),Z1091,Z1091⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6028 u64 64),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2664,(R (R Z7240 u92 92) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1304,(R (R Z5148 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6410,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7544 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4172 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1484 93),Z5375,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7730 u92 92),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z922,(R (R Z4756 u14 14) u78 78),Z922,Z922⟩,⟨Z1735,Z5673,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4812,Z970,Z970⟩,⟨(R Z1788 u39 39),(R Z5779 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6951 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3672,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1140,(R (R Z5095 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1950,(R Z6138 u104 104),Z1950,Z1950⟩,⟨Z2742,(R Z7324 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z346 103),Z3878,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1359 u92 92),(R (R Z5181 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2185 u108 108),(R (R Z6506 u92 92) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2978,(R Z7606 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z555,Z4280,Z555,Z555⟩,⟨(R u29 Z1505 29),(R Z5432 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3196,Z7761,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z4852 u96 96),Z1003,Z1003⟩,⟨Z1823,Z5958,Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R Z7014 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1177 88),(R (R Z5114 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2022 103),Z6214,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,(R Z7375 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4123 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1406,Z5234,Z1406,Z1406⟩,⟨Z2230,(R Z6544 u108 108),Z2230,Z2230⟩,⟨(R u60 Z3005 60),(R Z7692 u92 92),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4418,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5535 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),(R Z6756 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3245,(R (R Z7801 u104 104) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z87,Z87⟩,⟨Z1042,(R (R Z5058 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1839,(R Z6002 u108 108),Z1839,Z1839⟩,⟨(R u113 Z2615 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R Z5133 u14 14) u78 78),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z2049,(R Z6360 u92 92),Z2049,Z2049⟩,⟨(R u103 Z2830 103),(R Z7516 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4151 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1431 60),Z5317,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2253,Z6596,Z2253,Z2253⟩,⟨(R Z3050 u124 124),(R (R Z7715 u92 92) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4554,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5601 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6832 u92 92) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3317,(R Z7830 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z5076 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6058 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2677 u120 120),(R Z7246 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨Z1321,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1321,Z1321⟩,⟨Z2140,(R Z6420 u104 104),Z2140,Z2140⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4182 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1488 93),Z5383,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z6634 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7735,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z927,(R (R Z4761 u14 14) u78 78),Z927,Z927⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R Z6858 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z4819,Z983,Z983⟩,⟨(R u103 Z1797 103),Z5809,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R Z6982 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3689,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1160,(R (R Z5100 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1968,Z6150,Z1968,Z1968⟩,⟨Z2749,(R Z7344 u92 92),Z2749,Z2749⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨Z1369,(R (R Z5186 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2189,(R Z6514 u92 92),Z2189,Z2189⟩,⟨Z2990,(R (R Z7611 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4298 u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6684,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R Z7774 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),(R Z4864 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1827,Z5974,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z7029,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1183 88),(R (R Z5118 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6228,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2784 u120 120),(R Z7380 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4130 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z5253,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨Z3018,(R (R Z7697 u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z760 80),(R Z4470 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1592 93),Z5542,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6793,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3255,(R Z7806 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z5062 u14 14) u78 78) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z6010,Z1847,Z1847⟩,⟨Z2628,(R Z7180 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z289,Z3799,Z289,Z289⟩,⟨(R u29 Z1255 29),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R Z6370 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2835 u120 120),(R Z7530 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z495,(R (R Z4162 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1471 29),Z5353,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2264 u12 12),(R Z6606 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3056 60),(R Z7719 u92 92),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z900,Z4650,Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2471 80),Z6839,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3321,Z7840,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z5081 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6070 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z7259,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1328,(R (R Z5159 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z7579 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4190,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5389,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6648 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7743 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z933,(R (R Z4766 u14 14) u78 78),Z933,Z933⟩,⟨Z1754,(R (R Z5721 u96 96) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6863 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z4790,Z954,Z954⟩,⟨Z1759,(R Z5746 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2519 113),(R Z6873 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3647,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1131,(R (R Z5087 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1936,Z6092,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z7272 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3866,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1351,(R (R Z5172 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2170,(R Z6448 u64 64),Z2170,Z2170⟩,⟨Z2953,(R Z7585 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z545 76),Z4234,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),Z5419,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7748 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4833,Z989,Z989⟩,⟨(R u103 Z1809 103),(R Z5853 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6994 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3715,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1167,(R (R Z5105 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6184,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2759,(R (R Z7352 u64 64) u92 92),Z2759,Z2759⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z3978 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨Z2210,(R Z6526 u92 92),Z2210,Z2210⟩,⟨(R Z2995 u124 124),(R Z7622 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6712 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R (R Z7781 u64 64) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1022 88),Z4884,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1832,Z5990,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R (R Z7120 u92 92) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z260,Z3761,Z260,Z260⟩,⟨Z1200,(R (R Z5125 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2042,(R Z6252 u92 92),Z2042,Z2042⟩,⟨Z2794,Z7495,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4139 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),Z5292,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2240 u108 108),(R Z6572 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3043,(R (R Z7706 u92 92) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4518 u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5577 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z6807 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3293,(R Z7815 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6022,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2647,Z7221,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u78 78),Z3818,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5144 u14 14) u78 78) u96 96) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z6400 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2861 u64 64),(R Z7540 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4169 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),(R Z5366 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2301 45),(R Z6618 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3067 60),(R Z7724 u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z908,(R (R Z4753 u14 14) u78 78),Z908,Z908⟩,⟨Z1725,(R Z5653 u96 96),Z1725,Z1725⟩,⟨(R u49 Z2497 49),(R Z6848 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z4808,Z962,Z962⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z6890 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3656,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1135 88),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1945,(R Z6128 u92 92),Z1945,Z1945⟩,⟨Z2734,(R Z7312 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨(R Z1356 u92 92),(R (R Z5177 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2182,(R Z6500 u92 92),Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R Z7598 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z550,(R Z4270 u96 96),Z550,Z550⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7756,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z4842,Z997,Z997⟩,⟨Z1820,Z5935,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z7010 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1172 u24 24),(R (R Z5110 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),(R Z6208 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2777,Z7364,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z384 80),Z4010,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1385,Z5229,Z1385,Z1385⟩,⟨Z2214,Z6536,Z2214,Z2214⟩,⟨(R u60 Z3000 60),(R (R Z7689 u92 92) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4386,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R Z6730 u64 64),Z2382,Z2382⟩,⟨Z3237,(R (R Z7798 u104 104) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R Z4899 u120 120),Z1031,Z1031⟩,⟨Z1836,(R Z5998 u104 104),Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z7145 u104 104) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3765,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u88 Z1239 88),(R (R Z5129 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨(R u103 Z2827 103),(R Z7513 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z479,(R (R (R Z4146 u14 14) u78 78) u96 96),Z479,Z479⟩,⟨Z1424,Z5305,Z1424,Z1424⟩,⟨Z2247,Z6582,Z2247,Z2247⟩,⟨(R Z3047 u124 124),(R (R Z7710 u92 92) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4538 u96 96) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5589,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7821 u108 108),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z5073 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2670,(R (R Z7241 u92 92) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z302,Z3826,Z302,Z302⟩,⟨Z1307,(R (R Z5150 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6412,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7545 u64 64) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z528,(R (R (R Z4173 u14 14) u78 78) u120 120),Z528,Z528⟩,⟨(R u93 Z1485 93),Z5376,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7731 u64 64) u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z923,(R (R (R Z4757 u14 14) u78 78) u96 96),Z923,Z923⟩,⟨Z1736,(R Z5689 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6855 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z4813,Z971,Z971⟩,⟨Z1789,Z5797,Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R Z6958 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3675,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1141,(R (R Z5096 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1956,(R Z6142 u108 108),Z1956,Z1956⟩,⟨Z2746,(R Z7325 u108 108),Z2746,Z2746⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨Z1360,(R (R Z5182 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2186 u108 108),(R (R Z6508 u92 92) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2979,(R Z7607 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4290,Z557,Z557⟩,⟨(R u29 Z1507 29),(R Z5439 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z6681,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3197,(R Z7762 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z4858 u96 96),Z1004,Z1004⟩,⟨Z1824,Z5960,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),(R (R Z5115 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2023 103),Z6216,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2781 u120 120),(R (R Z7376 u64 64) u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4126 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1407 u92 92),(R Z5236 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2231,Z6546,Z2231,Z2231⟩,⟨(R u60 Z3006 60),(R Z7693 u92 92),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4427 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),(R (R Z5538 u96 96) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6766,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3246,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z5059 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1841,(R Z6004 u108 108),Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R Z7152 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,Z3774,Z277,Z277⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R Z5134 u14 14) u78 78) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z2050,Z6362,Z2050,Z2050⟩,⟨Z2831,(R Z7519 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4152 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1468 29),Z5335,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2254 60),(R Z6600 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3051,(R (R Z7716 u92 92) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6833 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R (R Z7831 u64 64) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5077 u14 14) u78 78) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),(R Z6060 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),(R (R Z7247 u64 64) u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z317,Z3832,Z317,Z317⟩,⟨Z1322,(R (R Z5155 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2150,(R Z6422 u108 108),Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7559,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4183 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),Z5384,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6636 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7740 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z930,(R (R Z4762 u14 14) u78 78),Z930,Z930⟩,⟨Z1751,Z5701,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z6860 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z4824,Z984,Z984⟩,⟨(R u103 Z1798 103),(R Z5843 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),(R (R Z6984 u92 92) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3691,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1161,(R (R Z5101 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1969,Z6152,Z1969,Z1969⟩,⟨Z2750,(R (R Z7345 u92 92) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨Z1370,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1370,Z1370⟩,⟨Z2197,(R Z6516 u92 92),Z2197,Z2197⟩,⟨Z2991,(R Z7612 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4300 u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),Z5472,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R Z6688 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,(R (R Z7775 u64 64) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u24 24),Z4866,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z7030 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u88 Z1184 88),(R (R Z5120 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6238,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2786 u120 120),Z7385,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4131 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z5257,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2236 u108 108),Z6556,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,(R (R Z7698 u92 92) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z776,Z4490,Z776,Z776⟩,⟨(R u93 Z1593 93),Z5544,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6795 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3258,(R (R Z7807 u64 64) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R (R Z5063 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨(R u60 Z2633 60),(R Z7207 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z292,Z3800,Z292,Z292⟩,⟨(R u29 Z1260 29),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,(R Z6372 u104 104),Z2083,Z2083⟩,⟨Z2841,(R Z7531 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4163 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),Z5354,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R Z6608 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),(R Z7720 u92 92),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z901,Z4652,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2477 80),(R Z6840 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3323,(R Z7841 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),(R (R Z5082 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1917 109),(R Z6072 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),(R (R Z7265 u104 104) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3858,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1329,(R (R Z5160 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2157,Z6430,Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R (R Z7580 u92 92) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4206,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),(R Z5399 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7744 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z934,(R (R Z4767 u14 14) u78 78),Z934,Z934⟩,⟨Z1755,(R Z5732 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6864 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z957,Z4792,Z957,Z957⟩,⟨Z1760,(R (R Z5748 u96 96) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6876,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3649,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1132 88),(R (R Z5088 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z7275 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨Z1353,(R (R Z5173 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2171,(R Z6494 u92 92),Z2171,Z2171⟩,⟨(R u60 Z2958 60),(R (R Z7587 u64 64) u92 92),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4250,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),(R Z5420 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6668,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z7749 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z4836,Z991,Z991⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R Z7000 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3716,Z190,Z190⟩,⟨(R Z1169 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R Z6190 u92 92),Z1975,Z1975⟩,⟨Z2768,(R Z7354 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z380,(R (R Z3979 u14 14) u78 78),Z380,Z380⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨Z2211,(R Z6528 u92 92),Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z7625,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4377 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5521 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R Z6720 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3233 u64 64),Z7784,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z4887,Z1025,Z1025⟩,⟨Z1833,Z5992,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨(R u88 Z1228 88),(R (R Z5126 u14 14) u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2043,Z6272,Z2043,Z2043⟩,⟨Z2796,Z7498,Z2796,Z2796⟩⟩,⟨⟨Z455,(R (R Z4142 u14 14) u78 78),Z455,Z455⟩,⟨Z1418,Z5296,Z1418,Z1418⟩,⟨Z2241,(R Z6574 u108 108),Z2241,Z2241⟩,⟨Z3044,(R (R Z7707 u92 92) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4526 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5579,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6809,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7816 u64 64) u104 104),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z6024,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z2648 60),(R Z7238 u92 92),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3820,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z6406 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7542 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4170 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5368 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z6620 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3068 60),(R Z7725 u92 92),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z920,(R (R Z4754 u14 14) u78 78),Z920,Z920⟩,⟨Z1733,(R Z5656 u96 96),Z1733,Z1733⟩,⟨(R u49 Z2498 49),(R Z6849 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R Z4809 u120 120),Z967,Z967⟩,⟨Z1765,(R Z5757 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6899,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3665,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1136 88),(R (R Z5092 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1947,Z6132,Z1947,Z1947⟩,⟨Z2736,(R Z7321 u92 92),Z2736,Z2736⟩⟩,⟨⟨(R u103 Z344 103),Z3876,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1357 u92 92),(R (R Z5178 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2183 u108 108),(R (R Z6502 u92 92) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2964,Z7599,Z2964,Z2964⟩⟩,⟨⟨Z551,Z4274,Z551,Z551⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R Z7758 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z4848,Z998,Z998⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7011 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3724,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z5111 u14 14) u78 78) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2020 103),Z6210,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2778,(R (R Z7370 u104 104) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u88 Z385 88),Z4012,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨Z2215,(R Z6540 u104 104),Z2215,Z2215⟩,⟨(R u60 Z3003 60),(R (R Z7690 u92 92) u108 108),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5532 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),(R Z6737 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,(R (R Z7799 u104 104) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),Z4903,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1837,(R Z5999 u104 104),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7146 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3767,Z270,Z270⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R Z5131 u14 14) u78 78),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z2047,Z6352,Z2047,Z2047⟩,⟨Z2828,(R (R Z7514 u92 92) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z4147 u14 14) u78 78) u96 96),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u60 Z1426 60),Z5306,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6584,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3048 u124 124),(R (R (R Z7711 u64 64) u92 92) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5593,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6829 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7822 u64 64) u108 108),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R (R Z5074 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u45 Z1879 45),Z6036,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7242 u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z305,Z3827,Z305,Z305⟩,⟨Z1309,(R (R Z5151 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2133,Z6414,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z7546 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z529,(R (R (R Z4174 u14 14) u78 78) u120 120),Z529,Z529⟩,⟨(R u93 Z1486 93),Z5377,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z6630 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7733 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z924,(R (R Z4758 u14 14) u78 78),Z924,Z924⟩,⟨Z1737,Z5691,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z6856 u104 104) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4814,Z979,Z979⟩,⟨(R Z1791 u39 39),(R Z5798 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6963 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3677,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1146,(R (R Z5097 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨Z2747,Z7326,Z2747,Z2747⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1362,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1362,Z1362⟩,⟨Z2187,(R Z6510 u92 92),Z2187,Z2187⟩,⟨Z2982,(R Z7609 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z564,Z4292,Z564,Z564⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,(R (R Z7769 u104 104) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z4859,Z1005,Z1005⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z7016 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1180 88),(R (R (R Z5116 u14 14) u78 78) u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6220,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2782 u120 120),(R Z7377 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z4127 u14 14) u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R Z1408 u92 92),Z5240,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2232,Z6548,Z2232,Z2232⟩,⟨(R u60 Z3009 60),(R Z7695 u92 92),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4444,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),(R Z5540 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6770,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3247,(R Z7803 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1050 29),(R (R Z5060 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1843,Z6006,Z1843,Z1843⟩,⟨(R u113 Z2617 113),Z7165,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z5136 u14 14) u78 78),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R Z2051 u39 39),Z6366,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7521 u64 64) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4154 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),Z5342,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2256 60),(R (R Z6602 u104 104) u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3054 60),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z883,(R Z4606 u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6834 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3319,(R (R Z7832 u64 64) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R (R Z5078 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7249 u104 104),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3833,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1323,(R (R Z5156 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2151,(R Z6424 u108 108),Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z7560 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4186 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5386 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z6640 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7741 u104 104) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z931,(R (R Z4763 u14 14) u78 78),Z931,Z931⟩,⟨Z1752,(R Z5710 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z6861 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4825,Z985,Z985⟩,⟨Z1799,Z5845,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R (R Z6985 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,Z3707,Z183,Z183⟩,⟨Z1164,(R (R Z5102 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1971 u104 104),Z6172,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2751,(R (R Z7346 u92 92) u108 108),Z2751,Z2751⟩⟩,⟨⟨Z366,Z3884,Z366,Z366⟩,⟨Z1374,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1374,Z1374⟩,⟨Z2198,(R Z6518 u92 92),Z2198,Z2198⟩,⟨Z2992,(R Z7613 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4308,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5476,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),Z6696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,(R Z7776 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R Z4872 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1829,Z5980,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z7060 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1186,(R (R Z5121 u14 14) u78 78),Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),Z6242,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2787,Z7390,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4134 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R Z5263 u96 96),Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z6560,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,(R Z7699 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4492,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1594 93),Z5546,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R Z6798 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,(R Z7809 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6016,Z1854,Z1854⟩,⟨(R u60 Z2639 60),Z7209,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3801,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),(R (R (R Z5141 u14 14) u78 78) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6374 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z7532 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4165 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),Z5356,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z6610 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R Z7721 u92 92),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z904,Z4706,Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5638,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6841 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3325,Z7844,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R u88 Z1122 88),(R (R Z5083 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2705,(R Z7266 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1330,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1330,Z1330⟩,⟨Z2158,Z6432,Z2158,Z2158⟩,⟨Z2942,(R (R Z7581 u92 92) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z542 76),(R Z4210 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),Z5401,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6654,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7745 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R Z4773 u96 96),Z936,Z936⟩,⟨Z1756,(R (R Z5734 u96 96) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6866 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z959,Z4799,Z959,Z959⟩,⟨Z1761,(R (R Z5749 u96 96) u120 120),Z1761,Z1761⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z164,Z3651,Z164,Z164⟩,⟨(R u88 Z1133 88),(R (R Z5089 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,(R Z6100 u64 64),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z7280,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3873,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1354 u92 92),(R (R (R Z5174 u14 14) u78 78) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2179,(R Z6496 u92 92),Z2179,Z2179⟩,⟨(R u60 Z2959 60),(R Z7589 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4254,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),Z5421,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z6670 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z7751 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z992,Z4839,Z992,Z992⟩,⟨Z1818,(R Z5864 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z7002 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3718,Z194,Z194⟩,⟨(R Z1170 u24 24),(R (R Z5108 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1976 u104 104),(R Z6192 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2769,(R Z7362 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3980 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1383,Z5217,Z1383,Z1383⟩,⟨Z2212,(R (R Z6529 u64 64) u92 92),Z2212,Z2212⟩,⟨(R Z2998 u124 124),(R Z7626 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4378 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5522,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),(R Z6724 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),Z7789,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),Z4888,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z7136 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z3763,Z266,Z266⟩,⟨(R u88 Z1230 88),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2044,Z6274,Z2044,Z2044⟩,⟨Z2809,(R Z7500 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z459,(R (R Z4143 u14 14) u78 78),Z459,Z459⟩,⟨(R u60 Z1420 60),Z5302,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2243,(R Z6576 u108 108),Z2243,Z2243⟩,⟨Z3045,(R (R Z7708 u92 92) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4530 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5580,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6810 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7818 u108 108),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6026 u64 64),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2651,(R Z7239 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R Z299 u78 78),Z3821,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z6408 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7543 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4171 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1483 29),Z5373,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R Z6624 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3072 60),(R (R Z7726 u64 64) u92 92),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z921,(R (R Z4755 u14 14) u78 78),Z921,Z921⟩,⟨Z1734,(R Z5658 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z4811,Z969,Z969⟩,⟨(R Z1787 u39 39),Z5768,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6909 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3671,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1137 88),(R (R Z5093 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1948,Z6136,Z1948,Z1948⟩,⟨Z2737,Z7323,Z2737,Z2737⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1358,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1358,Z1358⟩,⟨(R Z2184 u108 108),(R (R Z6504 u92 92) u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,(R (R Z7605 u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z554,Z4277,Z554,Z554⟩,⟨(R u29 Z1504 29),(R Z5427 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,Z7760,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z4849 u96 96),Z999,Z999⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨Z2575,(R Z7013 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z207 1),Z3726,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1175 88),(R (R Z5113 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2021 103),Z6212,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2779,(R Z7371 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z4122 u14 14) u78 78),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1404,Z5233,Z1404,Z1404⟩,⟨Z2229,(R Z6542 u108 108),Z2229,Z2229⟩,⟨(R u60 Z3004 60),(R Z7691 u92 92),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4404,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5533 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z6746,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3244,(R (R Z7800 u104 104) u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u92 92),(R (R Z5057 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1838,(R Z6000 u104 104),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z7150 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3769,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5132 u14 14) u78 78),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2048,(R Z6358 u92 92),Z2048,Z2048⟩,⟨(R u103 Z2829 103),(R (R Z7515 u92 92) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4149 u14 14) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u60 Z1428 60),(R Z5309 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),Z6588,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3049 u124 124),(R (R Z7712 u92 92) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z6831 u92 92) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7825 u108 108),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,(R (R Z5075 u14 14) u78 78),Z1112,Z1112⟩,⟨(R Z1894 u39 39),Z6052,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7245 u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,⟨Z1316,(R (R Z5152 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z2916,Z7554,Z2916,Z2916⟩⟩,⟨⟨Z531,(R (R (R Z4175 u14 14) u78 78) u120 120),Z531,Z531⟩,⟨(R u93 Z1487 93),Z5380,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2309 45),(R Z6632 u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7734 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z926,(R (R Z4759 u14 14) u78 78),Z926,Z926⟩,⟨Z1749,(R Z5698 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6857 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z4815 u96 96),Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5807 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),(R Z6970 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3679,Z179,Z179⟩,⟨Z1148,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1148,Z1148⟩,⟨Z1967,Z6148,Z1967,Z1967⟩,⟨Z2748,(R Z7343 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1368,(R (R Z5185 u14 14) u78 78),Z1368,Z1368⟩,⟨(R Z2188 u108 108),(R Z6512 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R Z7610 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4294,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5459 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6683,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,(R Z7770 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z4861,Z1009,Z1009⟩,⟨Z1826,Z5966,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R Z7017 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),(R (R Z5117 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6224,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2783 u120 120),(R Z7378 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z4129 u14 14) u78 78),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R Z1409 u92 92),Z5245,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2233,Z6550,Z2233,Z2233⟩,⟨Z3012,(R (R Z7696 u64 64) u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z758 80),Z4450,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),(R Z5541 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),(R Z6771 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3254,(R Z7805 u104 104),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),(R (R Z5061 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1844,Z6008,Z1844,Z1844⟩,⟨Z2626,(R Z7166 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z286,Z3794,Z286,Z286⟩,⟨Z1254,(R (R Z5137 u14 14) u78 78),Z1254,Z1254⟩,⟨(R Z2052 u39 39),Z6368,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2833 103),(R Z7523 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4155 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),Z5347,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),(R (R Z6604 u104 104) u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3055 60),(R Z7718 u92 92),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z894,(R Z4608 u120 120),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6838 u64 64) u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3320,Z7835,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),(R (R Z5079 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6068,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7258 u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3835,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,(R (R Z5158 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2152,Z6426,Z2152,Z2152⟩,⟨(R u113 Z2933 113),(R Z7578 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4187 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),Z5388,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R Z6644 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7742 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z932,(R (R (R Z4764 u14 14) u78 78) u120 120),Z932,Z932⟩,⟨Z1753,(R Z5718 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z4827 u96 96),Z986,Z986⟩,⟨Z1800,(R Z5848 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6987 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3708,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1165,(R (R Z5103 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z1972 u104 104),Z6178,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2754,(R Z7347 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3885,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1375,(R (R Z5192 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2199,(R Z6520 u92 92),Z2199,Z2199⟩,⟨(R Z2993 u124 124),Z7619,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨Z1553,(R Z5499 u120 120),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R Z7777 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z4874,Z1018,Z1018⟩,⟨Z1830,(R Z5986 u92 92),Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R Z7087 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z251,Z3759,Z251,Z251⟩,⟨Z1190,(R (R Z5122 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z6244,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2789,(R Z7490 u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4135 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5278,Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z6564,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z7702 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4494,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1595 93),Z5552,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6800,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3261,(R Z7810 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨(R u60 Z2645 60),(R Z7219 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3813,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z5142 u14 14) u78 78) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),Z6378,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4166 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z6612 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),(R (R Z7722 u64 64) u92 92),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z906,(R (R Z4751 u14 14) u78 78),Z906,Z906⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7846,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z148,Z3644,Z148,Z148⟩,⟨(R u88 Z1124 88),(R (R (R Z5084 u14 14) u78 78) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1930,Z6082,Z1930,Z1930⟩,⟨(R u113 Z2708 113),(R Z7267 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3861,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,(R (R Z5163 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2159,Z6440,Z2159,Z2159⟩,⟨Z2946,(R Z7582 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z543 76),Z4214,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),(R Z5408 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7746 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,Z4783,Z941,Z941⟩,⟨Z1757,(R Z5736 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2517 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36075 ok36075)
