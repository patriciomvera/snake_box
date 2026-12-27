import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 135255768875116) (lf 57349)) (node (lf 15637733541) (lf 117657408552976) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 13422411848) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 9664225296) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678096) (lf 1008922871206674460) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 85222083428360) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1153055653616320520) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 1144021519413788718) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 8855301941074556616748) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 891797948303196180) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 8707836061681529323540) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946329101) (lf 15033983072) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 7527136372163099492404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1269808) (lf 7315726437) (lf 7315726437)) (node (lf 3391755) (lf 972878680487821360) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1134993975837704220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 116561923440716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 747680004065902600) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 783713201815928862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 127553751547912) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 90169483231246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116560313360516) (lf 12886237248) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564843) (lf 8265105209906579554348) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471756) (lf 891797948437413910) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445881521099733975230) (lf 101165136543766) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 794655) (lf 864770297587531792) (lf 794655) (lf 794655)) (node (lf 97926681115943859833552900) (lf 9298113875234985246772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 1153055653616320560) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 819754091852234780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 1144037459110920270) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 101158828245000) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387271) (lf 86866653634590) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 109961766567966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 891797947766325260) (lf 5973385289) (lf 5973385289)) (node (lf 65428660084791) (lf 82473304375316) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963857191810515078) (lf 954875276826345539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 864786791201767470) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 11006861348) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002353) (lf 8781623039076013375510) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1008906378532208694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1153059506470518852) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 8560181070686570725444) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 963875879145439260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 131956428636256) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 1062957271447273480) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3288473615) (lf 918828892922937388) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 6641611587432091074604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 882790748645785614) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1153002877057630228) (lf 1040507) (lf 1040507))) (node (node (lf 466965) (lf 963886874261880899) (lf 466965) (lf 466965)) (node (lf 12953575583) (lf 1144009971320078382) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 140748495257636) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 100065222246416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1144019866924728384) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 16846274670) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 135253218738246) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3408215) (lf 140753863966836) (lf 90119)) (node (lf 127555698213028) (lf 131951059927056) (lf 127555698213028) (lf 127555698213028)) (node (lf 59928551661581) (lf 117661166649416) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 738671705165299720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 107212987154460) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 15033171996) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 10402267144) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 9002686724887965515788) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1946329107) (lf 13087703092) (lf 1946329107) (lf 1946329107)) (node (lf 12953526453) (lf 109962706092076) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 9003074038853966594068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 1135039060579942512) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 105565196386356) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 130849266073627) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 972885277557686320) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 918828887084204060) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9371954907919625748556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 10066509832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 123158389325852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 9371729702649489375262) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 138005219033096) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 101164599672846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5838725143) (lf 918844288233209928) (lf 5838725143) (lf 5838725143)) (node (lf 1466523) (lf 9371954890327439704108) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1044920335768289302) (lf 8523620447) (lf 8523620447)) (node (lf 70927023841393) (lf 107762206408726) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 532509) (lf 1080943082922541072) (lf 532509) (lf 532509)) (node (lf 125908377215173) (lf 9298167918430513791028) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 108863999754296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1008905279020367900) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 118753161773064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6420178585566483398790) (lf 1008913529518686238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 10603839518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1044920335097200652) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 9002686729286012026900) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 13690830915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 1062939682415673380) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 9445840933719586553878) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10773348927599370608674) (lf 94567664025616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575462789314) (lf 9371909859828724056118) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 1130531063107223622) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 130855037943876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 1135012667535654940) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 139653010145376) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 14496235528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473609) (lf 1008913530458210348) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 16845488142) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9002839851673342902292) (lf 2089211) (lf 2089211))) (node (node (lf 5973155861) (lf 14227767363) (lf 5973155861) (lf 5973155861)) (node (lf 17114325175) (lf 9371900848231422787630) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935))) (node (node (lf 10847144907794593103878) (lf 105562780467216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 8855446067257749012544) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145189) (lf 16846340214) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 9445840960107865620550) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 9445831973799331790956) (lf 1138821)) (node (lf 1400875) (lf 810734797835190300) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 9371954905720602493000) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 891794094777597960) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42334217805837) (lf 107214463729692) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 16912449564) (lf 16308953267) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 138001863180296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1990771) (lf 9445615748240659480588) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 13087719478) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 112161729380396) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 9445831925420820168724) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581552459918) (lf 17046986878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 138005219033136) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 15570108464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 819750793317302300) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339946054) (lf 14227767374) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167116) (lf 1098960780235292680) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43432789811215) (lf 1597468) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 7527091324072197799966) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 738675560435449868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 129751902421006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 963880284506996808) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 810743595673223214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 70927023743041) (lf 9076689879462610255894) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6510092317) (lf 6420178585559972954128) (lf 6510092317) (lf 6510092317)) (node (lf 117111747289221) (lf 138550545711156) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 972885282054144068) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 130854232637496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 954863182198259740) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 140746078683144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206245908614) (lf 13087522846) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508503) (lf 8265105202209998159902) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687688) (lf 1130534357749841932) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 91269397528596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972877333) (lf 1144026463994478659) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 8265060175009817395246) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 1130537657895387172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 107763145932836) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12148121765) (lf 8855220860888101011472) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 131953610063926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1153059506604736582) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 8560262135479863541828) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899086345) (lf 107212047613968) (lf 4899086345) (lf 4899086345)) (node (lf 62126769446959) (lf 1008916274136809500) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 9372081028500401651824) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084202545) (lf 16375513096) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1187982) (lf 13087637548) (lf 1187982) (lf 1187982)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 698140415546802196) (lf 1826971) (lf 1826971)) (node (lf 70926889558125) (lf 108861583835156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5973155849) (lf 1144030862041055299) (lf 5973155849) (lf 5973155849)) (node (lf 9371810785588483047582) (lf 9371909855430677545006) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 9298059812248247402512) (lf 15503581351) (lf 15503581351)) (node (lf 1044953874296258756) (lf 131954281152576) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925227) (lf 1130538760896692312) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 134154915053656) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 86866653331484) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 139651399532616) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1062930883167813640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 112155286855708) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 6641602572536254922782) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1269768) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 105558351306816) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 1135001672419491884) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 137998776008726) (lf 16980386013) (lf 16980386013)) (node (lf 141304358887647) (lf 91269531746326) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362330141) (lf 1144052852273938499) (lf 4362330141) (lf 4362330141)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 16509747248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1080959575597105180) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 14362001486) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1153011673150554120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723237347941498886) (lf 139651063988252) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 864777995108745246) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 137998104920076) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 9445831922122285285390) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532423) (lf 1135017070347386952) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431)) (node (lf 70926889394241) (lf 130851950936086) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 303139) (lf 9297870661063897497616) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 109963377180726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130534361507938372) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 9076870042139403075640) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 900825483422728220) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 131955757547606) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 891820483057057800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 131951999451166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007711) (lf 698140415144149006) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 9932505108) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825393673) (lf 639043) (lf 3825393673) (lf 3825393673)) (node (lf 8523341871) (lf 963865983540903982) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130504672680280102) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 129753378816036) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15369412773) (lf 7379508356586416799760) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 16846225512) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 878307490117713936) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 13690830876) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406036) (lf 1269883) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084153393) (lf 1062968266563715080) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10134659219) (lf 107214061289518) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 85222083657748) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 130851816718356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221195) (lf 1135024762163740739) (lf 221195) (lf 221195)) (node (lf 8657575993) (lf 138550143057966) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 1153059504457252902) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 140748629475366) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 9298077826646756917264) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845983428) (lf 139650862661696) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 130857453863016) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 140753327095916) (lf 90117)) (node (lf 15637880999) (lf 8855446040869469945872) (lf 15637880999) (lf 15637880999)) (node (lf 13758980235) (lf 1144024264971239496) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9395339272) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333661712) (lf 1080980466318344220) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 65426915254343) (lf 85222217662472) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 78074720927756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 10403086356) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 9002983966861419020308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 1135030264486920288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151800) (lf 864790089736650804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 2056240) (lf 7852597349) (lf 7852597349)) (node (lf 3522827) (lf 1062950674377408560) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1144001175226662940) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 117661435084876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 82466593488904) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918813498284261508) (lf 116561319460892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 8855220868584682405918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 138004279394312) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 9529851918) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 7969822184643240591382) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4362330129) (lf 900799095143366672) (lf 4362330129) (lf 4362330129)) (node (lf 117111747322053) (lf 8265105214304626065460) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130534360702631992) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1153056753127964720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 864790088797028380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 16107044942) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 107756703318024) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938927759) (lf 107212987547678) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 10403020812) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 7969669061156398088212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 954875284275494988) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 8855301942174068244526) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 16845668388) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002337) (lf 8781713111068560949270) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 13288824902) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 118760409858116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1008911876090232860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319253) (lf 9298240000213807661152) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788341934) (lf 1153029265336860680) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1140957193) (lf 918841537910636588) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 7084333445201925619756) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 1130511268139532302) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 101165002326036) (lf 1007731) (lf 1007731))) (node (node (lf 729109) (lf 1008922877850550356) (lf 729109) (lf 729109)) (node (lf 17114341567) (lf 7896161322331974303790) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 11141341222) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9445705833427346587684) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 116561118134336) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 16375832692) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 140750776959046) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 140753998184566) (lf 548871)) (node (lf 15570616484) (lf 9298239956233342550032) (lf 15570616484) (lf 15570616484)) (node (lf 12249124504285601153092) (lf 8855446071655795523656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930605) (lf 747678904554258440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 94568939094044) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 1144037459110920220) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 16844718088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541484) (lf 90169349013516) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946329093) (lf 1135006073083625524) (lf 1946329093) (lf 1946329093)) (node (lf 105565532897460) (lf 9371846803936382615596) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9445795896623801139220) (lf 2089087) (lf 2089087))) (node (node (lf 855771350710796430) (lf 16912769148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 130850138996784) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 13288128560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1080958476085461020) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 131955086458956) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 972859988789870600) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401540) (lf 131954482479132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 7822230222052832739358) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 140754333728776) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 9002839848374808018958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 109962102161480) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 131952938975276) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1071941933532561430) (lf 6510338079) (lf 6510338079)) (node (lf 70927023841377) (lf 8707745990788493377558) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 794653) (lf 9663905808) (lf 794653) (lf 794653)) (node (lf 117111478853765) (lf 9371954894725486215220) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 118759604551736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 12080021532) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610181) (lf 123159530176596) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438094895) (lf 129749620228104) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 711647915559436422) (lf 1080971123556745246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 1134993975838097438) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1062934733606715404) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805995245751) (lf 90169885884436) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 188437) (lf 13691805772) (lf 188437) (lf 188437)) (node (lf 16980091061) (lf 8855337970971087274030) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 1130533259848810532) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 91270471270436) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10773348923200854310916) (lf 9297933711458680799248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963880284776317062) (lf 123157516910646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 134153572876356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 891803995751956615) (lf 3539327) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941189365777) (lf 1144019866924613660) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307415701) (lf 9372081019704308629600) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 15570108424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731948684) (lf 1080958479508570156) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669479) (lf 8855220876281263800364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 972862741193359374) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9076626827968315326484) (lf 2056435) (lf 2056435))) (node (node (lf 466953) (lf 14228676692) (lf 466953) (lf 466953)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 108862791794726) (lf 3416479) (lf 3416479))) (node (node (lf 10847144912192639614982) (lf 7822320286348798918672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 123158187999296) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 17181925504) (lf 15638241481) (lf 15638241481)) (node (lf 3227975) (lf 127557845188696) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 9445840982098098176110) (lf 1204357)) (node (lf 3154485291) (lf 864777994168942620) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 131954818023496) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 9932275720) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 105557613084700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 17046683676) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 108862053597192) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 1135007172595253302) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1008900880974069804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 747682760361295894) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186097745982) (lf 90170020102166) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 15838576688) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 864786790262095900) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423038629232654) (lf 1135023662652096590) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 1107967979624251400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863553039) (lf 138546787147804) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859493557) (lf 8264961087021922041886) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 1080973874818842696) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 137999715532836) (lf 8523604047) (lf 8523604047)) (node (lf 70927023611969) (lf 118757322850326) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 532497) (lf 7084261372214724771856) (lf 532497) (lf 532497)) (node (lf 8412670172896167502018) (lf 139650057355316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 1130522266879852612) (lf 7986864231) (lf 7986864231)) (node (lf 3391789) (lf 140749837434936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 1008906378532012060) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 139652204838996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 12348489736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 1134993975838007326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 117658348077086) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866671304) (lf 1130537656284774412) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280365782) (lf 8707610881700160389140) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 188425) (lf 116553870327875) (lf 188425) (lf 188425)) (node (lf 4228309039) (lf 112161863598126) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 91269867372582) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303419248833) (lf 108862657576996) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11611185285) (lf 95667175669776) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 14496784472) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8707908145663846449220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 878288798419763216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695688721) (lf 13422362652) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 139654889193596) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186217) (lf 16509747208) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187980) (lf 1135014320024813612) (lf 1187980) (lf 1187980)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 738675560972320788) (lf 1728715) (lf 1728715)) (node (lf 70926889558077) (lf 118757188632596) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1107976778201088038) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 12282290311) (lf 8265060158517142978576) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303684) (lf 9298239982621621616704) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449976939) (lf 1071984265065775208) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 135254426697816) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 1008893184392282140) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 9372081006510169096264) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1098959680723648520) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 112163272884252) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 7084324430306089467934) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1007624) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 9445795892225754628108) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558232961156) (lf 107215269249088) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548443) (lf 8855392013067104190508) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 10066722838) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509813789) (lf 711647907975233552) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 12080234548) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 12349300792) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 17180917808) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 11677319196) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 1144031961552699470) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 891803990382395400) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87420906365067) (lf 774708756708950046) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996881045) (lf 8265006123018195828766) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288983) (lf 828747552983023628) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 9445840929321540042766) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782210711) (lf 1144024267454660680) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 1130512369127571492) (lf 17114603743) (lf 17114603743)) (node (lf 70926084087873) (lf 134150485868566) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 7896125297933001785398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 9076897063737167347768) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 918839882200645660) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771155) (lf 9372026971011221946454) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374758) (lf 13153894408) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 9372026940224896368670) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 1144050110474928310) (lf 972858889278455828) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5972877321) (lf 138546787237955) (lf 5972877321) (lf 5972877321)) (node (lf 8523341855) (lf 1008901980485697582) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427)) (node (lf 9482770506746634698944) (lf 130852890460196) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15369281669) (lf 810727102998806544) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 9298059838636526469184) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 15838961772) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476770955) (lf 900827137522073616) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 1135019264605519900) (lf 62126769446929) (lf 62126769446929)) (node (lf 9002984002601856041108) (lf 130852286586990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323242088) (lf 1071986461069115400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 137998641790996) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 134150351650836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 1144031961552699459) (lf 1302683) (lf 1302683)) (node (lf 8657575985) (lf 139649654702126) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 138001057775664) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 8781713119864653971494) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 9664315408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9372081002112122585152) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1153059509154873452) (lf 15906726059) (lf 15906726059)) (node (lf 3440975) (lf 135255500439656) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 135255903092846) (lf 286725)) (node (lf 15637880997) (lf 123154966773776) (lf 15637880997) (lf 15637880997)) (node (lf 1053954476615417994) (lf 116561655005256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722712141) (lf 9529573384) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 14227767324) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 90170355646472) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419347177) (lf 9002677717688710758412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 1008905279020367907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 900814488709169196) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 16845537300) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 9445705824631253565460) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 7822284277342989189172) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 138003205521456) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 891820483057057840) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 810742494416699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 123158993305676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 828744798566531080) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046280383705464964) (lf 117653516083228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 95668115193886) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 130852286480392) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 972855590743572494) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080563219) (lf 13087801408) (lf 2080563219) (lf 2080563219)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 10403102742) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 8781478923887937257494) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 954842291477118992) (lf 6510092319) (lf 6510092319)) (node (lf 125907840344261) (lf 117659824472116) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1130538758749208632) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 107764488110136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 918833285130780700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 16912449614) (lf 16309182611) (lf 16309182611)) (node (lf 61030076637231) (lf 108856349163528) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 112160789856286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 16845471756) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798700558169410289718) (lf 8707538824106122330132) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 1008918479804039244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 105564793733166) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 972867689868099620) (lf 1843297) (lf 1843297)) (node (lf 141304359002305) (lf 9445795897723312766998) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8855401025763917086774) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 16845946950) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 127556503011396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1080969471201902620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007239381) (lf 9372026976508780085344) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144045712696983726) (lf 13288128520) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 26939175837705) (lf 954870334929666092) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091735) (lf 7379481350381815316524) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 891797947900542990) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 7969822183543728963604) (lf 1007723) (lf 1007723))) (node (node (lf 3825377289) (lf 1080980466318344259) (lf 3825377289) (lf 3825377289)) (node (lf 12819292335) (lf 116559910174766) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 16845684774) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199943) (lf 8265006115321614434320) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 117660629778496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 16846323828) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 8560262136579375169606) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 9445831962804215513176) (lf 77978150488493595035746308)) (node (lf 15570763942) (lf 138548129792016) (lf 15570763942) (lf 15570763942)) (node (lf 12249052438445024641036) (lf 123158724870216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722466349) (lf 81367081844744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 107213926793244) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 16107044892) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 138001057775624) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663541480) (lf 9395634188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3557007381) (lf 878307492667850806) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1130537656821645332) (lf 6241820701) (lf 6241820701)) (node (lf 70927023792239) (lf 9076870022348193775636) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 999886538786652302) (lf 16912449603) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 138004682096688) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 972886377069330480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 11543085084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271330887) (lf 138552156323916) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307497500845) (lf 1062931982679457800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 698139315498287116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 107761669537806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 963880282359513160) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 138550008840236) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 1130534358420930582) (lf 6376054863) (lf 6376054863)) (node (lf 70927023841345) (lf 9076680872263355498518) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362313745) (lf 1134986279256293392) (lf 4362313745) (lf 4362313745)) (node (lf 125907571875973) (lf 131953475846196) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 13154607172) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 1135006070465789980) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 131955623329876) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 134148203610120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783705509597364358) (lf 10940039198) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1144001175227056158) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 1130533258238197772) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 9002749779680795328532) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675913) (lf 1135019264605519939) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 1071946881670430756) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224686305) (lf 11006246948) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035937878814244998) (lf 9298167919530025418806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959)) (node (lf 3473719) (lf 135253084520516) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899020807) (lf 3277185) (lf 4899020807) (lf 4899020807)) (node (lf 62125695688749) (lf 918844280247222300) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 138554572243056) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202601) (lf 15838576648) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9731948684) (lf 1080971124496269356) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 1071941932995690510) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 107762072190996) (lf 2056427) (lf 2056427))) (node (node (lf 729097) (lf 1135023662652096579) (lf 729097) (lf 729097)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1130534359494672422) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 8781541983078813581350) (lf 3449251) (lf 3449251))) (node (node (lf 12282355879) (lf 8265042144118633463824) (lf 12282355879) (lf 12282355879)) (node (lf 128107668906183) (lf 9298167925027583557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145161) (lf 1071975468972752984) (lf 16175145161) (lf 16175145161)) (node (lf 3293511) (lf 129756868477016) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 3154468875) (lf 900806791724777500) (lf 3154468875) (lf 3154468875)) (node (lf 130305886871693) (lf 9372026963314640552008) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 972858889278226440) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743115) (lf 107215269134364) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 1144052852273938460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 138001997414408) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 135249326424076) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371454885892) (lf 900827140743299136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564861) (lf 1080958476085739564) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 9076536757075279380502) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253981) (lf 17047249022) (lf 253981) (lf 253981)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130511270958104632) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 15972810800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 95662746484764) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 1008923970718318670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8855504637150434525356) (lf 11006148616) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863667727) (lf 138551552344092) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 100066161770526) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 747682759690207244) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 140747018862606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 819750794927980590) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 828752501791981604) (lf 6375989279) (lf 6375989279)) (node (lf 70926889525345) (lf 127553416003606) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 794641) (lf 8264852992934283558928) (lf 794641) (lf 794641)) (node (lf 7822338331541218279556) (lf 105565330604086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1130531062973005892) (lf 7449927751) (lf 7449927751)) (node (lf 3506477) (lf 8781623057767711047736) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 12214255644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 123159664394326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 972878680487821320) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 1144001175226966046) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 123155906297886) (lf 34638307581975) (lf 34638307581975)) (node (lf 778333) (lf 1107970729880502284) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 9002758786880050085908) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 466967) (lf 117653516173379) (lf 466967) (lf 466967)) (node (lf 8523341879) (lf 9298077843139431333934) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668568) (lf 137999849750566) (lf 140752589668568) (lf 140752589668568)) (node (lf 1157564759124345056) (lf 118758262374436) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15369347237) (lf 9297942718657935556624) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 139650191573046) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 16846094424) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391803) (lf 9445795923012080205892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 774698305241579536) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 954875276826345500) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406084) (lf 85221681618958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 17180917768) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8855247897879028072492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 747682760227078164) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658288700) (lf 127553281785876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 4362543153) (lf 9371954891426951331886) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 134151559610406) (lf 3383707) (lf 3383707))) (node (node (lf 15503646887) (lf 8855355968876922372112) (lf 15503646887) (lf 15503646887)) (node (lf 127556839325892) (lf 9372026958916594040896) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742795) (lf 1130537662458789992) (lf 7315742795) (lf 7315742795)) (node (lf 3490125) (lf 140751984918616) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 1080950779503951900) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 13690847308) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1107966880112607240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552868493) (lf 5235040284) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 94568603549726) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 2056200) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 81373390077966) (lf 16577880243) (lf 16577880243))) (node (node (lf 116560313360530) (lf 954870336271843392) (lf 116560313360530) (lf 116560313360530)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 882790749182656534) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 1062931982679670806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253969) (lf 774698303697944592) (lf 253969) (lf 253969)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 16845832248) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1071986461069115440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 1135002771930857500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 15033172046) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 11140382728) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 878307491057238046) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 8855301933377975222302) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 882790748511567884) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 675621311187435540) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145159) (lf 1144024269602144328) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 100067235512366) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 11006148635) (lf 15101321375) (lf 15101321375)) (node (lf 14167680482238421401664) (lf 135249997512726) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 1351843) (lf 6641602564839673528336) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663)) (node (lf 3178801) (lf 108864805060676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 105558351282204) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 138552827412566) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 972885277557686280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973577) (lf 810742495423397932) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 138549069316126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 614427) (lf 747682759824424974) (lf 614427) (lf 614427)) (node (lf 9372058511608756486326) (lf 1062930883168043028) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155863) (lf 139646433083459) (lf 5973155863) (lf 5973155863)) (node (lf 12953575607) (lf 11677581358) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1130511269750145062) (lf 843843) (lf 843843)) (node (lf 1157564758318907584) (lf 134151425392676) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551800392) (lf 16846258284) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3178821) (lf 130855172161606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624254603) (lf 1080971122617221136) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132681342992) (lf 639004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 85221546491912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577380161132323242032) (lf 1153051255569743880) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 882790749048438804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653533) (lf 135249863294996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 8264961099116549947444) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 138001863180336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 9445840942515679576102) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707295297670) (lf 1134986279256702992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 112163608428616) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1108016360619688046) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 140753058660456) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 140753461313646) (lf 548869)) (node (lf 12349391012) (lf 9298167898639304491024) (lf 12349391012) (lf 12349391012)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 62129722662989) (lf 675621309442588680) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143932939) (lf 1144021517400522768) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 14362001436) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 137999849668616) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837160) (lf 9445399575458545303564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 12080930868) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 7896107278036934131756) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 972862741596012564) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 8781713109969049321492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922744) (lf 8855301945472603127860) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 138004547862576) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 13153894448) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 864785690750451740) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 891795194289242120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401546) (lf 117660831105052) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740181) (lf 9297942726354516951070) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 138004682096648) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 1098956382188994574) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3691241495) (lf 1144021520621748288) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 16845553686) (lf 6510338127) (lf 6510338127)) (node (lf 2105473) (lf 9002839852772854530070) (lf 2105473) (lf 2105473))) (node (node (lf 237585) (lf 1008885487810871312) (lf 237585) (lf 237585)) (node (lf 112713432342661) (lf 123157382692916) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1153059505665212472) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 9445615772429915291704) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 98961281417244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 17046683726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438291535) (lf 393224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 1080950779504345118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 972862741059141644) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421719) (lf 8781325800401094754324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 1080976073842098252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 9371810776238875213870) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450695256) (lf 1044925283906158628) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304358904033) (lf 9076870023447705403414) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10773132750418740527108) (lf 8855211853688846254096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497927) (lf 117659958689846) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1130522267014070342) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 129755526299716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 12885426204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 138553498501216) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 972886377069330440) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1008900885470511148) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 7527055302971760164908) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 10403037198) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8707691946493453205524) (lf 2072827) (lf 2072827))) (node (node (lf 5972860937) (lf 14228414548) (lf 5972860937) (lf 5972860937)) (node (lf 12819292319) (lf 9298113871936450363438) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 972868789379727398) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1153012772662280230) (lf 3219847) (lf 3219847))) (node (node (lf 10846928735012479320070) (lf 8855301925681393827856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 9371909865326282195008) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 16510050422) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 9445795924111591833670) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 9445804952201567518828) (lf 1106053)) (node (lf 15570763940) (lf 139647641436176) (lf 15570763940) (lf 15570763940)) (node (lf 12249124504285601153036) (lf 9298167929425630068808) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 828743699054886920) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932933) (lf 98966985670684) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 1135039055815114780) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 107762541953032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663525096) (lf 1062926485121531916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5704491029) (lf 900827140072210486) (lf 5704491029) (lf 5704491029)) (node (lf 516123) (lf 8265060173910305767468) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 1130538756333289492) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747998) (lf 9076897043945958047764) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 999903581552459926) (lf 16913031292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 138005084799024) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 14496235568) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1135001672419213340) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 139651667968076) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 1071939182068416520) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 548892) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 9371756724247253647390) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 698140415009931276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 118756785979406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 963880277192015939) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 139649520484396) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130538756467507222) (lf 8523604055) (lf 8523604055)) (node (lf 70927023743073) (lf 108861718052886) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6509797393) (lf 6346391609265000529936) (lf 6509797393) (lf 6509797393)) (node (lf 125908377247941) (lf 9298239976024551850036) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 16845930564) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 129754720993336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 100060793061404) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995510293) (lf 9298239993616737894484) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090799) (lf 135247849455624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206245908618) (lf 10603749406) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374647496) (lf 1071941932861472780) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323383) (lf 9445471637450629873684) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825393685) (lf 1135019269370642508) (lf 3825393685) (lf 3825393685)) (node (lf 1135012671898681516) (lf 9371846805035894243374) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709958095064) (lf 1130534359360454692) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304224686273) (lf 101166076067876) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88255274414894044026257412) (lf 783705505234534416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 140750642741316) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1140924421) (lf 3342721) (lf 1140924421) (lf 1140924421)) (node (lf 35737416622097) (lf 109956397858844) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 139654083887216) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 15972810760) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731948684) (lf 11544059948) (lf 9731948684) (lf 9731948684)) (node (lf 135801968418967) (lf 7527082324569524437036) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 9002893894868871446548) (lf 2072701) (lf 2072701))) (node (node (lf 729145) (lf 1135023667417153620) (lf 729145) (lf 729145)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1098969578946330662) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 118758396592166) (lf 3482023) (lf 3482023))) (node (node (lf 11745419399) (lf 109960827043856) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906181) (lf 9371954901322555981888) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 1130534362850115672) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 130856380121176) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 918821190502694940) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 1044916484389896200) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 221192) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 140746884644876) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 918839882200670272) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 11543363628) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 85222217875478) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953199) (lf 7305658333195195957270) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080612369) (lf 1144052854756982908) (lf 2080612369) (lf 2080612369)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 891813891691561016) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 16375513136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 1008901980485435420) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339945998) (lf 1080981565829988430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368015970476) (lf 1098968476816801800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81604190059559036492267526) (lf 139646432993308) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 7527136360068471586846) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 85221546786828) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980596) (lf 9003056021156922195982) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985488007) (lf 13423370312) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 7822239238048180518958) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 882795697320525860) (lf 8523603999) (lf 8523603999)) (node (lf 70926889525313) (lf 129752439291926) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 794689) (lf 86871082516496) (lf 794689) (lf 794689)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 8781713129760258621496) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 1135007169977434140) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 9298167937122211463254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 1062950674377408520) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9346855575561) (lf 1144021518340046878) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 698139315632504846) (lf 761931) (lf 761931)) (node (lf 1144050111280234678) (lf 828743699055116308) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 729111) (lf 131948912164931) (lf 729111) (lf 729111)) (node (lf 4228243487) (lf 9371864819434403758126) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 828753601303609382) (lf 140752589652184) (lf 140752589652184)) (node (lf 1157564759124345024) (lf 127554355527716) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 12148056197) (lf 7084360451406527102992) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 15570526312) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473723) (lf 118760544075846) (lf 3473723) (lf 3473723)))) (node (node (node (lf 80396297311661228071944203) (lf 878296495001272336) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446957) (lf 1080976068271767580) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117540287063797563540) (lf 90170356359204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084186161) (lf 1044953867785797640) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1543675923) (lf 900827139535339566) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 98967589650476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1130494775867523092) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672121417788) (lf 129752305074196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 253979) (lf 1135024764781297750) (lf 253979) (lf 253979)) (node (lf 70922862534705) (lf 131953073193006) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 1153012774474874918) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761))) (node (node (lf 15503515783) (lf 112159850332176) (lf 15503515783) (lf 15503515783)) (node (lf 127557845983430) (lf 138551351017536) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040960235) (lf 1130534364192292972) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 129757942218856) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 10603446300) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464516) (lf 8855392030659290234956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 738672804676943880) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835717) (lf 13086867484) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 7084333437505344225310) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 138003205521416) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 675618012652552206) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 1008913531800387648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130511268676403222) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 1107967979624464406) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 532511) (lf 810727101253779472) (lf 532511) (lf 532511)) (node (lf 97926681115941660810297348) (lf 116560312827956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130531062167699512) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1108016358136594480) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 1144009971319816220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 1135030259721961550) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 1071947978161569800) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365063) (lf 918821190502998046) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 105563719991326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 1130511268005314572) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 112155421147203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 11007123492) (lf 17114587351) (lf 17114587351)) (node (lf 14167680482237615964224) (lf 140747555733526) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 112162400469046) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 1130538759554515012) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 7969885260326791331908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 954868679756480540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 139652339056726) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080995317913796782) (lf 1044942872669356040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854089) (lf 900814494413422636) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 139648580960286) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1098959680723877908) (lf 1024123) (lf 1024123))) (node (node (lf 172041) (lf 139651063988302) (lf 172041) (lf 172041)) (node (lf 12953575599) (lf 1135002771931119662) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 135250937036836) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125905692565637) (lf 98965710602256) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1080969471202017344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551784008) (lf 15973179502) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3195205) (lf 134153707094086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795126800) (lf 138546787237916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834291348) (lf 85221680726024) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 1108016358136594440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1135002771931029550) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1130511268542185492) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 140747421515796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 100067638165556) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 138001997414448) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 12348489776) (lf 3326217) (lf 3326217))) (node (node (lf 12416508069) (lf 116557896908816) (lf 12416508069) (lf 12416508069)) (node (lf 5302214667) (lf 1080973869248528456) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 1130538762373087342) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 130857722298476) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p27113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb224ac4ed083d001e2b9865c800b126424a84fc800301947a580671ea616f402f8ea1000600040028007049a1eac0f481850f5e1f643f783c30902120c0a182ed1ebd452e0b68f54a29303a47a65147849e07a28a2c5730d69450e1c5858f08960e7a8a0c9fb141218fc507507380d241ca89fc6950b4615f23ddc3930f75211e16b8846a27b00cc0178e8aa27716e424483c2a267205c3be4847837644ca3d5c1bb049a07a405b87ab0f13211c3c45139893a0f3a89bc013001e04fa89ac00f028144ce2d8805903d50f261ca83c88593018c1e642c585920c5c16251318a2a44be29c854ea25b126c1e4414789ce13841b487208287051c00d8142a25703e408c46bd8d4a2a1235cc5150996153a31dc6bd0aca1ae231bc63b0ac618da894c5190e9a154a893c54f0a761d5c2aa51258b5e176a891c5a703c1214e13c84d48f6f095442988550f6d448634a86b685cf0b1c18542e385ce0b8c19841fd86ce0dac0fe511786ca0bca87fc0f902813ebe2cf841b0c753eb67d68fb10cd23eba816c2550dc240b2418c7d910611ece88b87b2839706e401b822b03953a8e07c811e9d0743fc74180e71d45447e2fb8638a23b1ba43738758a2371a5435d46d78dae15b436d51199f263e543348f90a22f2154431483d82f620f427e51158b9e07f25f7c1a717dd444e1af9068a22306740d38a1ea21f0e4c28a85170775155e18c8321070915562ab84e10aa9443616c884b90ca1f2e42587caa217171c38b86d4a213069c0d98a66a20f14f42a75105836606740d38a12a20706d4880c1a7151143fe07080d91d1942ae0da90aaa1fb01e405150fb82fe028a87cc43d0d4143de03c80ca854f0a9c08c50f58e2e196a879c1c1043200aa86bc05321ad43c680f8118a1df0d7c1bf50ed803a15f2875c5bd07830e341e050e9871a01741e1484590722112873c1bf0b9615f2872c6610eed438e0808495088d4386039879d8f3a437e4278778a1bb20ac3e0c8470f81436e2ec81e90cc2209a86cc84d0f79435e1c683c121ab01cc869c7e7109a1dda868c01b0042032a867c21704bd433642b880590962012813c6df204d432e1f785ee839f06e482b81cea1930e2c1ce50c7909a1f9a862c4e909f61082861c1b90395430607180e91d1942fe0af815302d63afa85ec25f0cbd42ee0f7865e990733c4641814b190133c60af815319e142e62df85ee8d2f1bac34b84fca16f1acc38250b581f2046a055c54306de1c8a053c0a7002202aa859c51b07461082858c6e90a7e1b4439046af8d5e1aac2be50af867e183c37b418f82f6063a383c6e906c614ec3a587210b8e0d1c28c87070bee0482632c53b18c942b62878609204d3196374874b18c70d8c3914bef833a28725f6c72918d12fa66318bef17d21ca45f64c63a15a31943968c62a15b1cc439b8c6aa157069c0d98a62a153147c38343898e5e18fc80341218dce1c1438386950b3a15f208ec11d002604821c3c389062a0e1a3b3c04707691d9600687670ec9429603390a4a14f217c40c50a5872a12ac2e683d0a1470db439250a18b320eca84fc587039542761b4871e88df117c23784fca1371a5417686d8a1330a4419850978a36109284ac0210281023680c8a79011a28b2849c0f902891c963748724a1230e4c0de80490055423e1f59082a11b167c20b83ba99df085c11e4ced99de33b427e508ba10e20a2844c5a700920eda3f1c8170fc5421e427879ca10b1a5436c50838b8642023d2c0fb06611da63b487a4810705fc04143cb872a0f2a840c395079941fe2e485d104c141ce1ca9072a0fb074c015507b84ae0cc23ccc76f0f3140be81787fca0f317dc32d50778fee214283ac6e903fa172c2e78724a0e717441e65071837e07f2837c0ff027d41b607c813ea0d715cc35b5069842e0992833c39507a141961ca85d107a1418e0df85d103f941861a283808f0b211c3c2505f868e0e1282ec7b10fef21843fb478b90721e2a41ac8471069416e34a86b4a0b314641a5880f8dce1c1a3f0c84f0fbd002e00580010b16184c1ce8835108e1f82403c861100d1dbe3b787fc9017207c407476d8eda202a82bc7e3102e1e8a3e2c34520711e3e3e2884b0f1d1c7e374871ea0ab1f7c4278828a0a705ec0bf80caa0a317dc319504f8f8a212c42b504d842e0982825c5c10bdd41262cb86b70ada17ba823c5610da941162b685730cb5410e2b085630cb520fe3b7883e8ed70cf43b5504190be214281fc6e10a6618fc387503d868a0dfa81dc1c103860cc281cc217048540de3d3884d0fb940d6373834d0c5e1c22819c05f019540c60e88349047920f6080818e8f8721543e1483b872e0e6427e47758872123a3b5c5130c161bda26bc21706920cc226ac6df067e182c33e883b107a1dd43b587f710a61bdc26a84d6904306a40d989a28f77168c1dc46638f36198642687a681a319842b58662819f033c00c80d08ee71dcc3dd47638ec620842af502da05a1c4a817c84110cd40b643387b990821ee2815c0f9005506460bd8190a05310ec23c50278cfa1bdc41e902590aa214a42fc86110bd408e1bf831705e9408642f88670eea1dbc42887fd0dee135e26b8436a03f0c2480ec34306fd406e10b8793869208fa3b8c7710f25406680c8b110116272280cc089012227da80bc401083d4056300832d09f9) (q (ReplayFast.packedGroup 6 0x93c33790daa1eb020406650d98b0a4492832c5cd2259200e42a88029eaf01a48324f4d81fa13f2003c0070da500060008f4c9eab06ec12981e8873f0e2c1cf41eb837607aa06bc0d700e538d603281bf05e24452000ce3502da00027a9c1bb228d3d462e88f129e9716c48ab4f1380c6419a765c5850b5619bc2ec400180023d52418c0e500e51f9e2c1912487a317dc87a40018002174c10588311e2601943f383950ba212741e847e78002174c10788311e26082c71a87e71ea51ff61d184cc8fcf014c00083df0b5e0e3417480650ffa12041e187e7109a1ddc0af8ecb01d201cc016803522c63d423fec14501f21ff2418c1531c691dfe0748072894f1dfc41885d88943129c2504e8b8b860f4c840484f80ce3a2a22ec45d09f91f7e1ca806709560f3a000ce35109e000403387de8003213c00083d321063d5a427ce351ea600041ec8f5107ba3d547a58f569067213c4194787909a1e1a7afc2290b1610247ac4f4b85a61ff2750cf6104fd205e01080d28fa706ec86c42d38b320b4a3bec7470be314ec2a943358de22fda169c46b05a5092e43087d3062500067ab824b0002018c7508e3500ce3c4c0348f4b0096007c2f88f4d07da170c06f83350efa205c3d691570b7644b47af47a786c61d241c240019eae092c8a18e3522923d2c7a985bd229600047a642d586920b1a000c05f1d42012c06f91570f4e21343bb807305aa00047aa5157837645828a5c7df1c69452671a80650fbd450e8b28e34a27316542fb867f0c69446e2da842f078121262b9865e8d8b0d8c80f424b849638d223fc6c510921eba23dc47b09c611fa3f5c34504790ee61c983b8817302e43c4c7890fd5437e2b1865ea1b307a41408f61a1b21e9a7aec31904bd092e8a4824a90870e4c02188429eb70ae423686ba9eb317cc3094e8b8b860e541f691389a87092406647ed871a0b5c89d86db093312643f64d41872a165402183eb1087106c1db46c18832104c27e44a1894213f2243c49f0289092e7ab84870495162602991568ab71a6419844878ab21624243873d1eaa156c4218f4b00a21b02421cd411086121e2ad85591ea6014c24385c50b7e3d2c7ad914b05aa01cc3be88170f5a350c0f444879ea6452c029858905aa01cc2438f4b1e9a156c2ac877d102e1eb40f48249049e3d6c4d1c67f0c8916267ac858b1ea216247ae857f22960e4c1f7846905a60ee476580431d16060407989a290931f644244f4f8c8631ba69fc70d18dd1ff60af8eca8fbf054c78945f182b63d521e6c0210151092e7ab824b0be21cf47aa83cd1ebe210c7a782031e9606ec02885bb0d8334fc3be88170f5a07a436082490b863d3412786451eb50f3639e8f550b860e547b08f4b00a234fc3bc884f0fbe05c47a787fd0799208e1c58035073d17c61258f57223617c47a546c18cfe350c7ad46458bee197a2f8cf53228616f40dd8053071a01cc86b87790efe1df442787d9102e208c3f787ad07861b6c0f4824921be3d7c360855f0be219147ad915b8cfe16fc32f50df8b7a06ec0f48249071a437a8a1c2d52295446e2438f5685a70e4c16950df8b8245742b986910abe19147ad844d8cfe197a1ced1450c61092e7ab8f5904961cf47aa8f611e9601444218f4f1a7e1de442787df21be420c1f58f51071600d41cf839d228611343fe844908123d747658f5f1d160ae416b803f1d463c4a6a1c24f1e991ff61c587fc9a7f170c1ca8d431a7e01cc0ad8167005a00d489e8f131d963d441f5859907720edc1e7843b08e2104c25484fca1bf01440dd87790efa213c40b87df0f5a07ac2ae85bb1ebe420c1f58f510ffb00d41cf9143089a1ff47ae82b91d953d864218d4184063d3a69ec21f06610f367a883eb079921be86f87de90871cf40b88f548ffb00d41cf914308923d742cb911a8f0306ec2dd82d703d51cf62e1839507da0f32125cf591eae3d4c125914a85a7011c16946db837616f40f545f58f0201da125c24b1e96121e10191648497014c16a80730efa205c3d6877f0fb21fbc1c681bb0b7a092c7af913b03d63c4c165848685ab00b401a803105a9121e7af85bd03760e346a187790efe1df442787d9102e208c3f787ad078607ac0f484810d8209240a1855f0be217cc7ad85bf0cbe1994341836f0a861c82125c5bd0376014c8b38f13066a1df4125881705961eb40f5433580e60534016803505ab3b2c7a8846b07261664169c3ef0771092e2e085bd03760e346a08d3d0ef21dfc3be915b109e1f6440b86671e9a208c42187ef10de1eb487583c322ba07ac0f48481090e1a4434a82d305aa0934125824f0db6157c7ae8f5b0e1617d434184371ec21ff437888410d4e1cf43eb83350625459e2e085bd0376014c1c6849f22ca0bb40a290850db61b6407c8f5d0e161a44765803100e61de43bf915b109e1f643338f4d104621bc2af85f31eb61a0c7b086f106f61cf28b2c16b1e9d458e23590b4a2c309340f4515f83da03428aec38d037616f40f583c30596120436c515b8b7a06ec1c687790efe1df442787d9102e208c3f787ad078607a424082490db215cc348865f0abe17cc7ad5159807e42d28abc38d0b72120c1e1515586de454e2a1818e85cf0d9c1735151801e007c2d184690771453e235811aa29b003c00d846d0572047a3d5c6d70db2171c6324499902e) (ReplayFast.packedGroup 6 0xcec35286f49583487c5605257a3e6123a92ac30706fd488e1a69222a4a7145c2a7524f8132493a928c5c50bdd1c4e3208712a49f0254015524d83a2081a925c4ed084949262cf83b8a3e313cc212440ba3e2102a923c09d01e549161fe840aa4871d1c2aa52418a761d0c2a8523f8676413c37a52238a32488a91ec09d084948ee21f8104a473030412f52238e9a488a91bc74d0aa948d631f8712830f14d405a8186a4670d14904523186c60d143a28384a45f0744915922d8df608fa915c1d1058148a61a29204a44f0ff421b522580c200aa911c627101d488642d88110a8d487e0ca8a72a43b027412147998f3210da90dc347240947f61b591fca43314cc90bc3fd241d48563258712a4271b0c62c52118ad617ba827d04f0541483e389902f086d48361638327047d482e190823ea4130d8c3a5838490931eac2e38848a40f183c54748698fea21a2902c35f0709116e22d84fca4071b0c388520189d611d2125c287049547e629c91f8a3ff0cdc28480910226060a8fec0c3215d47ee28a8550a3eb103c8fa8182a3f313142a851f7818609923b9c7730ffd47d63f98790a3e7202c43451f18fea216a8f7c40509f947b642c87f3081d47ae54691e9832a2b628f3c23d23cb086c31851e388f211d478bc04722751e3e1ae830320390a8e3c782a29c7707b412f4e278c1e3a6a710c0670795016e78b8e2700ba016c7104e279e2e38ec02c8e269e2f013c02880531e2d47862c98036a3bf197c2b185eea057017c81551dd8b7a07a28edc03701ca43828ecc06121fd205e02f88170291475e01980e521c246f28eac541031d0c4e12a87b90625474e29d8720a3a3018c89651cf808203ca2c7c4510b1d45c624082cb22e1473621b84df8ede137a8e5c5b10bb51ec612587b1045947262b68848a38f0a640e351ad8b4e46b28e2c7ad07a644cc03951c38a8206428e0c699052946fe02183b4a2df0fa48b751bd8b0e00da8ddc5a700920eea8dcc5af07be00cc8dbc587094d46d62ff8220a36715cc2b186baa363161c2d5866f233200da06bc02f009a035a8d7c49d07d240828d6c0490771129e2538072892f125c24984fca35716148d4476788d61d9a8d4c39f2192142421c840f0fe6137a7a9c5b71ea5468e14d91a2a34f019c84151a58b2643228d1c5910399468603990e503d1467e23280048bab17548644037806e089486150dd84fe43742ee519d813a108a8cdc35f203d466684388290bb1465e23b919589d6153a8c9c7e50ed207328c8c1811339463e02e85bd1ea546361e98428a2cf16fc8b344298b26430c82b839e824b04940064423884613942144d438b7a01743308d4303d143fe12e85cb20e1091e07c824721fd462e1b382f688bb119c22e5189846617ec03d518786ba0e0205cc0572236094405c518588e60eea82ac56b0c6101ee03d82208bab41542ea518386c60e128c0c3610709436e2e390daa2ff1464380517d8b3e0eea170c2e1028945ee2e49066a2f30dbc8bbc543032145d628b841ea2e7045c082458f8b1e0e7a8b8c1eb09320f0a8b7c46b077145b618a82f8a2d716641db516989da154a8b3c6830bdd04be5ac812f1669459614781048bbf13b42a745dd8bbe15642ee51638a7a06320c9c5430325458620180829a7734e469d84fc9e9701547a5515d8b6207a28a5c5c9079d44fe24c86daa1d716542f750ada15a43aa89dc59f076d436e82286d2a197410c85c50b78ea60e1a857c53d032142b63f787af03d1427e28a847ca0eb0b2c0a150218ba20f3a80ac5c3079d3d7e36f902090db1b7c85648618b62436a003c5c7000d21560df9074909b1bb480a4841809a3d2a41cc66b1ebd20961c9913e8fdb01743f6481f871a44ea153c0fb054d20760dc909e902b1b7c85748138dce42da383c70718c91f6e2cc90ca8df31b7c37c41c9837207220e3c1b9038d07360dc81cc830705d40c143a187160e820c3c177030d079e0dd81e687870e341e141e9837607a238ac6e10e291c4637087108e1f1b84387476b8dbe1daa37ac6df0de91bde36f86f68e271b8438940778fb601da3e8c7db0fa11e563ed87949023207c40e47f5903e1fd23f9c8410fe51e0e42a87828ec321543b045f590aa17d23f8c8550fe11f5643087d48f8f21843e347d7907221b2006c84d0019157e412855e89bf205426f47d59022137a3c1c81309bd0c4e3eb83128ec31f5418940778f0601da006c7610019446e02b911aa263131489846db80ba1b6a2c4c3dd0b110b261ca82c883fb06fc0fe5123837a448a87cc6eb21f1072e2c681caa1c70e6487150eb80ba43aa854c6e721511d9e1c98766a2930d7c81e4c638dd2318a846c393211942861c990a0820b05f408246a18dd61a82110c1c104411c76374871c8e431ba439047238dd21c8a202c397080907860de81e0876b0e4c1da43bb87260eea300c6ed0c011c1637387048e071b9c38147018dce1c021e7c395079d0a560e18294888f0e64223418d82f606320c9c17b0325062e0bd818a8e131b9c38443b787260eda1d9c39307651f7e2e687dea1630da485840ab8dd202aa831c06920c542261c99088a06b147c81a5147a15627a2123c0bb005509061208319048d450e11d8330a25b172484048438bee18c2173c31f062a0b9a3ecc59f10851ebe3ec87aea22b100c21250db8376))) (q (q (ReplayFast.packedGroup 6 0x339c6e183eb23a12b86570822906360cb412184fb09d210945884afb9b860f746e94ae18b1a00b4303804715c20f4c1f591db00a6370a570c407214211a441ccd0302ce374a41bcce70d2347446e1464984520c6c196824309f605f4274817f00024244213860716210a664378072839705fc0bd825d01a5002e196832305320994124808f02fe05ec0058649194a072c63e44a7a10e1efa0e5c66b045209fc3df8833210e20e40e58c8f00923212005c32d06460a641308249011e00b40058ccb094e1634861879f0f821a4413f866b1bbd1a46196832325460992005c32d06460a641308265011e05fc0bd800b0c930354065400b808a05fc0be9091049200b40bd800b0c9219ac3488837045209fc3df8833107233f40a681651a3a364c426c2e9226d20de65e83d9106d1a46335817f02fa424403987790ef61f843e086908c9309246678db7045208046f9867507ca4372005c17f02fa4244324800a8d2309fc1148cbd0b16181c864400b809e014c0bf817d212205ec348800b028204fc42682e911bb34040b28d96909b013c00581ff109a12740b281711a0d002e33585f3195e002c68e484d8cd617cc65d8d93001708a4204800a8d23342c0b281ff1b41192602983d3106e1a443248dca906f0f4c3248cc08d2319ac114827f0f7e20cc41c8da90c93174416444a7999632c46a680e50cd609fc3df8833107234dc0238cf302fa05ec0b2814d1a6a3444174813e853320dc6658ddf0cd60a643248c8501ca129c6a48d30894f20dc3248299190a03940478ddf0cd6332c01684a720e21a441018d35109a1dec3e0837505052136072802d09f613c427484f7109a01cc029804f02e234ec688884f1a8921360b2817102b233cc6a28d11008e213c69b83d91a711a46016866b190a0394253820f1a8e0ba4688804f0d2201cc1f2814d1a6e011c67946918b56160433584fb09e213a427b877b22661f044178c810bb2336c1e983df059234ea253c5a90ba2171469c8d4700a616041ef84a68c930a6441b8ddf0cd6332c0bf817b03961e7c3e08c810c92034c63f4649853220dc6ef8ccb0cd6072c3cf88350f82320441c817f02f619240698ce08c930394665808f008e05fc0bd80d306360cb41218cd701d6464214cc31b065a090c04788371bbe332c27484f109f613dc426802d196231f42c690c30f36198414c8cb50c2701447a942998be619ac658858d005a430c3cf88350c26421c414879b1ec233242e2820320e2181c65d8cb10372005400b831b0652011c2cc8cad057e15f414c869111ba2b843b185b30c9233543648afa9ec316ac2ec83e507be0f9c65e8cc1198e011c8d78cad029a32ba640c25101b609fa41bc08f06360cb412184fb02fa13a40bf9091008a109c41b8db7199e342c2048229030228a241bc4e909f605fc0be9091084e023c18d832d048619ac022817f02fa424401681d7198608a441b8c8f19fa03946408d5b1a93093c2db805104fe3d840f44c8182fe05f484881ff02ca364a41bc2290812162c41c8ae714522bbc41b824f0fc643241d0811319ea320410083e51a11332e6a492a51995352611282291a9133b66768251049a35aa676c4fb09e213a427b8cdd049e33b28d0c17f02f6034a047cd811bb6023c1148cc2a1cb17b41fa48eb82fe05ec0699053049203548d048e1a1ca01ca047cddb06360cb412184fb09d2023c213860702fa05fc47088e30055181e9548cc2811f376c18d832d04864a9c27d817d09d205fc1c99091005615c4957842511c24ab41e9888b0aee15c42bd817d02fe4a744758607198632640008dc3011e4aaa957c17f02fa0e4c015856909f613a495748e78336239a957c425076d4ab684083eb04154a9e0be817f037e00ac6ed84e909f60e4c21392ad254d46668cc881ca55b13a427d8393084e089c4718cc307264aa2955c05323b54a9e1ca8393254e08a447192a9881236b2953c17d197a3304658858b03fe080465d8c7d199200d41f286750b5e176441487e1073e11240b2811b19594a961138cb0a547035482952a1a2224a7e4db81951355204e28e834b10254a762f6820b037a00ac0ed857c8c2f185c310857ca5371bb42fe84fc827304cc09c802a83eb07d4105529987260e5c20f52978c3e18542be52958d5a1ac42be529386ce150409d818ea52315b42b086baa51f0fe41f985c320cd10ce219880d8ede2032946c367026e062a91ccfc51cd60f647ec50cd8ac215ac31c868884cf142c35286f9219a099a22bc5f90809099e21c84b908ad07be18c831503de48e2131c2670642098a40ac50324422052945c625083d4a2621c87d4a50f1d1c941c65525054a162cd81e0a5070db439152818a3214ec3a18552a4eb146493a527f8e4e0e1a93ec36306fd49ee2218104a4f30d1c4074857868e1d441c24805900a215a1c1c3630e8a0e0a93bc53f18c53d7e31f8f5f243d499605a877384aa1dcc21b51ff867a47fc352879510ba499293ac751101d49ce28786f6a4e31a6c223526f86860e0a936c74b0be11df628b877ca3f314548fc526b83da0982934c319062a0c5c0f682610e2e0bd23b8c7710305499e109826d04594996307850f0df1498e2878814a4c30ff4207525f8a72154a402c80508ad497636486cf24b7188c30c857ca4b317dc91ac59d0c61487e29992348deb) (ReplayFast.packedGroup 6 0x88c8998073005a02a44cec41b1b59035e004832d064601841308cca80d70024035806104160024035805f00c208344f38c8280d7035c0358dc28fcf13c4191832909ee1a8437d872080d7035c004804b18fa375c1ef85af00d6330c017807321ae1ddc89990c7105e339c0048065085e3494025801d103e43640f1899d1bb636b46ef8de70bee20943f38de280d701ac0178cc280d7002403585af07be012c63e817b00e61ddc33090c7078612046578cdd20ea1b6a657c3df0012012c63e80730eee19846c08f4b1ac52b862c290c8825b10bc86b40d7801201a4105800900d20834033800f18fa360406b83d31bb604b464283e71a4a49246e9846b15c104b669489e71a11035e025806900eb019c0318ce71a4a330c6b180d7005e01d4126812c81af035c6574d09829a342206dc0db1aa532de0238cb6995f054c6574dfd9bfa27464e88199034a22a24e8c9d11129094e0bd82529bfb05ec464c8bd111206c4464425384a622f40d6888884a7065c0d18894825f094c217812f1541324e0be817f192537ce0be817f0aea15dc0154ded8b8e197a096c12d0eed366e33190c29a8f0cb418d817f0146029c020823e9a6b05f40bf81bf00d200aa55cc03f01511e1e2c9803d21c2430a2aec4fb09d205fc05380a10086107a096c1bb0f0e19840f481e7016e1574096800c94332ae452e819f14312ae60d481951571347600780d28b0316042ec4d0780c2034a67ac9b5032a269a66ccd811bbe3d4c6b14cd58a260d0437b4ccb82f6332607980ce998340644d54cb782fa453a13fc4a704fd32863cf87c106f60a0a1e8c3d1024132261278ea11ea5072e0e58ca098fb31f465b80e3191131f607480e718f932f6438819510e521e60bd887110e6066443c4cb5997a33241eb8cc09927159c2b4802a93a3066c48f42678222099a092c5f722b50396196832313a1002e4548195119100266c0832d064605fc0bd8cb51932370c07280091bbe002c1308d6301a6093c0768ce7085e273a005cc99196a370c0298cf51b02039466181251bae05f40bf81bf001600041018d9b19aa332c01583931b5a0f646494ccb80a6332c02383d91b59332e112807323b61de42c990871b5a471c66c400b824a08046eb40099a0e00242fb8125196a375c33f85bf0cbe32646e1805319ea0cb41918ccb04be002c6b14ccb801204946eb832d0636332c100823c999719fc2ca913919964312683c1251bae00241e98cea99eb05f40bf8c81212226fa675c5950cfe42e2665c3930b7e05f40bf81bf00560e9c2f74cc79a9a08146d04cb5824a375c65a8203199532ee65d8171198d332e64c908307da366c0b88dd2996b32646618cb51d16332a66cc0471a05335668181651b35332e6c080e5196a00242ca839509f60cb40be831b09d205fc665842119aa17dc33f8635047a06f483e4cd5805e335402880730eee19847a98dde99ab33540bf817d072a06f4015804519ea05340b38d13109e359a66acd63005e014403987790eee421c3308f531a9a47846db4ccba11e32d60928dd693cf05f402282b50231036e65a8d6b1abe036c66e49d184c246824dfc02f006a32f24ddc9bb139a26fc13689e6939b09a413889c6937726ec4e689d0996341ac31949cd84ee2732649c59323b5323e2ca92110c693206019802f1961162602990d50b1123462df865a90eb22c40cd88d08397324c1eb8c8e824b326418d832d02fe05f40e58c85212208f464083d31b0205ec1f383df01ca374c661913d0002370c0dc8225237a47448a5879b01da339c24e8875135e01d402681251a4932060e5817d02fe32048488c8599320f946d64c818396360464c817d02fe0f9c1f283df01ca36b46e98cc31bbe00046e183930cde08948de879f0f8209fc1278d63037e46bc0158d25008e2b860a68d0281d7034c07541cb9986174c0be817f02f6072c8488ae107ea2b02570c1cb19322b846428dd28397360464c80e515c233546658001237a46c40e587a3226632046ef4cd580a6475c0004ccb8ba613ec27884e909ee34ec8eb91b100a201340278dcb1abe339469090ff05d2083a652cda918fe34da0e5d1d7236201440268ded1ace072c6754c85872a32140a686911a4932160be817f037a00ac0228d02990300bc06b807300a2013c3488d1303963362072c0e5198531fe02991b881b701d406d80b9885e02e2570c16d193128968458648933b26742e585c71ae526766fe85cf1ad520de02983c28f0b17dc873469182fa05ec24e81408c9316b42ed460783ba08f21f5c2cb0db507162b5863881272ec43968bb2811f165433f85ee801336046ed8009193100de1e985dc80130024661400b8b7a23aa004c00901ca08a4047831b065a090c27d84e9084a002c3038dd7009219d400081b9237a1e6c3cf87c104fe09248d080ed19ce01341f5400b89f613a421280e504520c6c196824301e62702004c2290016023c016831b065a090c27d84e9065219240e281b90b1a00dc3cd8ae1084a00241c6805323b60f646d68de3008e0b1c681829f144a2bbc04381090019002627d84e9084a163401b879b03720394114802d06360cb4121800907a6024c1f5869101d90fae01689c1133a21d43038087008e00340848d028127013441b40098b1a00dc3d191330f3e1e14072822923b6035c00480930c0e)) (q (ReplayFast.packedGroup 6 0x5b46d840db872a34d40bf817d005606f406d803500e61de43f088eb0ab2432420380a904461e1c00040db81b6356a072c051009e344c427816d1acd01361ca80c91a6a0394028804d19b903961918395019234d4196825f1b0209f46f980750006376c6a085c3089a05ca06dc17f1a62036c072878684fb01d40018ddb1a820e540648d351b020cb4191804b00c6097c0b985c3134505ce27b8dad19b200d447040db9a62356c0198299234901d606b8d810192002463e804b003e370c69a807481af000c06b802f0062036c4df8c81195a0b4c1028cba81b7376c00180d7006600d406d8d370fb20fbc0b68d4481b7376c00180c901ae00d40bf8239040a02a420d816b1b25035e06d80d700a63604064800304fa05cc27b80730eee431c673911b1bbd05ce10081bf010a05f40bf817b00c243dc01580d50726014c0398777218e1de43f081731bbe31e46d680010b6a46942c990d707860ff421691a884fb014c196832302f6098413e80cf01aa1f9213ecce71072358a06dc0d71b02376c00185950bee19fc06d86310c66088c11c80011bb6106c2df867f0bee197c12483d104ba13dc13e43d19bb6101c0298d63133a477481b91a481b7000c2df8ddb0cfe17dc06b8053019210ac06a80730ef21ddc3bd87e1210e19843e086e30cbe09248ee80db1bb6032406b80f1085509f602987871b59036e1248ddb019210ac06a8d810006097494080db044608e413e8d3106f6430c6bb85910df635ba06dc5950bee16fc06d83d102fa0c8c0bf80a9080e106c6ad91a51a6206f40f0802b203e37f2371d0791bb510ae0bf80a30c5e02821e8c01f21d9036e2df867f0bee15e42bd83d081af376c00185950012007c00e80d70bee19fc2df857d07a200246ed800301ae036c02f80610b2a16fc2fb867f00a631f4039877b0f821ddc86386611b020cb418d8633044608f432f865b049209f48ee8d13103e35cc38b8d77040a0ddc6ab40db8b7e17dc33f832d064642f42df867f0bee42ec00440d780a631f403987770cc200246c0800301ae036c032842b0ab216d46678d2b23b60564663442ba1ae377c2178ce681b70ef406d8ced23b904b68649057218503962038d28819336040078009007e00b400186e301ca03243bf87e7040623744208165001e002401f802d1a1610ac66b85b5025921066d08cdf0b6a279a3f3c0e5001e002401f817f02f6034c0f6817d02f604fc67840c9800603942e2800f0012005c6ed85950bee19fc06490e681cb2104371800f0012005400b8ddb000616543f3800f0012010c6ad8d5f07b200b46b580e50b6a33744f3c0df02592106371800f0012005400b8ddb000616543bf88410fcf17dc33f85bf0afa03263f380c8909b16f485647e78bee005400b83d1863613a432d83d10fcd21060f1802d001e0394673883980a2078c06f87e580e61ddc3308cd88eff003c00480430e7b36b41ec8dc28dc7003c00480030e7a00fc41c40c98c62027c319406b8222043c4cf40039bb601ac00183d30fb232146eb40b9837a010401540039bae01ac6ed817f000600b401a8033133a02e2001c00301921dfc02580631b021b8c6b1477f8192358c0288d810b6223ac371cce701be238442044f781be339a215ccf901be335a064c06b00060e5469a803f02be340a001c06b1bb605ec0018d81019200b401a80330062279c0bf80a9047234dc679859f0fb20eec23583f68193376c0bf80c90dc6035405180a109ee088c11c87e508560002371c0c9010a376c0bf8dc300a601cc3bc87e1210e13dc0548223047220743718cca89ef101c3bf40c99bb617dc00784f7109a101c04d80c90fc21dfe570899c89ef0104021800f010a13ec27884e909ee088c04c80c90fc2421c40e8d3b1a6e03a437140c981921de43bf40c982fe05ec0298051009a357c672825d01912136020803f008602140bd80a701aa31d43bc807300a601440278d011abe34840b2884d1b2d31d66ed908718ea33f46528d370cce161c0e68635053e16746dd4c75a10e1f842c2839f0dc6340469c86e582220732371c585071605cc02985af00e6435c3bb90c70786338437186e518ee06e43b1442b8ed22072001c06b0006360406a80df1b8610ac6ef47ad801e414a215c5af1bb619bc215899d21f6029c01680430082088c69b8587233110ae2d78053010a05cc0bd80351d96161441488270fc2431c86483c10786101c216842b21f646ac00790f718e9000e035817d02f61eb40df8d81000631ec6e585ab0cde31fc7658585105220bc3f09133073e01cc224804b009e348409f82e91b2e05948ac8d0098ff376c0be817f1b520e4c021802b1986012c8db4c7b810a376c0b9817f00a616bc86b80730ef21ddc89987e1210e431c41783c318fe31ec6848ce11b6e336c20d881d1a53088c0544ce18a5a161467090c89a1331ec296808502e6010c0208db71a9a16148d28ce187fa46a263fcddb0cde3b2c63f8ccb008601046524ccb933a05fc05cc0a904720002001c1bf1bb605f40bf802d000600d40198cdb198602e4665806100560e4c6d64cc389f613c427484f702fe34ec6618da899b705fc6db8cc31a99332e0bf8ce11986336a3d6c7ad1b01330e20d8caf847202a23d6cd6300d61eb46ef49e79582106c1fa47ad80a2376c0bf866f1ea6218464487ad0b0a) (ReplayFast.packedGroup 6 0x3fc531c69d0529065e0cb81ad0346286a0cbca63032e2aea8e0c5330c7e485a8dcc30924dd34c62a08d308e2b0d5438a4a81821a2a02827c59121851f0e82787c2a36f084c19b87608f870cec37c47978b42083a150c7970f860a828dad0510bee452a8d8c34d066146be0ea8240a35708f42fb85a10c6146a6010801b019946961b19122a3430bf416c424b86a6092a34cc6990d6d464e34f84430529464614882f4a31707b41b2904ca30b1114350510d86aa1c54361812b221945de13d886ca12342445e5516f8dd60a4c198515d8042004c051515b8042028a8acc6a50a16044491f4c358a5e14cc61a515786ba495238ac52f0e292a060888a80a2a30cec640409f83a6027c120514f8c7e2d6a8a5c5610cb9439e09590e6a27b0d84891c3450709446e2f6868e9ac70da46b150ff8b8615f23f3c3610fcd43ee21f843d052901fe12c807ea1db0c1c1c3502383da0d8481150e786aa1b0c8868878a1c30bf45e550df8e923512658c59d1961022e0458858a1bb0a3c19850d98b36090286bc355243d435607f8294a18b165c35b50bd86be0e0285dc023002a028a85cc041007e0afa856c7411a8942a65e58c6921231b0c62a508f86be1f9a65dc6571975422e2f6820ea0f3003c08d5075808e0afa835c43d09f90186132826100c243da832c019001e029282bc025002e0282829c34b0d661474384503787a631d21e2c3c507ed40862cd859705892b46095812715a140762b9856b0db140662ce86329ec307040df82608e2b1b0c38a4d3d8dda34f2750c56b0c6504de09b8131005533b63758cec9d1700fc02082c4998f331c5f54e3b86861e9a6fec00f019901fe03f91b49be71a5482386b49a770dbc09d8d3a9a0710ec23e8479098e1f62652c44309f91fd62b186b48f6b14bc3618879097210e409592568f630afc2d282c289bb0a24652440f9a060cc2116c22d0f621ed426e87f5081d379e02f813e9bc71714838448f886e136c247425586b2190412a4ddf86c206426ebc3612039374e1a98359179d372e2a1883a9b5316fc6d445e18bc21a226e1c533241d36ee2b785750cb536de00b8029023536c61eb8e64809b013411e4dad831e017c0c84da98b821c926b5c3270479212e4258d6a9b43170436a4d97888e13f2620c64318810aae15583309b27111c94d4d818f960b6a6bbc361203d35ce29787128eeb12e43ba4d6f981a13046254d6b82561b0c16d4d67843608fa663ccc718cd34a62a1836f1a51358e36887249abf0d2c9174d5b8c4a42a26abc629047d354e29992149a9b070c6844d458caa02aa6a0c4e12495344e376821b0661135e0be828b09ad031e0638d129a771b4417b4d39893e133269bc19100f2339269ac6b50585022e04587f324c1336e28d8cda9a6304e40c74d2b8bee08fa694c85500c245da692c56121bd348619383190581344e062802a9787063c41e814495672f0c0948ab29a170a343504d09851600aa656c6cf1959340e200840304411ff61fa87fd07ed340627484fb0aba109267ec04307f133c60e8820a99db0a3419843f187260e541f84ceb8aca158436c4ccf8692333a673c06510a933960c7819100be0332670c0430775337e01081448cc7198c0e64cdd8d3615f266dc3a3083d336603f822099af1dec6f680aa999f08fc665c2a50661331e39b8c609987150c1b78724997719642be4cad8d9215f2652c36706613216279841e990318249394c7f83b2083a63dc289231531e610b823e8ca7193c329857c8b0316c42c0458987ba1622389c3590e2513de03484f68533067414c46498b0619224e6c26f139903960728dd684cf0cec1334c77818203c246ec349245510a601e842885c303fc170417980aa455a03bc17900ed17d60bc85f48a6f14dc46e487986aa21e263ac03d23491bd602e91dc8d23019c348458f8a161bd21c1c347070500ee01d858e95f7146492049e7808e45ba4e7c39520c911361b090ae861b168418642af855e1132216c5a3085926fe1ca8d3493470d1c93a499d80d24082475c0492245238684487d9047923761ad871090f314bc901484d8a760da4390484183e2194c82648398e92318a40fc321062a08fa3f3c74f20bd1f9629e87530aa51dfe1b28e3a8ef7150c1b787208dc70c9c18b85b583a208fa2acc26104ca01e4912419386de064a186c0410472078216ec411082e13f216dc2dd061a0b6a27bc5d120ce15040fec1fd031d10ce296843908661232226c0fb238110be028915c885b011c8c2442b825204ac55a40b982fa05fc05c43d18bee172432d439d8b3a0e7214cc1950342269a13ed1512101094602f80d28007000c64c40d78b26035a0b9c25310f103262c9803d019104b604e863081cb370c1eb8dac81b7017442640d7807a04b2064c58f053e464a047c03d0b26430a026c6290145000e6ed832d02fa0c8c0bf80030192360402683d301ae03940df85c5011e377c39e83930fb200ac63e806104ca03b406d825119cd023e1e9808e81cb376c001804d07a633ac02680d715f6358c6c08ddf049e376c02680d71bbe0cb4191826107a6000c39e87d905a6002463e80db01da017c67840db82f6033c4e78ce7085e370a06bc04d07a6000c8d3807582a63492026c0d71b8601d406480031bb605ec1ca8d351a8209f4026905301aa039406d8ac107da)))) (q (q (q (ReplayFast.packedGroup 6 0x6f42cd8b4f05e623dc16686ed0dd637242be8dc5059e0f6424c80db06560c9417a8db3178a1ba44ca86e7131e261c3948da11af1036e19783250dd236446ba89370bda26d41308dff049e036c480863f11f5126616783d90dd61ba436986d50902127c165849902e235a224cd13f21d10b3e37586e91aba16f41678dbf0da61b54240849f0596324436d8499106d0b3e1678d5c85e70bcc47b82cd037a328c2cd8bc91b922f1a5e4cc8719160cbc192832b0b8216fc17a8ca904c24bac6534bc7969e325464386ed0dd61ba42be8bc719522f24648849f0da52f262de805d0dd61ba436991710da92f1e64382cf864a0cac35f82cf05ea24425a7c6ed0dd60e5487f490d8b86083247bc8f71b2a372437482f31b3e178c2e085bf1af636946d18da11b4e19c469f48f7841a32344868d9907b2356419783250dd206f42cd8d7b11ee178c2f285bf04c2368c12780db16972d3c31f8b4a91ef35ec6ac86ed065e1bac19286e90afa2f1c1308da3049e23dc06d4bc7936a2f162f68936936b1ba46dd48f7920223dc31f85ed130d243637686eb037a0e541798d9f0b3643fa179c5d304190b4623486b4859b0cac19282f3065e13bc27a820d167224342f185bf0b86098425982d11b4a35d46c88d2f1bfe0b3497442d1864a0cac17989b505a21226197832504c235fc6b092eb1b990b46197832504c21ba45e38d151ada0b442448b3d179219045e24bc7859e2f1c6968b3d049e34625e3c2cf09122f1a4dac32f064a098419582f31af6356468d8d991b460b5c24489b497ab0b3c5ea4cab9b820f646554bd58dce1ba45da8bd3121f1cb45ea490d837a0cac19282f3041a166c59c86ed0dd637242be820d072a0cac19282f3121a243c4988dc71db732a46e783d91b7d371e48882cf05ae346a498cc871ac20f646ae490d872a0cac19282f3063a0f4c2f689311b420e046e38d791aaa34546ba837705a224326e3cde91b670b3c4884da1863a0c9437386e9193f0dfc3ab49319ab2346c6cc87ed1b49243e27784f5072a12cc195832505e61ba44878931127a1b0c6d28d75059a34ba648cc91193e371c1ec8db29923368464883dd1b5536861ea83e319292ce637586e91b4126d61278b38832f3b6c0cb89b513ca06644d34d099a1246de8db8ad4a5df127471052ed96562ddc1348bf0a5d70b3c974c24f16794b9e6e283d71b5d160e2c18de4a5cb172433252e38ac21b4a970c5c70cc9372637686eb037a0e4c2d3857c8bbb177433380d081b7093c06d4db59b9236d41ec8ca2a5bf16142c18dbca5930d1c9645029844e430a505c0190809129e86184a7050527e62d1902883fb0ba40fe49f593f2282c30789f493f3183430589f8a5bb16fc2e5820aa5b7063c56052d98a7a4b5e1b0818e839f164c0e752d59cea3fd41ee8fe290630174644402f805e20c2969c05100e543a62de90e8a5a347f432f4e458a36109a721ce4307aa391260fce390de238da58dcb1b0c1e307a0e7c1cf07414b3e000900905363eca83cc01b20f14b3604e8240a59713ac2a84d3186c234c2964c7510e0940a628a84c52051439e14390e6a58f18943a08700a58b0d1c3a78d5aa30b170c1e448058b1e1a944025023860e408a61ac5291869354e1ac8d5285270a4c8c252c3865a000c301831b04853d8601980009ebf1ca47af45599ec21562123c05f048d4b061d59173005545be0be916ea57f12741e752bba57602a295ec1ab143d4aee010811aa5730c5417b52b78032003c05452b59f0e391c1ec8f8aa567168c1dd43cf80ce0f3a73bc019001e0282733c043076d332e20d8cca936726cc7574e5d9f7e39747338e76a56313cc2728478a55f0d2c38452ad863e0c5416052ab8042004c05252a981fa046a951c1bd25454a9e831820ca48315149205173887e45ca952c1ab10e13f961f28fc289bb05ec26e47d3849e1f4a7e8c3990af215bc36a84b29f7f3efc7e883d91fc94a8e0e0823e9ccf0f5c7334fbf87be0f947df529d8c06000a93ac227044a3a4a8a2c59d228a18e23e9c5b70fa549ce2cc83b883af075c02382c4a4df1b0c5f25255a3760b02925c35d06be418a920c2990a8a440c0d5899aa47f0d2c94a87089b2f0a2c195828d1b2d48be0748e68a457173c71a81fca42306f490850b9a17202a2912c09b005545ce1459172a42f15a42bb8638838b15840e24465828604120d2c19b034a299a22dc46508b5485618f8104a42306fc103520f815203ca906cfd71fd60f7c7344f8186924832684c1a1036e06ac5094ce18b3e0eca665c59f19c12a7e18f8315058d26c61b486c923210ac61588cca934315140db90ab03562682137c26f1361130e1938319058d12fe25f84c318092a5e81d8d09066126ce06f8e6893632a6c54f826b136526be2b685610d6909be4d88a9704de26ba4d8c26904ea26c276dd105034206dc4d94d359c8239240b28eda8f630b0c34a87b11a693b5e25d84bf189139067c08e4102ce3b5a66fc01919bd480e2bc85670d751ece93387b30e2546de0ca8a88a0831c4c8208c8095a30a1c8db4ab395a22aca32cc6590db147862d286b6a3bb0edc23d51db860e0c2414a51d78b42078220fc8eb03c2168420f50c185de0cc255dc2ed06150bbe1778aba9c07430470180e71c8d37f60088dfca38f004400780ca99bb20ec66e84fc9577) (ReplayFast.packedGroup 6 0x116c4724c8da5ce36d25ffc02f065e0c7411f49d19fe63f5c7b787ed1e650e061848380923715d42b7891b0cb5260e28f863292370fc44c0887507e226048bc891b12df06d4952491b8aea15bc48d4963924a1cec4c3495f86c61d1482f494b82ca3b0a4a3c65f128b030c8bc45079196066c45545018a0e1404451491f87be396a442c1af1109230e0bd891e8a57149c29588c292870e4c1cc851b08f924f61b48543031e1dec1768386927306ac458489b8a0e140c44d493387fa47b248fc6e91b9524761a686270e05235e28f88d691d30c241c343038606461a243c029003e0bb424348e58a3a11f2371c6e311b923164998891096a145428e851b09ce13a41cb845d115315d42b38017004a247c46288a90302239405486391d3606ac4c1860f11d122a645488b5123a22344e88814918b247c2ba8567118a22d448e8639111a183c78548c591ca06ac462491f928a06ac44d491d8016239489e891d11512246448893291cb002c0d581a9227a247a448c8910052005c08d8efe918b23a400b8025128a02a40488e86912315d42b38017004a231444881811272114447281ab12c6146428b863912de250c0548e26927322440c080170726009474880a90a2e06ac49c48918aea159c1c988a3111a11440b081111f4e22441848895036e22a428c8517116a18e444d860f1fa9231646288b0923b06dc44a48c5821e228c0d48195123a44f44624939821e258a499cdeb126620ea453c8a702522222499c17b0aa6002a494c1b71249249e1a188909237030c32f4901a14e151a47cc9950e5a263a46bc39707264a2a1f8c3f10aaa1d4c49281a9116106b644181ad116122f646b88bd0352222246bc19f124922e639b8924910f24a449985750ace0e5c1cc89390c6218246ed882309fa235c49e41a38a321b9c1cb8399110d05ce012801f019605cc4af88c30c82068c47c9229123505ce31f864302e6444c480489f804a007c06588b9113e2224493887092633a0c44143f1872a0e4c1f9893107e1249e31f80b11d65235e3948dfa910f05ec5ff4173910e249c1cb839902e6068c27e853d11ad23b6394899491c7252c4c345fb8bf6251c30788ec8bf7182430588e287e317ec1f84c8986c2470a60ac35f219d300e2c6902897ff14f427e400b90ea002a3d3c3450f4d2f567c483d91f192f267df83dd07ce0f8c7e04bc587aa0f6c72f45fb8bf62f120e7c03d039d2f1e43e88850c1621da5e2ce69072a0e4c7e189e587b23f5a4e8c527113d252e304894a936b0dac0c849b38a2e4a621f8c3f1126d269e2a4854b09f924c62b785670bdd17ee2fd8395072624c24d0c3e51b6124c672d88fb87aa39922fdc3e30bf5102e289840b19a923de41f867a91930e541c990e490c3152c2a4883a90471ba429d883a8bf70e541c983dd1f7912662c283e50932208a132c5f70bf60992423c5610ad618d22ecc5870bb103764d98ea501ba3922417c33f0c16141437b482b84520b32413c5150a9d205e4e888c88dab17dc8a586308bbb00f41cf45db8a324b222ebcdcd1bfe120c6f745839afe36442418d848b030144166449990de4b4a244c6ed0b7e1ba432d43d1890635d2175c6eb0dd2173c17586d485e713bc19292da859f0b3c321864b18290b3e601864117fd0b0e64e83d91b5d0ade0af8d04853b32741ee8dd484d3440c9208cf481f342ac4d089e50352269a06dcc9d07be3712017cc9d02d600bc0ff8d9c80631bac3748030805f00bc6b2403b861a03ca017c02f193900c62e6849b0da500be06d82c3005e1984413803107be0adc1618583224900c60178661104e0b0c2d880db056e00ec6e485831b0637142e480311bc100ee06d82b7005e198441382c325be00ec1f28dae807716c42ec866700a21ba46c18dc510c20b3c6f083d11bb900c633785d6805f0144161802f07a60f7c6c18f4b1ea637846e291d119d100be06d86eb0dce0bcc06d82c304d200ec07c882f22660a7402880db058609a401d882f226600bc41390c71ea63d2c2d881eb059610bc1248db919c632fc03c8489108e347c02f84991b5643a46a1848101aa424c039803119fd126637686e925c912266dc86ed0dd24b846df40f9a5be472a01dc5b11afa161415b8d8f0bb6161441487e1104600ec2248cfb008a0ad408f80f902a6346215bc6eb0dce0bca134cd8300a23d4c6f082c31b9210bc124805101b61bac37385c7093200bc6f48269059e192415b8489061a478466944898dd61b9c8f08df8856f169c37686e7056e07446fc8cd3083618e2134c2c301b616c402881eb1e9637242e38489085e09246f4884705961ba4413882b218e1f0487484810d8603442c081d106122cbc1348bf88b03036c47582231a4e33a42778325102e160406a8d371c051606333828306e60c2a24cc6e9226620bc2ee44899b9217246e242f3856e4782167c6750b010a7601a829c859b19ac64442c381b608146ec429d81d24b4a06dc20d05e623dc18e83250656036c2f185c10bca16fc17a829d1b420e045dc82ff17b10a76195832505ea06f42cd8b4f059a46b414e84891b9d0a76195832505ea0c741ee8da1070237ac16782d308d20b0c24c8bd51aaa33dc14e8d70893336446878e01053b0ddc14e8b88859f37c45ea8d68859b0cac19282f5063a24c476d8da107022f546558dd081b7)) (q (ReplayFast.packedGroup 6 0xa448a81a9112d005e1ca8393105d002e0058017004a03cc00f88d7244602a200fc0290ace15e445e853d0aa6145435a88912011002e00b8025001614ec0d688d72446483a005c0f10016007c01285530a3206b494180ab01a5175646481810baa0fc4014854b0f2a1d5c37c88228f2b00a40d1c1a3117917561f880290baa22f2389c4e709de154a37cc02902f622f22fdc3690e45175600580ab0ace15e4265853d03461ad465581ad805206b22bac341030514ae2a18396890f14a4389439986be41321cbc74518c5072e1708330805300a40c0c939130105ce11582251f2504be293881481b300bc00082271b0500a62ba856707e203643a987510a96152401486331366072c6ed8ddd107500a6097834500160e541f880d90a92152c3a98c650052007c1c9802502e6180c001883b064a36841cb92d919ca413410182e9028a13246468181112d0e5e005898710e6227a0b9c52b1366351c0a4883a825f0d141f880d90a92152c3a887530aea159c295809d0c620524430817b064604bc1bf4149865e3242097c00b072a0fc406c854918ca00a400f812f060e121a097c3f101b2002c2a487530ea2152c295809d18ca04bc1838804825f15bc2bc86d30aea159c31888e32001036600f8025025e0364914913d0a0d036606c85190ace002c28b8c650aea18e434588170bf504be06c8517004a005c05185190a2a159c2bc86b500160fc42708c65025e007c0129229019a24c2097c00b0aea159c31c868b102e072c462901081b30fc42a98539001605cc2ed81a318ca15bc2b38029003e15e436983970292201437c83870732036426585ef0baa486c09746f982e6068c00f8017004a423c962922301a602a474180f1197917567fd866d20090e5e0b9835d10ad05ce0b987e5072e03c44398871033a22221cbc00b02e61f942ba85670052007c00b8397072600940699229240a1a2c31c83330686180c21081190baa021443a88b112d614340c1879510ba263c28686f90d4a242243ac875114604444934875821e25aa439c195034e21ca39ec39507261cf464c482f858637120c0c1a710f505ce0058c65102e20bc2ba85670052007c00b80250aa613bc29c853d028205cc31888750152072c74d8f0b1e8a060445348758ade15e4369834524520e141ae8805025d05ce06c800b102e15d42b38397072626cc2108633013a220c0b99006902f205c4c3482f8052005c4748118902f23b44c7412f803e15bc838802501a6002c1ca90131fd23d2475d812f1ef9201648889950d8625d22c2c50b0872044440241ad91f22492005c1ad127226042c2800b11ae26cc34085170ade15d430180031046199490283430052005c08c85d50aa614e41f888c9099d17562b385790d6e250a2c2c00b127226040d687530aea15bc2c29229234a19922c2c017004a02a40798cbe890f04fc7e841ad924a06b424388bd127226042ba856f23fa1992295c01f001220ec18e832f005e08f2243c00b127226043a384870a560de41ba8f9a8a573ecc1bd8f7e890f14ec1f888bd06de1dec243818e8a0f034c07845019f9e3f8c1ec8e7486070d0c1814427868a482c89143998612480a129c585007a1752072c0c31369038e072882281b322ac0ca88ca8017002c45e8dbb1186038c06c800b04a6246c2ba856f002e00941cc92d10a2a068c28b80a31b6e072c7498ef7030222521ccc36f0a86063c461817b0dd212d41cb898119c6258c22e83990a3622a2071c0d90016094c6dd891b0e32038c2a589291301038e37488c31076376c94c81cb0e86205a06ccdbb04a615d42b3863301b2230c00588170c0636ec0018ca281b315d42b389830c69002e6dd800b06c6417c07184271302140406c894704a6246c25a8ce90a0e14ac2a3881b131e409441788f0884f002c07182530aea159c0148017004a046c213863310ee145c054887490ef15d46dd853b0dd233da213c5750ade486c32f40d99b76094c071800b01b20d1c8c140d98aea159c31990570dd200a400b83970726046c4b789810a7621dc06c883b084e072c6ed40d98aea159c3199057003e009428b81cb1d263bdc06581811d6203644384877802e00a408d85750ace18cc461851710eb072c7498ef7030222c22fdc5750ace18cc28b81cb2005002e0058dbb0e9625bc4c0400b928e36ec3a5800a81c736ec07187270e961d142fd8947001517ee12985750ace18cc4c0863d20ae33fc0e585fb115606bc43e45fb8bf621dc0d7888c8bf7226c2fd833f204e09e444145fb910a22d20e5c5fb131223cc306894e81c721d46dd86e91236038c1cc851d253a49e2071c87504a636ec48d85750ade159c1ca83930c6633ec82b8cff12de260428a84cb110e208c2f78cb51bb6072c0718bc699ff0e5c1c98e4499f7251c67d8515001533ee43a8dbb0dd215d467bc56f1076197c67ac31b240921d66dd853b1302150c43a4ce999d2262439a898699c734e43bd425384a6251c671800a928f36ec2ba856f128d33a639a898e99c7094c6dd85750ade48cc32f91fd117922e645c898e84a7094c458489590e206cc44a425384a6009400b80a3197f380c4414cab918a4022651c5191045094e4418dbb035e260428b8823063648241294c91805e08fa471c8e3131d23961ca83931f9e3f8c1eb8ffc87330e5c1c9839908ba) (ReplayFast.packedGroup 6 0x6be4568015004621fc90781950356233442e897c81971a944b34089811225f40d788ac8113005401180d50142032c04480e71d25032e06a85770ad200740118633242e145c3f280cb1d05022600a802301aa02840448e8e912f07040e1834525464a74198489586c20d1c81d489182c2381a447c88f02c605b40b78e0e911f223c72a81611c29223e0b5815f1dc92236446888f02a6057c761488f911a38540a58e2a911b058c0b681571c0d01361a28015038206f4011804d2545222608688a0910f1b0c30a4885821e044444748839c263bc41ec8eec90fb236c086888a811322b404488ee8c2b0a1c8d046018c2a21f439184e109da203c18c860090fb0c54190880f09ca180243dc5ad21392056366881490ef170c78948759f8627444f28e688ab327d44e089c70c12272a197cbc91cba23ec5e28e58829300bc1978149047a1a042ac48738032003c051487186c2215a430c6df0a161e0a42ec53d0ca520ee1b590ae906f0dac061818a905f165c82d412182421c82414c0bb0015208e36686c705a1208696c86f90899060610b906904be40e40c0823c902f14ec3a583630e41205629f871c900b0d2c38247958a76146439081210e4507ae01980511b3607aa3c2c231046e0cc239ec5bd106e434c96947078a76034237cc079007e002a090c5c7101e17dc09046d580c60f2a1adc35b0e52487a357c6e906de20f2329c5170aa519260218ccb0776168c384407d8bf201f4202400b801640aa30bc00b1a61177600592c08bb3002c91f45d7801635322eac00b152d04de00581368b5f002c65d40c78016031a2d6c00b195916ae005925c8ab3002c2ac457d8016496a2bcc00b0ca504e600581388adf002c94b45678016185a244c00b252910be005924e848f002c12343d1801643ca179c00b0d5d0bae00587068243002c09042d1801615f2015c00b00550b0e840856b080907c641089e3034e2962018c2c30ba600c40f842cf859e0b44577860915e90b46307860b17250b3e5cb8af90c1a2eba161cdd90dce37ac018831d064a1ba416185e9193d0b0e005802f0dda1bac908857d0b8a081a14ec027023108ae2ca829c845300bc1148d33197208ac6c3429d8d0a18ca0f8c02f041d036e37586e70b460b42018cd83053a00c46f5802f059e0bac0f880011bb2036c1618829210e20740198c9c858737746e286750b5e17620f8c2eb05861bb4373859f0fb218cc31c86811bb2002c1798667005e1bac37480db11be2c2c5828617041616a40f885d915ca20a43259087237a3342179c02f00010bae01780d90fb200041128cc4859f00c416740d981b23772167d073059d0b3607889c8845300bc16682291a950b36113822519990b0e017832f063a08f43ec8148853b00c46ec82c31bd600bc37686e7000236bc2c982eb1bc216ac33782f3059a3b2c1298829080e18e42ce829d1bc90b361668dae85e700bc0008daf007a088c40e908710520b3476542eb9b5e00bc00086ed0dce1ba43408c9d07ca0bcc1118637236a406420382491bca31d43ee87e10cc220a421782ea85e70f94340802f000200f437686e70dd2035c40e84070f36421c36a86310cc220a4124859d085e3794175c64905d50b3e017820a858736bc6ee82cf058616b42d882eb9bd20bac6b242cf80623762161c2c3059b0f9464e42c3805e000433a858b007a089c8cc429d8ace305a018c203006108a61148cb2806337ac376832f064a1ba414e80310b864744341825f0cb900c6018802f065e0c74277832509ce1b9c374857904c208fc6c18de1005e00046b28ddd044e093c3358aeb11b20b0a018c32f064a00c44278261059a34640a98c8a859b0cac192884f05f20b3468a8153190d0b3616782cd02a632a2167c84f1a4d0b361668153194d0b3616b92e8858717a45a742b7844e0b3214ecdeb053a002c6e2802f0dda0cbc375831d064a1ba416786830d0a178c2f48261047e15f464e82b7125624ec46f88f50c9617546c642b785860b4c15b42cf9b8a122416782c305a60adc64e42cf865e0c9413086e9059e378214ecdeb0dda1ba42b78deb05e6371437486e709ce13bc19785790bae0c9413084f5095a0bec14e8757059e160c183830907a1175e017832f063a08fc27a84ef095a36346538def0bae17541ee8b068b07160c2ee8b6d0c7e2dc22eec64b0c86316a2c1cc3b16b2190461b43d18dd2160c1df85dd049e0f446b445dd96c22cd48738b30859f0b3c5a58b48853b002c27a84ef095a1bb437586e90bc617a414e857d125a24ec49588f50c96175a2eac02f1a9e089c6fb45798d0a153c3aa456f8d062342179c4ef09ea2ce42b782ed095e0bcc691815319290bce005856f16720bb42e086ed0dd60bcc18382c3223a1664262857d002a0ee22b7c6eb0dd217043694567807a1f8484385dd0d4a07321f8c43b098a11d21cac00b048608fc03c907c857f0c9c18c82be87271b9c3748756835b002c04b9224834742fc707814b1c49060600585a10f0902e600580b90011038e00991348053002c4d88cba8017002c441802903662492012c36b23ed007e2a080e4802f14ec38e400b8baa24dc49c89810052068c0058029002e22e44c34017801615bc2ea85670bde24e44c088e507e200a41ca83930a96038c3ab400b830217541f8800b003e005c39e8860803f))) (q (q (ReplayFast.packedGroup 6 0x18cc393889711ef23fc4ad864b06b2370a44bc8af1246229c43892d902461244461889711eb14cc4ac4897915e0d0449186330ea61c9c453853d0992494c43886b911a61244445c6e102ea0e441c787d5112e214444548d38a2614344b648c38dc205d41c8838d131a25644b985130a66201e3c088090919124649188a725b2048c4578391071a234c46189930e96205c2aa86330d7e12d44b988f3100e1242461c8af11a6144c36f88a70a7a248c35c92d9024605d41c8838d12e2254c3a588170aaa18cc35f84b512c2124429688c291a7248c4538871115e234c4cc48f38a2620961c583911049234e40b86bf0e96032c29d882307160e441c688d325b249b435c8555024613fc4b684b5099225e4478c491021e2024477c80308a923b60d388ae91871e04404489d8a660e341c7863f0861201e403880088170e2c1c7895b12ba24fc4ab87290c12102c44e48a79046233a44cc63f1b85222e4458c8112c9225e4a088990682222e36f8391071e142c3ea8851130a32044a4487f8a26143c44c487b8c123352414c6090815209608784549047065445741778a6205dc3c086df032a22ca351c6a30bb5208616b81ea8fd708bc1584795842e0c5c147823f207201040154781871e0e443c146f985fa0bfc5c446178a321c220b9d27502e517765d38c4b0d4a319a2ecc03f22b6046a2d7c53d026e063a090c363068e147c09045ad8b5a304439a8c1a8b5b1cbc3948c0e8b5723dc42c4181849a01540f34015802a06022bec0151185048600a81208af700544534579802a20a22b7c0150df115a600a887a8acf0054411455b802a1e52283c01510410e5600a8394835b00540d64029802a00a2005c0150015129e00a8616891300542ee442f802a176220ec01519b904de00a813685e700542d740c7802a031a175c0150b590b4600a85aa853b00542be4247802a15e209cc0150271070e00a856e838300542b341bf802a12220dec015085d052600a8246825b005441240d7802a0bca065c01505d5022600a82d080570054015405980b21e02026c55b0e09009e1ac902c804717b4105401d82a63c6a00ac1c310fe15a400a81c1003a009c2bd81bd0046248404487eb068a0134111823f21761074203841b24220c1c18484a702321adc1e980cb08f611f468184cb09d6051496b8268819715a42bd86b7002a009c08c81bd053a032c76680d71ddd008e43f892101120d140968149049206fc00e80230a0d06fe0df81bd112e02241b0888b068a44f45ff812d0d0a082a474c515099d239e29e91288fd707040de87eb011123963058505204d0956109825491c71454265854c912b0db444a443b8876131425848df816a27ea46dc36b114107560ea8c7891b3147c38448d78d1a17dc34748d1899244ba0eec1dd0bad1a662e5825d0c890aa61548698873b1bec1ce48cd851e49ea31ac5730c6909fe601822704fd232e2cb85950e0123262358cca918b004c007814485bf0ba416f8104918705f421792c283030d9410b825f03f21b9c1a68181085e05f486e4181869a1b9c1b28217258642640c048bd9dca053472a417382e63a323c2c02f0f091abe2a186ae91770f8c47d48b985fa439a243c72f090d18063a08600916b0d1485e43f18a2a0fc2458c597224101f620a807c915b36b45e148ab8a663d7a454c3291b2d1e5e2ca8796856300bc15848a78a7e208c390439785221a82090c74502420e5a451c7411ab520a68a9882922f11e563a18794913f0d34317921c8293005401388fd240a0d7c0a4889e91431b9c8d8457786da0cc2096c5770ad207040de823d025a4a8a0e1c1c3112f21fc490488b912e02220e1c88b0385227e1af889691370ae418548958a761c8a445c17b0dce2252444c0b50c863aca442c7470ef51ede10986430f6e1daa43fc1a9115921f629e818e904f145c88348118a764a1a37bccc30ead18ce26485548b63209c28a92008ae30a1c8ac44c78a3e4b1a253c5710ad206fc0de85ef04150a7644288891205094e24f84d0811302241b081c3919a065445641af88b21b02044c08911de036480f80890dce094c48586e9132e15a42bd86b711de0c741c281af0eaa199c0e180cb0e4e00c41bf82fb09f2139c27a92172166106c23a84c7060e25dc873891284a70224373901f0ad215ec35b88ef063a0e1437481af0eaa199c0e180cb12fa1c9c01884f909ce13d419f8505132214a41298603242e1bdc859841b10b611d440884b50a8d094e04480d911dd070e393803107a61b9c2bb81bf037a35446b88d8f044a089c6698df9242e08ac203841b1bea36f42d88252835f022418e838511de15a404486e70aee1d4c31980d8811302241a381af06120dfa0d7c0890382070c1a383310006180c4d1817b035e222c47388ba835f0d1c1bf81af037a000c00e817b004e0c1c09f829d044e33cc0a58d10853b33e40a58d16835f005414e4089811206bc43f83430ad20054013857b037a43c435b84a711de21f476782271dc121f643e822702be38e243ec15f1ca1129e1b981bd1136129c43e81bd113e057c71b489f844e057c72644a79d9a3b7c70d858d0cee089c0748033094d226e378898a90ff0e140d7c1c1038621fc198887f06fe05ec00a801d004e0c1c878813f1905032e4c580cb120d0226001903b011206bc43fc37d2421) (ReplayFast.packedGroup 6 0xd148ab49518d964642470d08911c208fa410c5bb1041126601a8498928319344a0494f9cea250e79f814d1dfd242e6218b770c9631ba395c72b128502c64858b5d01622a924a6c527244d25262f48088928f1674163494383562a424a0c3630af5154610d8d2a83f307e42a880b9066124fe10b83452226305434081ff047d23be10b834511dd1bf637e861b23dd24ee02f906e9273180c6a34551852207ec2a8493782b23cca270c59521b112562708494926b14fc6b149318aca411a497cea91efe037c729492da3b20832495c6cb01110e5e2208396895f38d4257492983a20afa493c3ed254d23ce83988f2924b19ac7f7490d87e60fdc02185eb0775233609a88cc91e7243447943978d960e5a479c20d11e6081a491c3d10729248610592dd20e1246e89b88731235247e1f1842891df1f14477823e922b02bc48a44f5866213d453184b09237456c09f49199a6a39040b881691c19245e2b090548cdf446448b8ff70cde3ffa48bc66b0cea3fe248ac0b116bd1e960be87a49227479c1204911a2de187227ac4f523260cc2485c0b3015e2b22089cb3316ca044c51d490987ce0f8472d4907920e1cec39c8c6c91ff23fc39d87330e7231c2483cbf10e6a2fda47fc8ff0e561cbc5f948ff97ea1cd45fd48fd89c6321247ac13922a9229e4538adc91e7166c2f748db842e236a478c49f22a923be02090fc8cd33ff4334900291db05f465248e588821872035c06b134a04344ee48d587ee0fcc2cc83ba8aef1ba410b857691a717f4463c08108091be646386f91769233e6f68722918f1be4463413d827a04d401548c786022dfa461c2ff17a523065c48bf70d4a2f8a316c9ff141a1a944ef461d8c5a187404448bf888212ca155c02f055522de91c89a1123e3ef2350c4410d41110e010844323dd22ce31586ba915f0a3c45041918a820dac0c8818f0266031a453cacf0d4a2ab2452cadf0e562b72449c3d106611da6105823d048216548f2457185fa15c22afc7690abd222e0da8881835626aa43fc6bf20450afe15f922d058921860e8903104821bec690482580fa13f231ac5650c69208e00d800f023d205676b8c54901b1a6c0808446901318ac30d8088900f190c91348039b0221923cad01d1bd91e0643990f681170d04289860901163202206c39b08191d8e3b18ba48ecb0e9c21147638d4a3122380c6eb21311a8e0e88792819706a4543400d819600322afc0cb0abd195606587628c8f032c3b24601916a080c1cc45e79402069c54345b98c8e1c3c2dc84308b9b0cfc47243a387461344958457986ce16bc03c90ae8aa30a743ca45318c96486228ec34d0ab512de28b87e4891b173424643b38b460eca065c8af0356032a248c5e70d1d035e28e80d70e01123683390a50917018c0c94455871a0642229c3690d921c92219c4411a15102e326860087230dbc2bc438f8ca220521c6c0bf017600aa1c5c0bf251905de32a918a819725fc0bb80cb0aa222dc22a882311fd05de065840b1149032e412840b092205dc49788c3071a2094286838b072223bc065438d821e2092065c0cb02ee102c47f855112f6319431e87f912aa0e341c784350a6a02b48bc88c6819705dc20588ff0aa225ec065897918ca18f40ba882507220e341c788610ff210c44aa41778aa210cc29884b702ee04a4412850d02ea23fc1c58391071a123440388090dbe200c4cc86a308a505de29888250a1a23fc1c8838d0196205c35f848b02ee202225bc825092212dc49a4433892224d4412855111fe12dc3c0855111fe20941c6838f089a4b6405681230866257447f8825071a4b64091850d07160e4440b86bf11e11e0646a8c65102e18f435f880d1181115622a84b50aa9115645784550f0223fa412c88b124615444b489930be31d2c28a85f09047205c35f8c650c7a2564406c391071a0e3c2968431101a122a400c10d11051e063a589928aa322bc22ac8ff02ea1b842058491126a25cc476852f032a233c96c88710246263428988068817102c262896911fe102c45392d9093e205c45785510a2212d41c58391021e1154400899302ea0e441c786e111ea1f522a8c8af02ea23fc20584c5096a14e41c58391071e154432989410a1a043c22a8801104622fc96c849f127e205c4a886e111f9154620584c512d222bc20584c511fe1d44469874b02ea12d41c8838f0f0215444cc88010dc21f54299895a8f0305d41c8838f0dbe23cc40087d511ea264a2a8c50d081612d4412440b9116248c205899309ff1d2c2aa440b9116248c20585550ea62612205c5391206222c27f89190cce1c2c4818539081614643a8855089ff13fc3c0817511021c9c39485510a3222ca27fc4ff10fe1542440c30f11011e0631f85330dc20e341c787810ff210c243fc88b10fe1d444498511122d21fe43f88b30a222532481c53924a523fe445892291fb14cc3ea480787220e3440348fb9b5217ba21dc539087523e6359903491ef0f241e58561001e0eda476c4bd12e5230e25b8972913b13244688555112f14643ab44918922222e0d488ae9103487c817889c85f3097417c449191da220424888f5115e248c4538871089a02b429e80e50922225c25a92530aaa1c9c3a988c306821ae4469888a91870e3c47b48978922229c29e892301ca113405692d9024621c4457838f1186)) (q (ReplayFast.packedGroup 6 0x9b41098dd31b16362411687b30cfa435c61e467d90c6219c4b9883f172219f45cc47b396fa294c5de8bc1066e024430687b2845b2eac5e78a8b18520cdc143851101221834116498195aa2c945b98c25130230f24d9c95f0ad11ece29987b2867b0cf43068091100e417493346cf8d9e31045ba46cf8c82453a2b4c56917d51ac625e8c0c88a7472422943b1884610941d88403005515a60d48a88871f030c07841bf8e820e3c0df414788161d042b481470d9e1ac24d8c80720ee4542219c567086526a629691cc934b14643a885529343205c3a5849f0aa9267e1368f9c933747f463288170e96171c8e4893d0db123c644288f1248526661a0852f12812646296928885830c14160440d8a120ff4206495d8a8225724c0c5351301262e3a9913c92ff0c1c85b42d186d2213439182d10d921b3c32689490d1d25be175884c83871ab40e1426384c60f224b3cce121421a3a315c34d0c56165c38449639f8a3fac1f18e6a929b0b2407842638daa098a457c21706ca22ba131c5c920e6098a4a3c913064e251a48ec8d31159064e0c9877a920304ac0948ab08ad31d0420589670ac215a2358c6c905d6070c3584819903229140888a74903304340878b8e8ad319442b447c790f204ac48045278f8e221a097c12f0a4d0e0e01f92ba825f06dc13981db025e20641c189770e4e072e89e81ca87070e0c097881b835625fc5494819870604bc3d3c1ab151a1cd454847838b2e1a3a1c1c38312ee09cc3c1888a83271b64055864d1a8a1dec1b7817b0dd21a5434e891d0662088466c81928f07076c0978727227a45e48aa893d01762314907472b8e4e448a2a3c12b0d861dd2281c64b22190e0e097830f12ee06ac3f38a66861f1cac3c1426b84d626ea097c1b7025d090e13c8b028327337c0c9412f836a0c3c28181db0a8a090c0d5897722f202b43d3812f01f229844a28525097628cc52e854710321fdc403838314c904be4bb81db04861e9c0d58a61144e29a425d812f14b91e9e4c884bb03b60c3c0e581ab1315155e0ed8be48a5718343048b2c870742b43a08a330ef602ac52e863d129a02b40c98e3512c5072e2a1836f1b5a45548bc817b0dd20d1c295838300fe072a121c273061e076c1b18999203e1e9c1a28363034206ac3748503048628044cf89a91336149425d817b0a8645546d68547028a206c07f9025066245444d687450aad090e3d381ab0a06257c4b7894522f202b454385250976151c40c881b0fee40941218a8d100e291c8a88c4493331e3c0d589ab061e1e9c1b181db12be25bc2a191551b5a04c44cbc1bd01e525be0d081ab0a0624fc50e8a210a4a12ec910896e932b1dec3cac79501550c3e0db830e92031b0c92b430f91160c3c3c1c1ab15250c3e4c88901097606ac2928503151a151c40c881b10be1fdc53e86e107fa18fc81f921f08621214187878293271e3c599499183b626324b7c96f1901263e9378bb492032404139493f83422b4a480c1ab03b624048478a87097625dc49f898a920306ac4c68a93097606ac2928503147624046a98a7c931b06ac54346278d1a1a243138758931729f4516812f152124fe061913d127e45224c4c355113126163068bf283b7076c44548a591a6229420241db92ee150407281da93072c643048b14914b087c1304855817a030401541f9805e07e23b9cbb124c62bda3b4c60914411736101868c8a63190c13685cc83b7076c293c1ab14f1076e445824312b614c44af895b0a6225dc94981db191202b43b481ab10aa2a3c52b8a7f145e0d4c29383fd0c861dca42aca7d151a28b4321873510d91da664483630a7e063c099838d252636b442a83450f4e23d4397c1d30ed114c60d58a790a621cbc0d58a3e8e5f14c4452895b1306261464480ad25261cbc0d58a31146a261e1aa91c0930b06842988aa4930706ac51c498184da084c1ab83fd0c864992298c8a512b606ac54981ab0342287c64480ad0a6225fe3978a8c914b090c4ad88a512fb1f9c4bb4979836a26aa452c95b114a322405681ab0a6225c63958a92914b068456f81a1114a25e456e81a1153a498c4b8885092f70df4198497992b625e489e897692f3256c39381ab12ee32240568531952614c453e497783424af24bac60d240d076e29f883905760d8c694818f191204cc0ed838c92e70d643708ad083b7076c2f4820a92e3217c6a98ac892df0d0419d8a10848706ac51d41df837a2024121824104360f440ef8088895f12bc2564955954218fc55449418e524102298c3590a61180634286008b9b1cd42e6426b84d603544aa42bb8e922502155c2bb0555095613682548b5f0d9c2d7458589721612443c355110d241e4838cc691ff23fc5f4496d842e1dfa4b5c3090c751ede13687b692d32ffc66748878256221a381c09901e506fe3a0840b0696259c0df84e30e06187c0e185671a15259e1a581bf0e09259610c821b0809258e75a8f79049a3e6a33ec6430cf923d604c809511e91ac61a586b10e0525860878b848cfb183433e495d8272063a4adc1b704e521b619f826d10d925664808d528cfb09b433e4773842609b43b942738356299a135c26b168609e4571426b84e609ac58049578c822f7a4aac27b139a09d457541f9842e07e249cc00312724b0a2a8c5510cc9237e4db88df13a5224e531889292a7) (ReplayFast.packedGroup 6 0x25da0d8c30724d2455a059c95f035604bc44581b1248e14c2057c0b3015e2b2a0d8c4030e9204ac2a283570ef602ac3288837111604bc0d0913d0e4245540d88711129633ac4629085102a13340f08f63201a0a7c78243578e9204ac92081a1036224fa187c0b111bd09ce3a08a868337221c4ea412b836a2204095881b0336257c3d3812b833625f409541db86c24752095c12b061d072e37086df18e504ae393819b025606c693b81db057617a446d412b825626320d2c8d309f9066e39982730e76066c0d88a8c833706dc0cd81cb034a06fc43241cb88061ce20cdc727039606940cd840b1146131c31283150f0615ea0cdc2970e4e072c923834f0ad20d5c0cd41cb8256155a0d2cbe502570694095881a834b069409584810f4e072c4bb41a5834a1cec13941a5825606940d48a8c891f0c5c95c41a597e204ae0d2812b211e04ac18787271a8a25da095c1a5025625dc09792c50e420c3a095c977034a04bc96288370976149439381ab12e2295453e8a3b0ef602ac8bc812b06a61afc31e80ad091e18520d2c1a50e671ccc13947b38eba258228fc86b17f1062e1e58e2100c6062a0d2c1a50a3d1d76086811114bd1ce63d98b888cfb0704345451f8cfa1ce40d88a1f0a3e04ba39cc67d036215a233ec1ab142604bc28f8568891f1f343e7876f1016123a0cdc19b0e711416328868c871306840688505036e20dc0d585450eba19f454a875507111d7624086d70eba190c3a090048ebb28fc45c8a308cfb06840688505035619f40d0854514d61d741c445298c5e4672282c1ab151a06862828529034206ac2018a108a5320dc282c12f0a0a23742c28977035612042a2895b12962a12282c1a1257a06ac09785290a0a030c0138a548a0b23740d585048a5322e454945058a0a12ec5498a3b0a5229f246ec1ab025e23744ad494b8e920e1c4aa91550e4202ac3bd894b0ca2426a4aac0bf01e1192e3258955154513e643084f88a3719ac7cd440f8d86103a116c51b04591f1e29787c68ad315a4533486b8902263a39ac73517d9124631084908a3f21ac28f4547896a151a219c5650865180633f8600897f12fc6b746078132181a457c17d115d0a5608182948dfb1b9c37e4929869224a2221c17d088516e629985b8809b1bac026417382e600024aac64b12a926ee078856f01e526d65f1839b17b126163078984811b023466048dda58a2a4243cc04301e514c62988a3a8e831d0454948038f6e2c7232cc6950cb1103e401887888070a5c46e421d89f6103a04bc60300060b72041c21d017a100c04b8082936704a44db49818c1249824b9d07f1e25256627191f092af17942f580889297424c1d14607842e0d24303492d80ce1232484c21d22c11b762b285610db923b64a58e2a91bb068446e48db8c421a3a325c8db0c96190c56d48db91b62b3246ec8372579236e3208ac68a5314a44ac44afa0c612ba465c92d0d19221e05a80af13f91ce655f873915b921ae1a588a290d319942df868e8e8b0d2c6ad41cb8e8a072a1d1c54306de1ba428d83a311591dce3b98b94906f20dc0d58a4a8d3f1b0c5bf42958d3e0a52432c1b717110cfe19f8af6891b12348bd8cc28a632a3453e8a2d0a622a421d1c4f30a360e8c23e48618c96255a41bc1b7035635dc53347418d86295227cc64317c1103e27c840e8a3f1d043bd851f098e035c31286950d76232c3474765817e0e340d6876490130dbc2a18dad0fa306b407947338e6606c454947cb9e9e311a3d9c739176115a639c8a9086af05ec374836f01561dec8bc856922a9061e1ab81868e431d2449e471f8a8e39a2358c31722d91a1e72b815f1dcd15a603f90c08a8f24244b142d980be425412842bf9cd648341ed8e6481d7004400780ea804b004468e401f8d62315200ad1b7002a007c2b480252279064e0c991f30e2900961a681d10612218415f809905b20a2c01242d98612357c190901e804b009408d41f78642086c2bd4025a0a61acc43088dd037a0a3440481f72499005600f856905b2423c8db821702f6009406188db128a20dc822801521a90b662b482d9174e1a1c00f856921c2151c8db83610a82063c6d68133132d151e2a3868716e62f2c6308c6918aa0a1c320910c8e2323148954687803e15a41a691568b83003c08c4547803e48c42b4452392ca13f21d8c09b01e5064e2978546828f1d040a3834b015606fc328819281af18943a0840b1146035c18a86510e3e1704343412da5220c54096433791da06b2096cd41084604b4390401f803e15a416cc7e7236d08b60d683b0804f0d9c1c583370315007e6308569003e35dc8db401fa36e15a4013921b0e4e0d1c87782fb12be039400f88370a46048c1168c6921222f2c1aa871110d61f4416c8287174d08b60138837018608b41c58337826206b40774027964a15a41a387b3236e0d844af80d1070a1c9c5d386cf18d21f2c64480ad16e61b8419b826d04260d646c48027062614cc1438bc08f971b3c36b9091186a3e7c387826d10ca2dac59d87cb110d08b6116838f236d1ece2b4867d868e455a116c9b30ad226043678361068e455c1c28727045a2bcc5878ae916522c4c57e88b91ba62c8490c80ad191108b62b4898106c20d1c1c2872722ae26cc36780d1045a28dc5ad8b7516762d44288809121ae18344349260845b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c0b581611c31221e1a28d569103354c17c486b825e21960d4850890c317b410648378b32167c34741dd86920cc42ea81dd013220da420c047077520de18b8d6a8847027421191ad2599027e04f8a809037027c8db401f813e007a367c09f0d9d005604f80148bbb027c2ee4815813e2aca405c09f1405200604f8c268fb7027c61247cf813e27ca39fc09f0e7d1e9e04f8bb68f03027c5e6475f813e301a3acc09f18a91ce604f8c568e33027c50d4701813e2f5a365c09f12091b2604f8b908d6f027c5ce46b1813e2e8a34dc09f17511a5604f8baa8caf027c4e2464f813e2c9a311c09f14e1162e04f8a488aef027c61f447b813e2f02237c09f140d0d4604f8c608667027c5cc42f9813e30f2179c09f15ad0a4604f8c6a82ef027c605413b813e304207cc09f13d903161ac91c081170fdc19783f48053022c8c581770e820d1406285bf09c21c7c12082050bde0d940f6831705ea445c01490db0276227468440c58116462c0bb8741068a25b414881d301e603e409e80c50b5d0bae532819f14390a460f6820a836706a44d5417781164b0c10b918b03da0d940d982470e0205dc11b867f041507e60fc81a90aed07e6533819f143d05de1b2808b2586085c8c581b3048e1c041a288410da205dc148903112da07b412081f90032008406280bd05d60be417983330d6205040cb86a1226218ea199c6cb1e260fda179c8d305e61b2c789868f07ea1d64197c4cb23750be64b681f9018a462c1b28841011606cc3688247017a4b0c10b8701068a40c4010824103a6046400c82eb11a607b48e8908915820cbc0cb82f30d2a1a6c365909f099d0bce14886b105e6050431d86a085e70a4435890f9233e0502175c29103da0d9410289510282445a0fcc08b0482074c8c581b3048e0a444b681ed05d6081488b80f303f10bae045824103a60d949618217231606cc1238701068a210436881770c9e40c44b688d303da1a3c3ac85af01e607e486886b1023222342a58549083907e609b90328367188c8d7413da20a03264f4819f136d022e4b680792316234c0f681f9068a0d2411d823504164b741a8808b0186030404c81bd036604f41e985eb05d61d5c82290c50192047489586b121b644c468440c99a120e542aa87db1dfe057c7318e7d183e032474042eb8182030c18e831b0cae0bcc17586b1052604d431d82f908de14ec68442f9a51e132c684413d81860c5c2f7859920860ccc09e82f88667474418e831b06661d7c38b87190d62052408084fd0a962b04441816302be39a2199cd0903d714ec2aa88e90aa506ce39389070a6242c431a85550a76195c364855312ae23a2045c35103da07e411a896d040e0d241a2808b0e4e241c2988635157645543c0408b844625b48c581f9068a0d2411d823503da082c10392dd06a2022c0d481eb036626b20f5c3330c7a2a344d5917714f1022e533914721fa00fc021831d0636234c0f6808b0bde07ac3ab847b0f66230431d85311e2111ee265847b208a1ada0f5c2cb0a76195c17982eb03d6145483541eb8f66230431d87391daa3c2470d8ecd1e1e162c2dd81ea811743f401f80430bd6474482187810f4e1f3c393808b021a220c5ec408b9706275c5c3808b17011f3e8a38635157645521a8c1f9046a07b410585e9231605dc0fc8235068a25b431e80ad03da1f3c87e804304161a0c2f691d106a2140453347a7971620045ed4501834e27a21a8c1a915260d443d3850114de486453647cfa31605dc0fc8235068a25b40f680c30132082c34185ed23a20edc3c181a9033e288450a8a230e5a14023d3c72d15211e0e5338577832a2afa1cacbf7033e06a451041f992da01e48c5821706ca0e540fc823f03aa010412380a322de21520fcc6030c46000c0fc4395a31625b40f6821706ca0e54060857d037a0a3c2bb83312086210c5ff439590e6457487e839503a6210c2ca820a8e83085c8d590388e7b1d1c858473b8022003c30380d28e730474460863b1ddd1cce26489028e3f16544214711a3fa335a375c07901511b4637586ed011118d61b691d28a13027c5444499806a0f6496987790fc21cf4296849915c21424317c43909bf0ff426f92268af7018c8bd4569877e3f7217cc36d126a1b4417c42758c1a2ada121c27504862fc22a3c71f0a8e3f944b14219813e08622abc09f1819151604f8bca8a6314c42a287370e5a31ba2a2cbf10e522fe2298cc6d18e61cc45fb427584f609d45954525813e2c9225dc09f174d121e58d860b0c122c321c4c635088d08668808a04836f027c5b941b5813e42a20d5c60b0c122bfa0d0c09f140904be04f8bea8257027c63340b398d2027e0db81ab013e299c059821912f102ce4bb8979025e02cc4aa8a8703b604cc3e840b38dde02cc095854503421d5489e8530813f06d404f435790c20d5a04fca91013e25f4533409f9522299c4d5809f135608661c78976813f2a3425d852512ee0e2451d809f150e121c43387b9191202b412a8a2c813f04bc317889f0432027c2538a86871320dc059812b11720e24527452592ee4a4c543812b01660e2453e44bb81662a4a201c09d0f8907ee546863f14f907e610b83650e02091c10b83650e0241340fd81f9053a08fa1abcb430c7e2d02057c9b9015e2a9a0cdc9150335047e07e811e8167256c44580b3128a) (q (ReplayFast.packedGroup 6 0x62c3ed45ab8b56335239ac013101113564a281b6850b25140db852f22f202b414282f90c8609b426a407f8e4e199c39a807f1329240e6bb84ba91b31d0c00b48cf8e6e30b2455cf211ca6056c7d547cb8dd214c401842bf857e48341f383dd1fb105de12a817689f31f2c50b81a9156d0d5e27c835717e92016455819f8c96067c27c8804915722ac0b781551e8122ae7da81571e49225e21680fb22e64952448c47922fa185a40ec4e32329161e70b8e1d1c12161c512881c90cf44c446883b89093146431546918d22320a420d1bb058e167c420480b833e06a450f4805900a2992175c2eb100b06a40ca8abc8f9f1f3c211432f865e42223e5c19f0f95200e480812715851f3e0d482728f97065452d47bb8ac2419a3dcc609126621ea3dbcb5d0c7e2dea3ccca8717ca06645694795a35a41d43ca44f986ae13e45a340b5816a1e640c34523865a148a3cad249076a1eec46c472f89ca45a22efc4e50bbd1b8629d8321042e086c46791d28d9f2eb40888a828c831464402452f802a04aa0e5d17901760dbc4ae88f503950c4e3938015127a241a142c7270ef601fc33389450f2901fe36f854306de1c9c391863d0dd200540bd86672162241c2848545128a44f46448175068206dc29280ad00fe09b4109835306260a141438331068612ea148c0150a5e0a44394812a8523005439a82908a5f0e3c33380150eaa199c297462f901643aa297c6cf01a2401a28fc6410f95137e26f8e431c91137e5ea83e307ba3e12211c98f0a3e2f9a12ac25506b306a453942558aae03145ec41938aaa225c2a7418b8a5a26c2062c44d017e02b4438836125b212e40c581330326234426489150a2e13fc333901f01e604740de8637018a09b446d860d0c1630b20c9c44d03164b6409980bf0fa2199c0c5844d0176129c96c8133252602fc43891fd03260d140de81cb122e41c439741cb83a609020c9c18b03260d6422680bf015a21c425c82552142420c0e580c504da4ad21acd1310315095643886670c6e062c0c991fd0cce034433740c58cce237c5978b17018a2c420e5cc01183229cc5fe8b090a660cf20c9c9a125b1062e333899b089a02b443883610972062c48a819310ba1c9c0e5924706b2108c12a8a851862200c628442388462a1a12acd7310c6219c81287b904aa2cb480f858f15ed108e62e8c390f6e2c8a0e5cc7318be314c2c2901f1765064e0e5866709be44f4393819318e6317c3e58c47152630bc629850f0a5a05d431741938c820d6429784231ae647044318c2d184240942c78b950f1e064c5df452f9872470461144df8a5e317c61c853309bd15a6306899e8317113405688710972062c42e913d0a5e317462f87290dc114be211852d09bf137c5498c2f067a2cba26fc35909be30b453c8b110e521eda26fc35923821ca4448833d1521108e6228c4714fa266460e418b889a02b443884b90e4e15a4370818b188a311c53e852f1ae60d044318941204a30743b58cd5162e180c211418b897221c422680ad0e4e1b841b0818b09bd1b8662e8a8718be30e41a0853306b2250445588990f6e308c30183fb1646145c91e45698e4e00c41b0818b089a02fc0568871097214f428a856918ba2a1c62f8c39068214cc1ac894111562264611860307f620f411645698e4e21c425c84df188a311c53e852f1ae60d044318941204a30743b59247162d137e39391fd0cce034422680ad10e212e43218569182e306453983590f6e4704584924717f912e68fe88ed25b212e448a84df0e9644c45bd8b5d16de24d45a644df897223b443891fd0cce21748fc913d0c6e137c5bc87cf0cce03445bd8b5d0e5218fc80744dfa3fa24f437044b9a3fa2d9447684b910ba44f48fe84df0f9e241451d8b5307fa142c087834115da02448fa46e198ca212440b44b989be1b7c476844d015a47f4393874b0dc22414481893f0a1612e45ab8a3f167e0ff443d8175252621444c88b70897347f4476844d015a1c9c3a586e1120a240c25c8b6f25262cf249fd1fd11da113405687270e961b84482890316d22cdc25c929316c5240e5bd898716a51b868fe8b5d104e145c476874b0e4e113405692d923fa05ec5bd84b916de4a4c4688b3d00620d5400283fb1131137e476887123fa2de225cc6e111da113405691fd0a5e21c4481843909721c9c394885d16be28f45aa863f02ea143426f44b9920610e425c87c711da21c48fe8b79167a16144c949358cce18fc0688e210ad1245629e86b8920747f45b248ed91da47f44814905a3fa2d72481c1a9147523b68fe8b4491d314e43a9865291bf2cac448cb2f0e522cb2243c487163d13b666d84ed0d71202e2b08ea08f9f182c3048ae68f5b068c85f889082d31eb4476817102d2381a3d6ce251e46059c75f465795b22b743048ac48c1f28a43058a7a88df28ac4ba8a7684d315644d187cf0cae1834405417f82f6000c30188dd02fe31f49618cf508de1eb42ac89a304d111be301874f0ea634043e786570c1e11ba3d6d2c30006180c680417f865a05fc0be88dd0f5a00ac02f80030c060c6c73b823f03a2046464148dd82fa0c6c0bd8855018200248ab803f1bce320a2aec00901720cb418d80030c0608fc2ae47c385fa0a1c35287c291b73b740af8e4a913f393c0a98f1e913b39bc0a98f38911739fc0b58fb88d0f) (ReplayFast.packedGroup 6 0x20c8fe81b106be08fc5ff81ff04c2097c46988dd01822154198906f0206082210fd1fd0c0618c400186ed04ca17e469e893b052a08264d3888c83df108426280830a921c9c10483d3006207bc8a48217068a14540d8835f233631dc078857d017a25cc198924721f6238427e88b704062292104c1ef2292085c1a2835f10ae47f40d88ac10a2a132c35c881d09de13c4198820908ee0abc2d8420987520eac15382a908f107be8fe842109962b0421084cb226206c48fe814303de087c193808301e203cc12c8263041222dc235804324762152104c74b0ea61c9c1af88570456466c89886d70412107c8f54421a26206c48fe814301061d2c36b87272336082479e81571fe50e16637921317a107be8cd81b101061d2c0f7872723fa44c40a186d704120a0679e814b1df90826898842083df07bc898835f23fa03c407980c112e600fc0d68117070a11ac265820903c2166c29b420983de03cc04183850a9203c446e8727099600c422e8415018206b41af87a506fa045c01f91310ade06c43a586d7080e1d4c8fe824901aa0dcc10482470afe0a0420f842184e60654569864f0d3e2aba140c6d7050247a41394281a002227c44582810f7e20cc7ac82270001107e80083afa00a19ac7cc438583de03c406080f3035a03f408b803f06be1454041875310ae494c2ef84ef083e1e941be83851f5e32c423a4385892a13b41d78247841e494410341ef83de03ca104d1d92086459c0f0820883df00fc054802123360462041c35f070a0c5c8fe81b1048e07bc041858f0a2e194c92f872f09d6050c21081050359163e04181b106be091c1c28319237248a442b91fd0c5e18cc2aa80f101e6050c26580bd12e618ec05483f5008217b431b85cd0b1e0b3c77b462f81060d7c1c281b103de091c18c91b9070e48a48fe80f1017a03cc0549137008218bc101908304c244e456088830b9b052c0af85cd1c5a388c1138e1e8c5f03cc07880bd015201048fe820b20e614da2f8c10d021e065455545cd945a04340ca8a9888cb0d4c57b408386be0e140d881ef048e0c5c914808323fa18cc07880f3028602f4021802b01520414275865281070d7c1c281b103de091c18b91fd10f2173404185170ca600ac92f84eb08c9173643c81b106be091c1c2831723fa0ed48fc814324760cfe42a80f085df200c4808bba848f0d7c8dc811d23f214541c28319062e0e1c914885723fa06c42f886d70cae43e42e685550aa611ac26582630cd218bc12385e90dae2b04177833f04e518be5d6904320a2125419f862e8cd3098410188b71719195e1af91b9023a11b42aa45f186be46e42f8811c8b9b0d7c8dc811d0a2a154c07885cd0aa918be33386d704e628b480089750c1d17361af91b9023a47e41c2831912e602f418b81b10dae43e41c3922910ae47f423584cb0b9a47ac32b827315820bbc31780f3092a2ae232bc35f237204740d891fd10ae195c0ca8adf0e522b7232bd1f9032a193e55a8ad311722b7a2e6c9730dae0bec2e6863d048e17a456082ef04e606545698ab5050e443456f45cd8b9a09820d8c1b10e4e43b22c7c58f0c87229c0ca85ab8d7a2a422c7cec902a6386a29bc8b71581100e76281531c310a4e08e845d23f506c60d882930e9643b2149c293036214dc8fe86bf0b1e16ac20146158aca4b8a2d5c1950a6d163e0d8853723fa47a44bf81b08a6f06c429b897f151914de0d8858f06be215c54882930d7e47f450f8a930a6e218c812833b0cce320430a8a7888072b7c2d5835f0362215c8fe8add0cce1dac66a8a9d0c06100c32b45aba3fa214442f85aa8c2b06c428b829306be07b418390ed22ae0c6493590db2086083446891668b5740fc564458f8f1e292c0d891fd0f1e0cfa2bbc863204a1f6c9318524836343b40d8830703da00541af837f063249ac10686830ea915a628c80148a03065456f4365832a229a19fc19515590bd619d833e85270c1c17a41418d420a4c0a042f586ca43bc18b81ed05e90bce0c582f289b3170c86644d58dce1f2a24cc5b71ea911ee2c981cc886b1ecc3ae8a4286a704340888a84867b2eb408686ce862706a428042f98cd2401a178c5e312910bbe7f08ffb07ae3f32148cfa51f520f64729404d8e0a203c02688b2850b043c35b4231802a0682108c9d913d6163c4f841cb869209044a3823c831721ac03fc29106c2199c2a1894522aa45e426a807f1a520bc48ab83070e4a0d1434c852f0a4a182c1368e4b02d63e0a03fc07f03160a149238524831745e405d91550e6a04da03fc50906c2407c8aa818b19860bbc35f84d522f2048c4a286e902f6072c10882f90c8601fa108c17b06c21ba48bc9155024613540c58cc30d7e407c17781cb06821b7c0ba854318c61c9c056834522ae0cc410887db10f62144118847b04960cca118c6430dbe05d406a860910f60ff442885ab10521fdc2e98435041608c473d84991ef5072e0ba901f015a00542bb88010d36190c19c81cb068a455c198878104220d4c14386150f921f343b0876f09b2201a0e5c0151002199c31b85690c9d062e26a9179015a251400a863d0316142403f85770c9e2004142833d252614b439c407f80fe072c3ed407f8cce0c4c03f41cb90da14920c5c015025644f439380150cce2514692884303960d8480f84d522f202b417c84bb0eb2))) (q (q (ReplayFast.packedGroup 6 0x19c44640b9a2ca0a3c17280b883eb0d3410581f500d20b7c0ef422f802a1d442aa40b9874e08a41058067045e02e445043a7869a08144ab861b1acd0e962a383f9018d0e6e55f873115bd0d963388e6f1f920f647ee435987e6031c25e887482bb31340878a8c829f053c0ae81591c290d1e5d6830117e10cfe737815f1df10cae723832782be3b62189ca8d03522fc217cc43f08f90bd6734815d1c510b6e00a821885a315a428c8218857f440c0d0818b10350abe1df80c6850b0a141e542a98ea6020a049c35301250a168bd85e120cd09a62a282fd0975095625f84d30c7604742ee809f1e0508ee1a5874d1ab508a61fb82bf018d084641b83b88397134400f8ff283230fd445b80c682ef0e6c063413b887226a207cc45911f9039630c864d0d1503263a3853b05a1031e063835917b1031e06489ef018e2b0460985570ea60d843f3885d13161f948dc8a73182e2ff45848515171a47fc60240c9834e29ca051c53b0145031e12a8ac081471d2c32940a189c64b2a04fc09f050a162a035ce111c0e382c3f68e1c808f03e410182e900ca04ec83881ff02ee0fe4023832b0dce0c74368859f074a0ea41d685a317fe02840c8906d027e434416392ab1d0608a403589c3139626f43528d0c8143080c0bb83f90276011c36883ad01f20ba403290710322080c0bb83f90276011c36883a5075a167c1748065027e00845ff920e808f028407c820302ee0fdc25480c705d20194023813f004244dc05183f9027641c4468925301e644c4078908d0152096c12b896902060c2a063c2e900ca011c09f906d226e028407c820302ee0fdc25483f903fe434446892530aaa44c428c908d2566246c1208e83018e0c243a9826900d618b478440c7840605dc1fb80f9008e0ba4032813f21a20284254925312363a0c064404785d2080c0bb80f902760194838804719fa0642023c0f902ee080c1fc83f70952128c17480a30142031c032813b20e212ac0ff80e523fa0fe41e988d10aaa06448988e030a3200b402381cb0ea607c618989aa8397380c31b81cb044601ac2c3816d1de5039610182e90142019409d907123fa20ec70191d90d1219bc50440c7874e145c36082dd222a04e2050c2e9040605dc1fb80a301f2128c25483f900ca04ec83880a1074e1b0407281330272031c48440e585d2019409f80f321a23a0c0d040a382f644dc4df40a185d2019405080e5226e04fc01080a281cb0684101817701f204ec174806520e2064467e8e02814303cc07c820302ee0fdc254813b05d2019483880a119fa039400a820305d20194837813f004202a410b80f123b2096c198834504761a241a8875b11fe0be20bbc20302ee41cc15f40a38342028c7014197876e27e41da4177a0e6155c07c8ac10a8205dc40e84ac82ef0ba4032813b20e22b048fe80f90a8229cc0f1812305f61afc0bb82db0f9240940d381f10aaa466c89889a50e4e08420bbc2e9177104ee07c820305d201941e285d10b9e172c15f813b0a8204cc25684e3032e05dc0d3854f0c4505de6ef881d03420e34079801502ee026404d90cc832f15042a787010352188a09dc13f020212b429c8556814303e417480a10a7e019469484af020204fa050c19705d201941b683090dd20aa489b813f0042135c15780f1027602844088afb224e380c28b86370ab23fb40b68e6c855f0ba415480f90a7e080c8ec90a309560afc1fb8ac08553065c17480f90612080c8bc91d9198612ac15f83f70a7e03940f8419781f214fc174819706c6339c27f82a901ca0862154c2e906c6339c374806520de04fc0be82a923b2095c4bd8722855303c410c419785d20c2a09dc0f1032d03e67ab820305d2078c09182fb055e0fdc15482f5064e1d7c3d3813b081e16b4881801501f10c9e17a82a904060fdc15782e900ca0c9c0bd82550aaa441c273833f089a0d841be814505c241ec8d4433f8a7a199c0c9432784060fdc1578ac085eb0aa410183f7055e155c560825509fe07c2154c2e904060fdc15781e30246155c2aa82fb05510abe10182be85531c9c609855718122ee43a3840f183101fe390807f06a10a6628987b8852b024414a81a715090a563528265834e2a42048cb9f04ca2e6c5cf8a4b021e05d45d882950de61c9c14c850b0dbe17742aa8195114e12dc4c58b9515ee0ff404881830f1a1e444c887f30ec610342648b8c852b292c1b2829505322ec45cf850b0bba12dc4c58b9515ee0bd43b98a4b10b6043c048877085330a541548299114d0a5614a8a4a85532eb42ee80c51496069c4ef4299832a292a14ac1a91181099646082950d4a099214ac1a9149509960d48a9084bf2eb463686a51899096630386e906da135c19f41dd8afa0772115d15500be45e210fc9451a5108260958231041242aa061c0f30bda03c4346868f018602fc186892084130d44104812b043e00540d08347034e460438c421f8a5e0a62104c74f0255040e041875306be215c1a282172292040c11e81ff248e1d04130410383de466c08e8217068a020c3a9872706be215c0d8809d0206332c10f8595041200c41fc83f5099225cc078420986be06c442b80830ea60d148cd914903de047404e8103043e15943018003042e0cc414a91db01fe180c0018083111a15242a588248207452404e809903de466c08e8217068a) (ReplayFast.packedGroup 6 0x5a42308165005e01244df907301de0fa40ff85a70402022412e825b04ae0aac0f080cd010326fc034802b10aa02040d0815b09f9033601780fb0f4a1e1411a8689022e3eb40798a0881131744034802f009226fc0b2816908c2419c239907301de0fa40ff85a70402418c1cb8089033e00ac06680d309120a3c0ed91070a8234ec0f0818b2536189c1a8419f80f2020427e815b02e303cc0d0416983fe41cc1f4888e82cb41cc1f481ff08e2223a0adc5d100d214e483340efa0e60fa40ff8e0301de056c0a7892e82b703bc83983e903fe22aa0a7c56f111d03be701907307d2045c0a780ef0ade05c40b28ef2829f05bc06e40efa0e60fa40b78e4902de48ba060c19123a21a3205cc9e90602277a026c04d029e1eb203ec0210231019e03e8405010203ba027c90b0a3e1eda026c169117a05440ad8e0e809701342b4806700960e943158015244602e4060804f07e210ec355904b022e0e9c455404f81720304026844900ce012c1d280d50446045c45582050002013c0ae8e5b033e0f4c8c288ba833f10a4000415d82b6247c794404f874a39a47e18f33009e1e1c1e983d9230a3f5a08bc2f502e224da060c0c1009a44c400a40c1809a00542b4804b220e0d34071814322561acc14481d1058102e6026856900ce012c8cb8014809b019c02583a5009a02e443b80f08173012c2b48067074a18ac00a9223009a170c2f7822f220e2bec294834d0dce14e41e3854d0172030408b84430ae6186c1d38617125246ca08bc57d037a04fc076811710aa0f441b8903109e9030602580150ad214e42a68067074a18ac911804d0b8617bc1e391070a520d3408e80c1037a046c08b80ec8183005429c85690dce110c07d85730436030205cc04b002a15a429c854d00ce0e943159223009a170c2f783c70a521b9c05c8443119a0a3c2b9821b023a03061d38d5e8173012c00a85690a721534883834d037a077c0768117072e1bec491404d8ad202e4033804b07e6031c00a85db220e013408e82a7110501362b480b900ce012c1f980150bb60e9431592230bde01348259107249a0c142a7853902860d643cc40b980ce012c1d285690c56005491183f30bde16fc02680c709be441c294929103a2493415c8305110602e406086fb25aa0d940ae40c18ad200541a686e7047e148c29c8143111902e6025881d0029012e02580f0809b17442e2819080971c0c05c804b018202f400a8103071e019c01588af009a0c2c37c81a30286132424e80958522031a026c04b018202f4015804d012a15f41a6821700ce14a42b486e70baa096c0cf8443080a133c27e844512ae33c20cfc04b042e0d3430d85b48173013404a804b018215f405e8217071e019c29480150ad20d34373811d0e76175c015800b255213f420285f90c2e07d411f404d812a012c060857d002a0d340818217071e15a427585390a92203c38280f3037a08e4457804d1142096c0a181051136081a026c34d063e0a2c02640958096030405e801502060e3c0338529244615a41a684c50996098c0c8862b0bde15ac2df84052316050c04a85490e0a204c23682bc812b15f403385690dce116c22e82f9132d012e0338529002a488c2b486e70096131426586d5032218ac82585ef0ad602e42df88d9012902e602f82d90a7a02ec0c480f3080a20f40de4095802a012c26580c700ce02542ed846d1106052c0af8e28812b15a403381910c56005402584cb244617bc2b585290dce02542be819f0a7a02ec0c780f3080a0c7c0de845d2475025600a9223017e067a035c64b0252160a025c0b9009601ac12880152446147442b819e8097012c035c09501e5012e19180b903a6019c2948015244615a406a822304a2034c683804b00c6064416f83a903f2268c119835d01e6453411c875124be133c1e983090dae034403583ab04e617c40ca864b1d8d01ae0a9814b00d50eae78a8f2d0f0e38ca1d4c5690c5600541a686e70a761d0c407861b024a101438e84fd0ace49c20cfc0d1033d0b7e2b4806703220054911834d0bb61c2438281250e86067e0cf889c854f202c21a41d38042006c06940b980ce14a400a8569069a1b9c0bd88710a7a02ec05f80f30aa606f404c85af0172074c18f8189054e1c2411c86fd01fa0b1c15ec30b03471be40d142a78ad20d3437d823f0b4a07d434b81d10d7507d62798405020a0af48d941d382f6005445080ff10f902e619089651079019e03380b908d207d2033c0670466074c0784233802a1d441c341d383a607d60798569069a027432441d3802a15a488381d30e76074c00a806711f215a48838afb24460d34079888f0ade225c42a80d11009074e00a8569220e0d340e98099022d074e00a8569220e019c1a680f3012a02742a7888f09e210b408c8709003603ec11c823301a6228412d820680cf019c079411783a633bc01240678ad2019c81a834d0c92026405c80150bb603c440e889103ea21544578117061507d60788067069a02e481a80990ad2005440e88910e1208cc04a91070c06000c38285db01a6006c00a8743054e0464450830506e102e62b4834d0e12180c0018705206a00542a480f3012a192422c86fc80cf15a41a6806708d2491c32480f280cf168c2b4834d01e6027404c8649085a0edc22f86b30d5608bc18583a7045207d40ff80b9037a)) (q (ReplayFast.packedGroup 6 0xfc42f382af00d23992095c2c92102419474140899f2639b420f9185059242041f88eb120ca037c0b989c2803f17ac2ca85970ac210a400f81bd01120964095852b080104ae18485970b2a06f42cd85e90bd615841a481d50256349429890070a36100212cc089003e0c242cb8595037a10a42f581770bd215843ab84010c1214ec18285970b2a06f42cd85990bd214ac40f84e11f020964692872519d60fc447a8acf18662d9c08d888882571b843c9401f8bd61654214801f08860054095841e803f166c000801f085217ac0bb85990b2a165c1f88445083e1044304860d08b60474205445b9742012c578440b88160a7c1508e12888b17ac221c56112990da619f866b0655007e21482030b2a17a42f58561003e0da4200c94d083d0da62b085650b2e165400a84330da6012c203859908121834302836904363a5495b901486d3165c2ca80150866166c2cc83690cd6100400085bb0ac215fc0dc808f0f36198402c86550d263cec1e78410880315841e4904308850da600081b9011e1e6c7b2857f0b7619543498f96803f10a4101859b0b3216542cb85e90bd615842b2857f003e0da429887570da610043068605088a00047d08fa31ece06e404786930b76157a222c60917ee09c40fa880a8803461420043698b2a17ac1b49185083f3f6c1508e6c86d3007c18584290bd202241b48445072b18241ca40898bd20222095c6090255007e21485eb018a0c1c0a1841f09a2007c40a8f32883f10a40628307028615942b086d90bd6080c2cd85990b2a165c2f48817230a107c0f784cf023a223220fc5650ac21b642b1857f0cba107c20844439c7e0a847b6441f8002107c0dc8693085a1834302808f0f3619542dd85b31ee510b679b81531cd910a62cc85970bd217ac2b283510852110c2ed83090822097c28a83f10859111629d85630ac24b448aa8abb0e49110e2f4831288671d0c8bf442f802e18d4692442d86a20c1c93687ab070a086a1e9c25f082109361e98e691ede089c13f8581049a3fbc8e88eae885317ac0bb85e906a216642cb85eb0ac20f241f88c4c884b0cf412f8f0888433f3c1bd8f86883b3cfc0a98e74882f1a342bd819084eb13e43068a2d0352065413a440b9de20a7c7ef422f85423f72096c2a11e5d035e11780d71146131c312840b025910467ef8e7105423f2a206c2c11cd906660cc8a2c88071bec8f144019cfa3f9c1508fd484eb2a6c13a8abc87f300047b0803d1cb5066654e819916050f9621a811d11823ba2162c305058908b61f2853d24a60d9c1c5818f099e04c411643f799be231405443e783522a4a1f2c53d06ce42bc0c781310ec90f8e73f815302be3d1c786907921250f8673d816b02a6057c7db8f431e0e41e408e830521250f762378a2d0c1a183a0d5cbf703560f7458043df8806057c0a58e2c87bb182c4c28c2a821f2e840878a4c87b73fb47ed92bf1e6d0f667fa8fcf018e39d20c3c18717b90f5e2e1894c87ab46fc07943d386e23e3a1e8c22900160e92073c2670bcd027e31d809f023a177474280e71dbd0f1e496848b09190f1636080f2878739d41508fe28783150c3a4883904aa124415d42d985b203c21dfc14319be0d84062853d19c90ed618a8f5c806f00dc39f87d7105901ee2b9807b19d90eb6453819d0c590eae41b8e6681c30384702421b9f9a3f841508e728387070c10d43a992de19342fd43a78c6a196444a439f84be09ec4604397808606421b8ce47018e3e1a1b2ce4705563e2a1aed13f05b90b5e02c82d708fd0d6600783b8869b1b5407842fd941a27dc4d589ff23fe2722179cad3032a2a1a104c01505e6082217cc5c9079d06968aa80ab0ef645e411981a480e70f4c03942f587a60e7a16fc3d321910b761e983c285b70f4c1e040c787c6031a160c3e5018d0afe1f080c680db01b406342bd87be031a155c3dd018d0a9e1ed80c685430f64063429187ae031a147c3d5018d0a261f380c6850f0d2c3ca40b58a6a02d2131c50f1301015602a849884b723b40c542578cfe1c7a11dc573086508de168842e846b48dc00a4233894a2032117c23b05b50316062818a8437190416d41f58972062a0efc8e7002906f616892ae833f1b4420e419b8e8e005a0c3cc2f0e5a30b20b8d1850749006e00d85c082d3038c89540af833602ba0b2d1d7041504d614382fd024e04441508186823700940e9811a822f045c45540ef8982031a066cbad0dc62c02044c2bf06a101c610b834506be0cc2034c071018d002e00580ef00d203c40d0400b8402022412e800b0d1219bc1a880698b4e012403485d120ce0206887886680171744789800b2376105c044825704b603bc0178049137e41cc1f481ff0b4e1744066813509d602040b281e1046e24420b2c28b055649ea09ac417082200bc27e84410c3a23ac155804c8113002c8dd80ef03fe00bc02489bf0ba2169c8318089026a05942088f51094205a42a08c7b09fa23940f04169801605940678ccb01e505962d3907301de002c8dd8089026a0fa42e88f1320c617440b289591a821094258840112550596034807909ee034a09ac517083205c2044d0630ba2022409a8f12811301244df800b237603bc01785d100d200ac03c8089222a3c4c066c4a309520b72044c51702e1002e077802f009226fc0b2816908c202240cf800a8113) (ReplayFast.packedGroup 6 0x1fc10c4027843221ac18380268167144c2ba80b30f19009e0c5835125261e3c1c781b706ce40f41c387270a5e069401380bb06fe0e2c1198615048604dc0f0908b09a2045a059c85f110202ca121c0130fa108ce1c5848f02621f420d2c0b30aee2202097c74d046a1894397917507de1a3a090c57b09b23c4a00ac865002a04ba04fc39701e500561b78749013e46e400a409f83be086200ac7490ef6150c0bd86e9013e04848aa801504660f1204fd0df0a860dbc0d08d37013d04862a1801502420f0412a83c7099a0fca00ac7490a8605ec37491030342005429081a4845f00748b341cf8b7e477a0dcc6e90a8613f20c0c191119208a20bcc5bf02e700742f7415d88320cda07bc051238a184a077c03300e5033633580ae80ab24947c7401d803a166c2cc85950b2e17a42f5800100aa03bc83980af0822079c04a829b019a432c095866b175a06f4956901f0ead03362cd80010b2e16642f580ef20e6104400e8095053616540f380af044e01542f480f704361c5c095866b06a21d2c1ba80cc825705cc73740f78b3600042cb85990bd603bc8398411003a025414d812b0f4221142ca81e7015e089c0bb80550bd215fc35f869302ba1aa435384490dde024426992ad0a9203dc392415d8d260a6c35486a708921bbc04884d30dc61d2c12182cc822b08bc71e40ef8b36007410340558b360074103805501aa166c000801d0b3216542cb85e90bd615fc83983f9025610440f38075015e1e7c3788677044e20d43e0828304fe18441bb82490be634947d840558b3216542cb85e90bd608648bf805520e610440f380750de202bc33b8c6c815f09647c3407587863f3a02ac01d0b2a165c2f485eb22fe015407085eb0bd2007402a80ef0b2a165c8bf807502ba17a4217801d0bd602bc8d389cf022d02be2f4853b0b2a165c8bf801d0b3616642f58563025610440f3879b0de2198408a8d2519ae17ec39180cf015e4ab437c8ea882bb3dc47ba86f117ee31b413d8f64825700041fc84112346025208ac24922fe1bd44798fa91fb604547ef40558b3600042cc85970afe3f3c7bc92cf007a07343cd8661025610bc02a8d2504921bd47f189cf07b1015644a80ab200e033c02a8eb4825719842cb90090b2a400c2cd8001037215842bf90cb200e16dc2f980550caa3ad434982c920163f8c1f58930822b0de419a40f784ba3492077c5e9141203bc39b807513d103be2ca859722fe2832070c3870a61036601e83a0818f2f4c5da873717a101d600e8386805316ec34982d6803f089c2c0401d803a080c2cd85990b2a17a42f5800107f2007c0f38c030f36198406c401f818e01d42cc884f003e396c776814d1e51007e063884f077a01d425a85950bd61584070801f07b6053477b401f8406031c42780e100ea166c2cc83f9000200742cb85eb0afe300c11387a30fc601a400f83a10892133c24d802908a204aa014ced11d82208477e401f803e00a40d040e1818e01d42cd859907f2000400e85950b2e39b47388e131c52300c113829f08a203dc3d081cf0f16007c0148115034e0682063c59b0b320fe4000801d040616542cb85e90bd615942bf817701de03840638e6d1cd2300c22587a30fc60e8400f802906a206843358e6f23a20222063c0ef02ee031c7b78fed18061e6c33086131fde474475780dd030205e412682cb0b7619dc7f9910b07b103be0bb8fc31f8e396c7b48c03044e1e6c33086131f92474475681790b7603bc7e687df02b905de0bb8fc31cb60aac7de417782ee031c1508fd682ef39941478e6880eb01d42cd8001003a16641fc85eb0b2a079c601879b0cc205da0f3c41f1f8d05de00e82030b3217a42f580d981b217ac2f485950b3616641fc8001003a080c036822f00d2184c0b98d25049207a40f385bb059605dc10d422f9ed20a847b541778aca184c0b98d252216092437a8fdb1fc619dc13f4173845e3f2206cce5b1cca38f405386f50492349203ac01d0b3216542cb85e90bd6213c03a84e508ce05dc8ba84d280eb213c2cd859907f2000400e82030bd217ac2b08075080e461484089cf01b215842bf835109a611240b98279129a06820b9d0c30f461f8c1d08e5b1ed23ca44108fcc81b310ec83c40758bd6213c2f4859501b201d40b940d98dd21b9c0188bff01b2237a03ac075193105de0bb8e7102a63cea0b9c5eb0ac615840b9417788ce134c216854b0a320474184841d0cee1bc45f98c4f185605dc210401d8b3217ac7c383711f1e391c12c884f00390756711814b1c1904ae0a68f3a81c339c40638ff0811301a40708e468053007c20382030b3616542f485eb000202241118bff1272023c3cd8661109204ac130826b014e34940ea8029068a0d24185426b8ac615848c290810a72006420284970a9d09862cc85630ac20dc47c78e4705423e2c0b9d1852102282c24b412b8bd617a4101801f0112212427084070ac21454439908104b217ac2f48407003e165c2cc856109c221cc84084110b360004111808f0f3619841018595014e34940ea8349076a18b4477839e814f029c7328e3d231e39ba053c2a1045e184c7b540898b36101c00081770b3216542cb85610112102409589a30c2e10cc05383150632410c746826104d504ae20381770ab204ac0b9822704b3391c1508f8a82e7101c2ac8983090e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac05386131cb500660b08e12802305c43428019002209ec6708190802300643428011032104c61b3813108a904f688481f0802305c4267860300060a140ed87270062004489d401980324bbc0b84019827a0064393817103b61a140c6822f0322180c001803100ce125a117c13d031a0064342834d032107a62198ef4827b0064342818d02e21c9c01881db050a092c09e83350321068e77d815f029638c20c6c019049605c41428767065e338415f8469027a063c0c68367153e068a0c6c2e7031d013e7c582911f0d006600c8171050a076c3938031054e06341a0822f191e05cc2e2891700b605d437d86ff06d604ac208804f02e6171408a85a9044609240f487a9210e100c11c8e032281100e1fc904f00010dae197913b0fb233bc6fe418d854e05c4142818d25410d060c8876719c244ec641801188b2004424242a780320afc1538190803311fc0b8828503b61c9c018833500320d041e440198e4e00c40b881db050a0cd413d836b0032115c24b907919050dae8408341922e090c09e433582f60cd40c780630daa0dac87a8496851f097c19e8efa82e30d040b8824b0486245c0b983a482e30a3c0b8840302e6245c16882d70279100e1a083a4851f05c41a081b7054e25341474341a112167c3ec848902e20d04121837d122618da1a0c17119c209a41a0845f080505c6342817089133c5c447417184520e940b88ce088673bc41488eec857f21e489d42a78d0a06dc0b9428f851e10ca0b8c31111ee05c2147c2a71f8a0a3c7ec42a788660a9c15f8fbc8103166404044878b3a416a005c20d0016083a242c45709f90666113819888ff06dc4a644339f863f5c1488fea801b10cc006422d845a003223ed059001911e68bf800c88ef1cf4006412f825e00321d3c3a700190ea61d4800c877f0efc006415b82b6003223ac73300190aa6154800c88e723a4006419b83360032051c0a300190326064800c814302840064103820600320cbc19700190a4e149800c83df07bc006408381060032238c87100190cbe197800c88df497c006408181020032236c6330019119e397800c88c31b84006445f903a003222ec9150019064e0c9800c88b721f400641eb83d60032228c4ff0019022e045800c889b1c44006444b904e0032224c97f001911164d2800c887723c4006443193160032217c4b7001910a62bc800c802f005c00644218c2e003220fd25300191066468800c881f238c006440ba3a60032204c81100191016442800c8803205c00643f18e0e00321f5c55b00190f6e283800c878b217400643c38ca600321e0c71300190ed6919800c87474b6400643a1889a00321cfc84d00190e5e3f2800c86ff268c0064373a4da00321b8c77d00190db68fc800c86b7490c006435195f600321a0d12700190cde904800c866b458c0064333a16e0032188d13100190bf6887800c85af441c00642cda2520032164c6b900190a6e632800c853314e400642858a92003213dc4c5001909e6265800c84d7132400642698a2a0032130c74d001909663a3800c84ab14ec00642538e860032126c53d0019092e3a9800c84871d4400642338e960032118c5550019084e2a9800c8413153c00641e58a9a00320edc54b0019072e28b800c836f211c025891680cf17e403341b58af603c20d2d03710de03ba0d0c00d03421c1c1f79252827300ac4ae81392429068600685170b7e049480b865e83170af47394175a50200320b1c16302be39e20b3c3dd034e15620b2c5ab0121047e27e845d023d04d600680310e4e1c4a099c63b028618b44d98f2682173ca479782911e6900f601e918c82133d5c0c840c390961c5201dc03b041502ce07880f300ff01e485c402790d21a2a006c00d103500562f18504801b21ac88181a1004e061410486df071e14240db81750682144c2a280f3010a00341098903021a092c3c68574801b440c0d0800d1912076c099838d0e061492006c50910d6009c00a86d7036a440c0d0818b06a20614104838f06e60d8480f81b704d215140b280f3018604d407880850e4e02b40d280b30446057c086814b0216042472786cb0d2a0ccc35886c900fe0a0c281840f07fa218c3de831103ca17d40064165804e005436b81b5039504d688181a103160d441b0901f248e25541218027071e17b43fe906302ca0a1200ac86b22aa08ac013910303420e3c694818b06a200541188e3b0e9204d41198ceb0186424c46282532242059a119c7490ef5086643c927282cf0e8c8ee4135a2f202ec3a480ab0576129c2f491cf0415037e0aa8e52808b081c1068045250902de0b38e9d01be3b6205ac01d2095021e02b81a113ee283c4f086e90a7631941b188110c7a274c4fd83fd010e145405a89b7089a086448e408780ae283c4fd81a11022274c1b187530682021c8dc89de810f27fc0d082fd0d4a04d44c589b680af021c02b8a09068206540d0875313ee14444db89e106c2262c8dc808d13be043417e818323f21e342938a00810f068402b897f1411015e4fb89fb06821ca46408859107e1fcc42887f710be182436f851102ea0ff41ad863f0a660a6481f85b91aa6489c92287d50cf610c40438291090a015c05b878905b9073e09b801d06da412c0e7871c843314542629106826f007447d40b5824e02d203fc3331aa61a52013c02710d6) (ReplayFast.packedGroup 6 0x1ae36b806b029a09cc0ca8ad3085638bc0af8ec6829b3c347a3814d1cfd01ae36b8217068e17b40358f3c868f45ac10d421784e6085c0ca894f0496192a1a0c3092499085e139870d0a0105fe2df855080c3466c0bf810306be08f410b80610b7e0074368807121a2471c87e9149040a0c1c8ed888714c61004822423d868a33243e282170c0208f41008205073222d42df85f70466196a19cc29904d60792104c2091de900660a0801884130824778423b80860ee42b290e3237e0ce4078813500be324c360828504750576209829901e204d402f815c8477010c108823a867312741e7856103050cd67148f3505823ca202bc9ab00ae283215ec2bd1e690ba67fe8fe3057a39d2173c24d04250b9602f8c82854709e40fec27b0699060e43c83b8829312541e1413b807a133a090c6771ce903be019800081c718ec12f8e1a807b09e408e827904d6038c0778121029203c405681fd1c8e326c64b800106d2384c00c81830cd6163401c82270af60fbc1018c031cca396c71e879b0f4616f401e805d218e1f8c22782db05ba0b7c1fe813a83fb09e40fe4149823a0524723818303fb0cf470941838cea39aa0a4c20500330064729412184f2052408e8121040a0502090c2790292473c08e80f101de060c0908190830709ac13c80630af619bc172804b0f7607820a4c18302920caa0f9c15302be3af20a4c18301e203cc01f815304d6052478d418383e60d04079808501de038c135827902be07f45d682e706fe012c5468c4d068e143419c8b2b0306089c15142e784f20b9631d828e83e703bc071826b04f20474195815f03e607f607880d500020da4019857b00a63bc20f9c25f06fe0c4a077c0f301e201e417083e907de1a3c344824b0242422c01192dd061607cc12e81fd01a500ce0198c030f3a03ba170c26b0bda1a240fac1b5032105060af816b1dc5043e1a9810e825f04a445341218116491c47540e384f2038c17380f281c7038c07980f104d600fc0a4842c81c703cc07181f5024209e4097863b1bb609ac078868707be01e41858abb00be0b8401582e50852050408082ab03b61d5c142839309fa1c942fe917b11a6255c36081908557102c2988e7d02be3c2a0fac12104d609e419a82ab07be020c16c412183ea09ac078868707be0c2c17485ed00461a242bd81910116027447540e3825e09ac02180990136038c078812121c907d6125911a81c70264135827903ea0aac07141f584f204bc31d826b04ee3c2412f88c104e207d4071c0e307bd04be135827901aa0dfc02580f302ea0b9c1a0868707be0c2c174812f005a01040718023071e034413b83e11c3203dc769412f81e20d041bf827901e60b9c03c804b015204bc13b8ef6868309e408e42e79c96054c46d82e71e3909de21a833d04ee119219ac27904d603cc15583350d0e0f7c1be915702850cd6079803f1d4610b2173c03f1d450aae1bf863b07b6031421241e798b231346368c6f087216143e38bad0f1e2f42007c3351cda0aac7f6800f03ce0b9c169815f1ded0cd60078fda865b0a4410c40f9808645ac93980f90d810c56142821901e621e422c86c122d50b9e0078e6d1fee0af47ed41f782da3c02007c1f7001e10347fb41f7a34e10b20e8c6a303a2406c0fb8664801f0c547fb82e7230a420c007831124e50b9e18a8fd3234e0b9a18ace6d1f8e0cb419a831508d63bdc0a692ef1e6d0cd624e842c865b0a247f6431587960f242b0835885cf3cac0a98e608587069c52a418b9ff6062c7f0427f850a0a42027c04f1f2108ee2b08173052201440c882f308de133a104c2bd1c250666125823080a3014407841179fea39d41558fe280ab05f421f86c080a30b0c11880f305e608ec11480550cce1a0c0288e691fae0b0c17982d70fb201e406a80531f1e3fb47f781171ede35243e9822706ea00041028faa822f03541008d0700023d84124827e80a308c402a824b01e60b0c43c82f3047608a48b5809d05ae1f641b280510002045c15581991cd9045e0cc8fda80a30b0c07982f304760d94118822900aa1a0c125866704120a6416b80d50402081408b82ab1fba3dac7d4805106ea1f4a08bc2e71cc9015616180f305e608ec11487d902f205cc2e28117040a015418a83650002007c155805d1c79015616180f305e608ec11481730b8a05e43ec80d51fde3e3c7348fed1ede000402a82271a910c5606a83650002007c1558e6f1c7a0adc736401f81aa3f6c7328fdd003e3daa08bc0f3029e045a179c269039646fa161c3a507ae05da11dc20905320d320cdc29904760bc4326819b0e460c7c18a8a9f040a1ec2136c26d160507f6126820b041e07f4838404d81c601320e7c1cf0a610abe27c839505d508fe18d832d192608fc95b429186da08c413c822f05e60db41188279045e0a445648291032a29f2148c36d046209e411782c305220d34157833502523cba19ac23104f20abc1b6822f05860a440f5834d15be0cd436b842b156a1b0c7984335a1da0b0e118827906da0b0c117878285cf1e641578a18858708bc40542a7906e0eda148d0ed028508be126818d8462084c13484ce82e305c413d80f301e201e402580a9256e0f2c04f417181e603c403c83d503220634267869102e1063603c804b157105c616886e700c60b0c24b40cd825603340f340a7822a)) (q (ReplayFast.packedGroup 6 0x1bc0308c2b0e4e0a4402883d501e6133c0a380d700ca02240a9833480df018461581330e4e01bc4fb82310522051c13583b5066e18dc1a1813a80df0184615806f0116391c052c727024219c473682571cdd022e074813300de022c14d825706c610047c980a5034e29ea052c061185604cc393860b0de22c447cb8345070222c2045c061028e30aa037c06118560224037808b00c230ac39381291f2219cc7c9863724b2210c1118f970afe167c2d084031f0e1e8c3f182de811703a4044ce470cf239aa030c133016e085c31e87270d1e01840ae8c2f0112078c045820f05f60c1c8ec8bbf074203c406189f7014a179a044c20b0b42447c21880888117022c2d081ff2496418488f40b78bda0182052ce8301aa09ac1b685d910e6457406e80b71c26054440c8e29060604fa044ca79032a2b12030c13300c21c9c1b680a50612206408e808912ce06640b48081109e054c7604169823a384a044c1330e4e01841b68967042e06441d280c10b924afc1d08335070e04cc1838ac5024e2efa030c1330e4e05a40308217032242244b3820b041e022418391d880c31c9c03084cf0461029693f813280c31c9c099829113ee09a41cb80891c0601e48e3806101490226148808913ed05a647b9185133a085c17c83a3041a0cd418382ee82bb04cc393829b006e05744fb816923a244b44398e8282d300dc0f58e3b006e0a6c15d836d106e007408e881903d1057601b836308020a6c12a86e903320a441b989cf099e259c23391b909d20aec1498819003a07a20adc03702b504ce0c381330e4e00dc27c815b887608ba0a3cc2f0e5230b2099cc2b119e2f7205bc0b701b904be17e82d682533e447ca866d1f35036e18b831f07d5035e05a8179002d033e0468e98819307ec54940bd90f20e32059c2d108dd01fe0b68f0280fb110421e84ce809b133c02840458d060a42003c0070d060a44022804b2272001c34185bf038604ec11a404585a2001c341846e800f012c89c82d10b7e05cc003804504d609e401e81bd046e11f415c83050d5a0a1407980f100f202a41fb80131906364a022c5bf02e60b4420c8351009644e400385bf02e6196c06885ff008a31dc947404590f200741bf804b0776414c185877f017a483a003c5bf02e60b4420c800680374adc89b83cd027d001e2df8173009644e41bf8007037a08dc23e86b30bfa094c00d8207008a064c079815b121901161a5804b05a20a1407980f1115201fa00dc34b037a012c15680b2800f16fc0b9804b22720b4401e82d7000e166c10081e1008a0132003c04b227216fc0b9803d01920dfc003811d123209dc7714007809644e42df8173007a223c02591390b7e05cc168803d05ae0d440b4801b00fa03b4103825d000d01f601f807d0151001e16886e70b7e0fc432e8de3000e17f4247842108c613f4194832305ed032601e835106fe1be48af8206817306ac0d483dc8163332c13c87d880cb09ac13d80b0808702c4135803d00ca010c1dd82fd082642d40178143060a08340f682d8805f093411688a901e20624456831d005e036c16340658ac2076463f820b060a01940a1838f20e102c6267849d032205748df40a19996064201bc2a1057a051c01b830b0142180c12a825900060ea430f80c9047210248c482508143051c15e8259051a067c236803706160a8412a83a90812033c11c85a100020bb42ce861f0192179c20780a10c5a2724058830f1d4d02c6137822502523a22050c0cf016202840ce826e81433a7c0978ea6806f17b4106840904b2095401b826b08ee028425740378bda09640cf828d028e0af41508255081e10242f38f57006e083c186808b01ae04ca01bc19f051a10242f68259019e051c15e82a104aa103c38586670752187c2ce81c101720c3c0fa88c11d7200dc75b41f58602067455641c1819e0c3c139419f8bda09640a382bd053a067c1cf830b06a5067e12c868d0ca2235c1508603000609540a382bd08121c6c0fa81cb0c4218a431281c1033e0d3c34e821c83eb096414682a104aa103c20481f50b3e332c07583ba83eb0a7412c868d04d607d214ec25904aa0a34150840f0812079417183a4851b051c15e8255081210141b7845b1b5a48ac55d8860828f0a8412c825506b609ac1a380ab078e19fc0a383a90b3e06420a3c14704b20a841a38405015619341ad826b19d60d020a3c25904aa103c1508347028e101424380ab0cfe19441ad826b078e18a41a4829d051a21040c843538bda0a8412c8255081e102449388cb0322332c0764347857a07e21a0c37102ea18e2171d08d199603aa15ec25904aa0a84200895f053608c41e183b504d6447c8768cea854317b412c868e8267033c31d86f9026602c4139c3ad1d5509463748305069e0b8a11ec879251d08e612c839e842f092c34641c3838611f20c7c209029638a415e8f2e82630d9c098818e825b3ca40968e2883a706740d38bef0ed2285a08ccd2505361b72040ceed1c260a84778406b9d1603ca030c23d00f20184067802503a609440698d07076a012c04e806312a60d0404082070472046419980d1040e2234197803d00d64124066817f84f60f4a040c061019e08f403c8d070682254c0698063013a012c1da825103a600941a2820502fe0464446806b04d609ec040863b029b1044048c6430121) (ReplayFast.packedGroup 6 0x2d4004800d001e033400880150dee0aba00ac0b5043605cc2b68233060e0c241c290c502fd0046004800b002e05e40b98003036e0034066856d003a0a4418986b506120474147400d80120034079400381e60144005801702f2007c0088025002a1c9c018809b039605cc2e2856d003a00240168001048e0fe405380811eb61ea420890870b22300c0e68003001e0a5c20a811e804b00240574011801200440574015802e002400a4011820e005c008820500310046004801102be396a00fc02d078500460008407002e002c0b985c502f200242c9801f01b200443ee401f8072005c00581730b8a05e40048111039a00443cd400b8016005e0048190802b0814006c00d01e1002e07880f30012002c101800d812a05540b0812d0ade0202005c00b0d0a003c00480af0d060354006812d00b6055404a8205113a045415b8000801b03c407980090ade005404a82050019005617d8018801b0024057800b0d0a1a0c06a800101ba007a005c00900a201d4057800b012a080c006867f018609ec00a82a90612047408a812b0102093c0894015801a19fc00480750016025410180af0cce005c111837b001202bc06a82830f7a004633080a6801b1a2c022800f0d16002403a800b012a0814028827b002200344b584730612109c079841107061bc40878080802300240a48006801b0144345800900ea002c04a802d0bc60074006843b08ee19342b3830b03a20bc403e84b30786006c079400d80a209ec0048075001602541028667001a0a5c0048075001e02bc06a800107f2089c65081c6801b002403a811d0102024c21a400980220094006805100121d9c00a887907aa065c1db86150546062a008c011001a002400a8879057e0edc821866e804b00248448015041e004400680510ece21e41ea8171032e0a443ab8307070900460049089002a00b402880250e4e076c008803110f20f5407980f10d120edc22c88d3047e13f2012c009211200544b383ab054e1a3413480ed041609741738024801b0024006825908120eac153815b01d500360068009057d0036004908900a201ac3b38015041e00347c083b504820c2c0fc809901210036028802904f60024035800d21121d9c00a820b041e003c4ce83dd041204341678309060a087c0fc402987aa0026079802d026a00a400a887900a200240d786c104764aa40c7400981e232dc1728008805b014414c827f009900a602881fd0886060a00ac0f1065a014443c916b0b32005410c85e30da209fc16980f3062a015417281ac802b086402882d304f609fc22c801503de04d443c916b01e61b040bd82d91905005600a887922d50056028817304fe116426a802908d2005423c842106360c5200ac05102e609fc22c84d5005217140bc802d064613ec09b90970eae027400a402d80a209fc0bc802d09aa11640b980290b8a035407c8035200e400c7cd8e751d2e3de4036882a806b014426a8314805b1c9c0e74029812e06da00bc0f3002b03c402880790522133c14c846f07860b4417980a9070600b4020801500ea064405781cf0d16451420880a70002020414f85910cc5005602880f10522133c14c83c3256e11bc17982d1093a126c00a80170a62420c0604015802a00d42e982e900b200a473a406b88d20eca014cf3f05823f3c4e7900b005209f4804402980d6133c240907300523de2035c36d0791016601a85d305d200542b08e7505823f3c4f38942806b00d473a404f808232ba01ac0151ffa00d4169894e806b005403a89cf201646141b690731ef2420c7e780351e7e05644a780591f66208c3d48205052e421c23d8000802b045c1ec80151fea3ff41448e74802b461414c836d03ca072c850400b8e4e0a440278015009a0bec39385ed10c204242f6800b2116446c197841b01e5013e17d8015009e1c9c1c3853103f209543bd80ab071e11348e485630bee407409882310d6a01ac09d404f85f60b44393838706f205d417380e9032a299a00ac72701661c9c027801505f60382027c2fb0e4e0e1c0278061a52607e2027c2fb009e09ac05b400b874a002c114404f85f61c9c1c386f9002a013c06d80d703be031c03089b502d6396a06bc2fb0e4e0e1c37c805101b6035c0e185e302e1035e00a872705f60e1c06b40db85f61c9c1c386f9002a0f143a280d78f06031e46182ff121d013e14c8967042220dc8d683c50e8a44dc0eb82071be61ad483988be802b1c9c02780c7006e00544b380d7106e04a2063c2fb0e4e42c41c386f9009e036c06383c508da0f5206dc2d101b60ce4143404f8e4e08c402780d6818f1c9c85882fb070e031c17f878281af1c9c3bd82fb070e0de43c1404f84d61c9c85882fb070e1be436686c70936127c8aa804f081206fc06b801d05e220bc09480e503360e0c08d80ec81af235c34787970acd013e8aa82fb0e4e0e1c06b804f02160ddc5da8127157d04a636385670c9a19f2090c2eb04ea012c15740e987362b6206ec3bd0cce1a0c342833f0032003c1028203000204541138830808b011402640c38522013205bc5ed10c20f4484540a59ce639a42418e6481230934098408b83e60752004c17d001206b42ae40898122068a037c23108ce0f04222896b06120a4c082814308da12740a6406987e605da032c061185601bc03289f700d2391c052808880cb))) (q (q (ReplayFast.packedGroup 6 0xf9c52a87b515090036003800b000611d4065400b800e000c23a83b101221b5c1e2838f001603443418681036a092c21180070762000c23a81cb049a05ec07880f307ea0e34209800d08b60a041928f4c801b112c001803d0396117485a802e8017001c1e2844b096a1c9c001847508ba002c121842f018a079a005c00b000e112c00184750762024436b838f02f60d5c21180f101e617b4344841b23120fd48318927004600ec15a82b103120a02005c007000611d41d880910dae1174005842307c5002e003800308ea0ec404886d708ba10bc062838507c5001e00380c50746002c168800308ba03cc1ed800d033200444b58309067a097c03f80e2801b001c1d1800b000609ac0ed8387227a0c1c1fb400780160b44001800704d6076c07880f3001e024443c8099001a18dc2f68416801b001c079800f01220104078800d0ade000c01e82c5000e000c01e800f0016139c0bd845d071e0b440ed80f301e202ec00681890ade024402080990026137443c826b135e0acc78986870322408441786b5073e15cc01380b880270c6411084c300f61fd2007c00b000e076c07880f3001a15bc0c480bf0176000c13582d109ce0e3c0bd83f7028a03fc007803d03ba004c23080d10dae0aac3e783af0625004e00180370d1617fc013400fa312450a006c00b000e076c07980f100061174007911b001a17b4050400fa2aa001c00581db05a214c420e400d800609ac1f483ed082d001e001845d049a004c00691550326001c079888d09ee04741c1800f24990036009800d22f2000c01b800b05a2001c07983c70ade23d431b80150172057c0fb401580160b4431b80b902c63862009c00307160244949823c801b09340c9800b09c60e3c001800d095e003c430401181e2053c079400f80060c2c2f680f319e203c467e86ea801b09340c9800308ba231485a888f19be2314001830b008e17b40798cf10151002e16b8003001e00f400682d70006003c01e806708ba0b9c20c80130d5e024436b800b0496098418586f90c760f943e781a902ca3eea005c2d7000610640098091001e00f403386af0dae117408e82e7073a0044025824300160c2c37c82770f9e3baa008c6d70006117408e8757018a0cf412f83851e1d003e173824d02f6003c0108013051603cc054804b0692004435780150eae0d846eb83db107a344c3f582d5246a2ffa00ac011001e004c01080f301520b9c001841908ba0054665804f0d0a06447ab8022802b09345ff883d06421a8a008c00f0026008407980a900ce2594351400f801e000c00682d701e202f4170400f80061064006800f01e2231c2b58f130001003e001841900220b9c22e824d02f6003c3ab86e7037a13f43568446801f000c20c82d7071e1174126817b045645540dc90e308a60512006c00f001900461d1878f12aa0512007c0f1017e265a006c06705ce000c20c845d049a05ec00682610d0a07140788f13013e0e32006c6370dce0e2427e400b82f6093437384fd0006117408e8101011500260e5800308320b640d88142800f01a4001845d089621e446a400180160004003800c8003001c1148007001639a400081571c51000600380690b32003c00580090006011c71e85bd00ba0044118801d0002005416e848102862314097401580ba391c3f487ef210e1ebc37a8f53049239bc0688125046639b418582270b1a0a5c0e440118012002c00380471c7a01742de800305960bb4052835c801f001c11485ed00050036734816f1ca5001e00580071c52003c0068e53000609e40a58e13060a0472007c2fb01bd0036729800304f209ac714814b1c26003436b8e73023a0c243e7400d9c52052c7098c9922aa41e4001803704aa03cc01f80f100f200ac0fc80fd01f608cc1b98401010601bc08c82fc800f001c4dd8018800f002c004800d01e6000c2f685e5040a080c71e800307de0fe4000805d1cb6391c13580f10ade384c00787a90db61bd47a982cb049239bc32f81a101a204942ff901d000e100401e8e6d0f2602e2007c5930fc2421c37282f4801b000c13c8191002203ca005c0090006003400a827901e6003c0058191002302c4021400b800609ac101820501e603c42b780110b7a06ec02f8085015a014c00180d51ec201cc00587790eee0b2c33090c7028a1bd416e82db01ea14b432383ff042a01dc3ff843701ee0c9a007c015001a054c00480530006005c1f7820500023d84101800e802f054c00a815f1d823c6c079800d0012014c00180d5030200f479b82b501dd00560a9801502da3cca00ac00d045200240018015002e09a40e5890d01e5005e00b8002803b1664001804905fa005e16b84190285005602382cb05da00541028f60802b03540058f6f0b123dda005c05300060354005401182be3b42007c00301aa01cc3bc90871e363ca478c8033034a023c07b8f37080e088c89c8f38801b05ac0a98f2101e203cc2b781408017471436d40099cca03c4079815302be3cbc2b78ef08007000c02880f301e201e40318009069a4bbc4a6907304f6124c2b68561041608348e7802b001604740f086bb0272012c044400b854a0ad4082400987ae000e005801702e6000c0db800d06fe003c09080090016005c0bc8173000606dc06680af001a0dfc025838f25d90036028800b002e05cc00181b702f2) (ReplayFast.packedGroup 5 0x179a005c00b18c5006e0d380048033003c54640178016084a004c00300120042009c005034e292a004c005001e11c40d380090026028c11980150606005a009c005001e00240d38a7d08e22a4454683a1015a032442989531459002600280010016069c00985e714fa0e840568a550032002454984db07fa1f1c53c84b5083d0066002800f00020e8c1d0805f028a03fc0d38a8d077e11c40bd86e90466028c3628071074e00541fb816502ce18dc067401388e22a441b092930025005e0068a4a802729541888a850ae2407c5254009801e2a3453e8a9313122952002c00b0012111400080130012001402b40138002283c00089fb0002004c94f401584d20dca009c00b001e000400987f90fe2002411583a3074205ec1198c630802171c4af83630dd200144fb8a09141a098c042808d068a48a4230927d0c8a37f48d4833105da091415288928027002c00080090466318c00283a1015a0e8c31e840113ee489c29685e7093e1142004c00103e1001600081b3000200144f480a3000227ec0078001141e2824299863f002626dc94984711402002450689ab12a627243b5885110be35cc387887f13a5004e0c28002800b001400b800103960dcc5074009801e00040048a08800b003c0008a090006005c238800500131ca450640058002278400580010396001420c82c914021ed44ff4005801e002c0008355074202b41b083a302f6072c5048135000a0efc50088ad11720fec44c919b13b500160058001001e04d41aa80ad03962824004889907f613f4002845e801f000400580150026003c00d85e7003a0ccc12584490612084c00c911b034e09a43018a571482099c528401da212005200dc01b0892018200dc01500260b0a00cc00b031900560008013002a278200bc00113d10056000844903e1004e00580110496084c199800f04d225ac1e084e90612119c1498013052a069c5428a4b02223bea009c00b00020044125821303960b2c0078a0d010e26aa008c0010279003e00582cc801b09940d38a85000200340d3800f00ca4a8454692930c12039a007c001001a16142f392932221003600682c30a16044419d81d30f850036000850b02220cec1b081a714aa1f0c2b8872b02cd002e000824d2541002600089fa800f000495084712211000e950800181e203cc03c8003000e034c0318000800f001c0418103036207bc12180f30006466c08e863b0112002400d400783f2000e00383b1078a000c0058391006e08cc0068bf104b603cc04e826d0655003600383b10016000c1e28233006e0e44189832b04e2096a005c00b000e000c1d88091078a1c9c22e800d0352)) (q (ReplayFast.packedGroup 2 0x72c00640018012003c00180090e4e0044005863d08021afc0328001000a14b41d083a3002a02b409192270ff61db43ba801b1509001600d8a7c80030024003800100220014007c01b15222a4c3948018800b002439380a30d8a0db4002400d80121c9c00b40058026003c0068004800f001c00240018002) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27113 : (runProg 6 (evenMask 217) (s27113,get4 s27113 0) p27113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h68 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R (R Z7810 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),(R (R Z4891 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6704,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4039 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1226 u20 20),(R Z5173 u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2189,(R Z5962 u68 68),Z2189,Z2189⟩,⟨Z2868,(R Z6882 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),Z5460,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,Z7273,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4700 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1654 u88 88),Z5599,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3363,(R Z7636 u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z5071 u78 78),Z1091,Z1091⟩,⟨(R Z1972 u104 104),(R (R Z5799 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,(R Z6766 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R Z294 u78 78),(R Z4162 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1330,(R Z5227 u103 103),Z1330,Z1330⟩,⟨Z2229,(R Z6006 u68 68),Z2229,Z2229⟩,⟨Z2942,(R (R Z7087 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4542 u60 60) u124 124),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u78 78),Z6258,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3260,(R (R Z7345 u40 40) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z4757 u78 78),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1737,Z5636,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7686 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R Z5115 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5831 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,(R (R Z6818 u68 68) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z332,(R Z4223 u103 103),Z332,Z332⟩,⟨Z1355,(R (R Z5274 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u12 Z2257 12),Z6066,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3015,(R (R Z7180 u40 40) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R Z560 u76 76),Z4595,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5534 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),(R (R Z6371 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3292,Z7379,Z3292,Z3292⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,(R Z5682 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z6568,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3547,Z7735,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z5142 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,(R (R Z5863 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2837 u103 103),(R Z6843 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 Z361 16),Z4334,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1389,Z5418,Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z6130,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7237 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4651,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1582 93),(R Z5565 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7545 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z934,(R (R Z4846 u60 60) u124 124),Z934,Z934⟩,⟨Z1832,(R Z5731 u103 103),Z1832,Z1832⟩,⟨Z2660,(R (R Z6616 u40 40) u104 104),Z2660,Z2660⟩,⟨Z3635,(R (R Z7774 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R (R Z7816 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4898 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1943,(R (R Z5776 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2748,(R Z6750 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z261,(R Z4124 u78 78),Z261,Z261⟩,⟨(R u93 Z1281 93),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z5982 u68 68) u88 88),Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),Z6929,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4460 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u84 Z1450 84),(R (R Z5470 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,Z7284,Z3209,Z3209⟩⟩,⟨⟨Z767,Z4716,Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5605 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6477 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7645 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R Z5093 u78 78),Z1111,Z1111⟩,⟨(R Z1976 u104 104),Z5810,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,(R (R (R Z6771 u40 40) u68 68) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),(R Z4172 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨Z2233,(R Z6024 u68 68),Z2233,Z2233⟩,⟨(R Z2970 u60 60),(R (R Z7120 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4556,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5502,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6270,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3266,(R (R Z7354 u40 40) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4764 u78 78),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1752,Z5645,Z1752,Z1752⟩,⟨Z2575,Z6534,Z2575,Z2575⟩,⟨Z3500,(R (R Z7697 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5122 u78 78),Z1148,Z1148⟩,⟨Z2136,(R (R Z5840 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2805,(R (R Z6822 u68 68) u88 88),Z2805,Z2805⟩⟩,⟨⟨Z347,Z4236,Z347,Z347⟩,⟨Z1359,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨Z2273,Z6078,Z2273,Z2273⟩,⟨Z3038,Z7185,Z3038,Z3038⟩⟩,⟨⟨Z564,(R (R Z4611 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6382,Z2467,Z2467⟩,⟨Z3299,Z7397,Z3299,Z3299⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4810 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1812 u103 103),Z5697,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3574,(R (R Z7744 u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R Z5146 u78 78),Z1203,Z1203⟩,⟨Z2176,(R (R Z5867 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2841,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z370 16),Z4352,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R (R Z6140 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7245,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4663 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1592 93),Z5571,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R (R Z7589 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4856 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1846,Z5743,Z1846,Z1846⟩,⟨(R u84 Z2667 84),(R (R Z6624 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3644,Z7796,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7847,(R u65 Z20 65)⟩,⟨Z1042,(R Z5060 u78 78),Z1042,Z1042⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,⟨Z2756,(R Z6755 u68 68),Z2756,Z2756⟩⟩,⟨⟨Z267,(R Z4140 u78 78),Z267,Z267⟩,⟨(R u93 Z1293 93),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2213,(R Z5992 u68 68),Z2213,Z2213⟩,⟨Z2893,Z7000,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4504 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1477 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3234,Z7291,Z3234,Z3234⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4726 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6488 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5103 u78 78),Z1128,Z1128⟩,⟨(R Z1998 u40 40),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2781,(R Z6776 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z309,(R (R (R Z4180 u60 60) u78 78) u124 124),Z309,Z309⟩,⟨Z1344,Z5249,Z1344,Z1344⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨Z2990,(R (R Z7147 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨(R u93 Z1499 93),(R Z5513 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3273,Z7368,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z793 16),Z4770,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1756,(R (R Z5650 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6542,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3527,(R (R Z7708 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,(R Z5131 u78 78),Z1158,Z1158⟩,⟨Z2156,(R (R Z5850 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2818,(R (R Z6828 u68 68) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4244 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u124 124),Z6088,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3044,(R (R Z7219 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z569 12),Z4619,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),Z5554,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2484 u80 80),Z6392,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3306,(R (R Z7523 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z920 84),Z4822,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1817 u103 103),(R (R Z5702 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6600,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3579,Z7748,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3980 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1210,(R Z5152 u78 78),Z1210,Z1210⟩,⟨Z2180,Z5871,Z2180,Z2180⟩,⟨Z2849,(R (R (R Z6860 u40 40) u68 68) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4360 u60 60) u124 124),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6170,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3169,(R (R Z7257 u40 40) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u12 Z585 12),Z4671,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1604,Z5576,Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R (R Z7607 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z969 84),Z4866,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1865 u104 104),(R (R Z5747 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2681,Z6648,Z2681,Z2681⟩,⟨Z3672,(R (R Z7800 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R (R Z5065 u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R (R Z5787 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2764,(R Z6759 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z285,(R Z4155 u78 78),Z285,Z285⟩,⟨Z1321,Z5209,Z1321,Z1321⟩,⟨Z2222,(R (R (R Z5998 u40 40) u68 68) u104 104),Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z7028,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4523 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5486 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z6248 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3245,(R (R Z7324 u40 40) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z780 16),Z4731,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z5111 u78 78),Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,(R Z6805 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z323,(R Z4188 u78 78),Z323,Z323⟩,⟨Z1349,(R Z5260 u103 103),Z1349,Z1349⟩,⟨(R u12 Z2246 12),(R Z6056 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2995 u124 124),Z7171,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z556,Z4584,Z556,Z556⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3280,(R (R Z7373 u40 40) u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R (R Z5669 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6556,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3540,Z7728,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R Z5138 u78 78),Z1190,Z1190⟩,⟨Z2164,(R (R Z5857 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2831,(R Z6839 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z355 16),Z4314,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1383,(R (R Z5307 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2304 45),Z6106,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3049 u124 124),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1568 29),(R Z5560 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3313 u124 124),(R (R Z7541 u40 40) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4828,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,(R (R Z5714 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2651 u20 20),(R (R Z6608 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3613,(R (R Z7770 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1217,Z1217⟩,⟨Z2185,(R (R Z5923 u40 40) u104 104),Z2185,Z2185⟩,⟨Z2858,(R Z6864 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z434 65),(R Z4392 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6186 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R (R Z7268 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4687,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u16 Z1625 16),(R (R Z5584 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2518 113),Z6448,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R (R Z7611 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z979,Z4874,Z979,Z979⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5751 u60 60) u124 124),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3682,(R (R Z7804 u40 40) u104 104),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R (R Z7811 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z1024 84),Z4894,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1906 109),(R Z5767 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R (R Z6723 u40 40) u68 68) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z244,(R (R Z4040 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1227 u20 20),(R Z5174 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2197,(R Z5966 u68 68),Z2197,Z2197⟩,⟨Z2871,(R (R Z6893 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z4442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,(R (R Z5461 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z6202 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,Z7275,Z3206,Z3206⟩⟩,⟨⟨Z696,Z4704,Z696,Z696⟩,⟨(R Z1655 u80 80),(R Z5600 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3370,(R Z7638 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5072 u78 78),Z1095,Z1095⟩,⟨(R Z1973 u104 104),(R (R Z5804 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,(R (R Z6767 u68 68) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z295 u78 78),(R Z4164 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1333,Z5231,Z1333,Z1333⟩,⟨Z2230,(R Z6008 u68 68),Z2230,Z2230⟩,⟨Z2946,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4543 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3261,Z7346,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z785 16),(R Z4758 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1749,Z5638,Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6520,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7687 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R Z5116 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,(R (R Z6819 u68 68) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z334,(R Z4224 u103 103),Z334,Z334⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨(R u12 Z2260 12),(R (R Z6070 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3018,Z7181,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4596,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z5538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),(R (R Z6372 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3293,Z7388,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4806,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z6570 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,(R (R Z7741 u40 40) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z5143 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2172,Z5864,Z2172,Z2172⟩,⟨(R Z2838 u103 103),(R Z6847 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4336,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1390,Z5420,Z1390,Z1390⟩,⟨(R u109 Z2314 109),Z6132,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7240 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4656,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1583 93),Z5566,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R (R Z6418 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7551,Z3318,Z3318⟩⟩,⟨⟨Z936,Z4849,Z936,Z936⟩,⟨Z1833,(R (R Z5735 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u84 Z2661 84),(R (R Z6618 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3639,(R (R Z7775 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R (R Z7817 u40 40) u104 104),(R u1 Z11 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4899,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1945 u40 40),Z5779,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2749,(R Z6751 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z262,(R Z4130 u78 78),Z262,Z262⟩,⟨(R u93 Z1286 93),(R Z5186 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,(R (R Z5984 u68 68) u88 88),Z2210,Z2210⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6951 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z470 12),Z4462,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5472,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7286,Z3211,Z3211⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4722 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6479 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5098 u78 78),Z1114,Z1114⟩,⟨Z1989,(R (R Z5811 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2778,(R Z6772 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R Z299 u78 78),(R Z4176 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨Z2235,(R Z6028 u68 68),Z2235,Z2235⟩,⟨Z2978,Z7125,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z522 12),(R Z4558 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6278,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3267,Z7357,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1753,Z5646,Z1753,Z1753⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R (R Z7705 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1149,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1149,Z1149⟩,⟨Z2150,(R (R Z5844 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2807,(R (R Z6824 u68 68) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u103 103),Z4240,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1360,(R Z5290 u103 103),Z1360,Z1360⟩,⟨Z2279,Z6082,Z2279,Z2279⟩,⟨Z3041,(R (R Z7207 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4612 u60 60) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1533 93),Z5547,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z6384,Z2473,Z2473⟩,⟨Z3300,(R (R Z7493 u40 40) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z906 u20 20),Z4811,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z5699 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3575,(R (R Z7745 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3886,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1204,(R Z5147 u78 78),Z1204,Z1204⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨Z2844,(R (R (R Z6857 u40 40) u68 68) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4354,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1395,Z5427,Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6142,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7246,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4664 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R (R Z7597 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z960 u20 20),Z4861,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,(R (R Z5744 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u84 Z2670 84),(R (R Z6628 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3645,(R (R Z7797 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7851,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z5062 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R (R Z5783 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2757,(R (R (R Z6756 u40 40) u68 68) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z270,(R Z4147 u78 78),Z270,Z270⟩,⟨(R u93 Z1299 93),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,(R Z5994 u68 68),Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R (R Z7011 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4506,Z478,Z478⟩,⟨(R u29 Z1483 29),(R Z5483 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6242,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3235,(R (R Z7312 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z776,(R (R Z4727 u60 60) u124 124),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5621,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R Z5104 u78 78),Z1131,Z1131⟩,⟨(R Z1999 u40 40),(R Z5821 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2782,(R Z6777 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z310,(R Z4183 u78 78),Z310,Z310⟩,⟨Z1346,Z5253,Z1346,Z1346⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨Z2991,(R (R Z7148 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4576,Z551,Z551⟩,⟨Z1500,(R (R Z5518 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2396 45),(R Z6356 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3274,(R (R Z7370 u40 40) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4773,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1759,(R (R Z5651 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6544,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3528,(R (R Z7711 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5133 u78 78),Z1167,Z1167⟩,⟨Z2157,(R (R Z5851 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2820,(R (R (R Z6831 u40 40) u68 68) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z352 u103 103),Z4247,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1374,(R (R Z5300 u60 60) u124 124),Z1374,Z1374⟩,⟨(R (R Z2294 u76 76) u124 124),Z6092,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z7222,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4623 u103 103),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6402 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3310,(R (R Z7531 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4823 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1818,(R (R Z5705 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2628,(R (R Z6602 u40 40) u104 104),Z2628,Z2628⟩,⟨Z3589,Z7754,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3984,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1211,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1211,Z1211⟩,⟨Z2182,(R (R Z5872 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2851,(R (R (R Z6861 u40 40) u68 68) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4364,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6178,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3171,(R (R Z7265 u40 40) u104 104),Z3171,Z3171⟩⟩,⟨⟨Z618,(R (R Z4683 u60 60) u124 124),Z618,Z618⟩,⟨Z1606,(R (R Z5578 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6442,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R (R Z7608 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z970 84),Z4871,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5748,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2682 49),Z6658,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R (R Z7801 u40 40) u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z5068 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,Z5788,Z1969,Z1969⟩,⟨Z2769,(R Z6761 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z286,(R Z4156 u78 78),Z286,Z286⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨Z2223,(R (R (R Z5999 u40 40) u68 68) u104 104),Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z7030,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4524 u103 103),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1487 93),Z5490,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3255,(R (R (R Z7335 u40 40) u88 88) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z781 16),(R Z4751 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1723,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z6502 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R (R (R Z7666 u40 40) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1141,Z1141⟩,⟨(R u109 Z2110 109),(R Z5827 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,(R Z6809 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z328,Z4194,Z328,Z328⟩,⟨Z1350,Z5263,Z1350,Z1350⟩,⟨(R u12 Z2249 12),Z6058,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),Z7172,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z557,Z4586,Z557,Z557⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z6368,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3284,(R (R Z7374 u40 40) u104 104),Z3284,Z3284⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z5674,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3543,Z7730,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R Z5139 u78 78),Z1191,Z1191⟩,⟨Z2165,Z5859,Z2165,Z2165⟩,⟨(R Z2834 u103 103),(R (R (R Z6840 u40 40) u68 68) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z356,Z4318,Z356,Z356⟩,⟨Z1384,Z5309,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3050 u124 124),(R Z7231 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4643 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1569 29),(R Z5561 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3314,(R (R Z7542 u40 40) u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u84 Z925 84),(R Z4830 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6610 u40 40) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3620,(R (R Z7771 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,(R Z5163 u78 78),Z1221,Z1221⟩,⟨Z2186,Z5939,Z2186,Z2186⟩,⟨(R Z2861 u40 40),(R Z6874 u68 68),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4408,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6188 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,(R (R Z7269 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4691,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1626 16),(R (R Z5585 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2519 113),(R Z6452 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩,⟨⟨Z980,(R (R (R Z4880 u60 60) u103 103) u124 124),Z980,Z980⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6688,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3683,(R (R Z7806 u40 40) u104 104),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R (R Z7813 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z1030 84),(R (R Z4895 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1920 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2737,(R (R (R Z6740 u40 40) u68 68) u104 104),Z2737,Z2737⟩⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,⟨Z1254,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1254,Z1254⟩,⟨Z2203,(R Z5974 u68 68),Z2203,Z2203⟩,⟨Z2877,Z6914,Z2877,Z2877⟩⟩,⟨⟨Z455,Z4449,Z455,Z455⟩,⟨(R u84 Z1441 84),(R Z5465 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),(R (R Z6204 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,Z7277,Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z4711 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1656 u80 80) u88 88),Z5601,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6468 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z7643 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R Z5089 u78 78),Z1107,Z1107⟩,⟨(R Z1974 u104 104),(R (R Z5808 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,(R Z6768 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z296,(R Z4167 u78 78),Z296,Z296⟩,⟨Z1335,(R (R Z5232 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2231,(R Z6014 u68 68),Z2231,Z2231⟩,⟨Z2965,(R Z7111 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4544 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1492 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R Z6262 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z7349,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),(R Z4761 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1750,(R (R Z5640 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z6528,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R (R Z7689 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R Z5118 u78 78),Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2803,(R (R Z6820 u68 68) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z340,Z4228,Z340,Z340⟩,⟨Z1357,(R (R Z5282 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2269,(R (R Z6072 u40 40) u104 104),Z2269,Z2269⟩,⟨(R Z3023 u60 60),Z7183,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4604,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩,⟨Z3294,Z7391,Z3294,Z3294⟩⟩,⟨⟨Z883,Z4808,Z883,Z883⟩,⟨Z1799,Z5694,Z1799,Z1799⟩,⟨(R u113 Z2605 113),(R (R Z6572 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,(R (R Z7742 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z5144 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2174,Z5865,Z2174,Z2174⟩,⟨(R Z2839 u103 103),(R (R (R Z6848 u40 40) u68 68) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z365,Z4344,Z365,Z365⟩,⟨Z1392,Z5421,Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7241,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),Z4659,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1590 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z6420 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z953,Z4854,Z953,Z953⟩,⟨Z1834,(R (R Z5740 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R (R Z6620 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3641,Z7776,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7831,(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4901 u60 60) u124 124),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z5780 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2750,(R (R Z6752 u68 68) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z263,(R Z4132 u78 78),Z263,Z263⟩,⟨(R u93 Z1287 93),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R Z5988 u68 68),Z2211,Z2211⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z471 12),Z4472,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6224,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3216,Z7288,Z3216,Z3216⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4723 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6480 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,(R Z7653 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨Z1119,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1119,Z1119⟩,⟨Z1994,(R (R Z5814 u60 60) u124 124),Z1994,Z1994⟩,⟨Z2779,(R Z6774 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z300,(R (R (R Z4178 u60 60) u78 78) u124 124),Z300,Z300⟩,⟨Z1342,(R (R Z5244 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨Z2979,(R (R Z7129 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z524,Z4566,Z524,Z524⟩,⟨(R u93 Z1496 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z6280,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3268,Z7360,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z791 16),(R Z4766 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1754,(R (R Z5647 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z6538 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,(R (R Z7706 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R Z5125 u78 78),Z1154,Z1154⟩,⟨Z2151,(R (R Z5847 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2815,(R (R Z6826 u68 68) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4242 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,(R Z5291 u103 103),Z1368,Z1368⟩,⟨(R (R Z2291 u76 76) u124 124),Z6084,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3042,Z7212,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z567 12),Z4615,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),Z6386,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3304,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z907 u20 20),Z4815,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1814 u103 103),Z5700,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3577,(R (R Z7746 u40 40) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3890,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1205,(R Z5148 u78 78),Z1205,Z1205⟩,⟨Z2178,(R (R Z5869 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2845,(R (R (R Z6858 u40 40) u68 68) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4356,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1396,(R (R Z5428 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z6154,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7249 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4667,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1594 93),Z5573,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6436,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,Z7601,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z967 84),Z4863,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1852,Z5745,Z1852,Z1852⟩,⟨(R u84 Z2673 84),Z6638,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3649,(R (R Z7798 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),(R Z5063 u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1960,Z5785,Z1960,Z1960⟩,⟨Z2762,(R Z6757 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z276,(R Z4148 u78 78),Z276,Z276⟩,⟨Z1304,(R Z5192 u78 78),Z1304,Z1304⟩,⟨Z2219,(R Z5996 u68 68),Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R (R Z7014 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z484,Z4516,Z484,Z484⟩,⟨(R u93 Z1484 93),(R Z5484 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6244,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7318,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z4728 u60 60) u124 124),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5622 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R (R Z5107 u78 78) u103 103),Z1138,Z1138⟩,⟨(R Z2000 u40 40),(R Z5823 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2783,(R (R (R Z6798 u40 40) u68 68) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z320,(R Z4184 u78 78),Z320,Z320⟩,⟨Z1347,(R (R Z5255 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R (R Z7151 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z554,(R (R Z4579 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1501 29),(R Z5524 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z6358,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3278,(R (R Z7371 u40 40) u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4779,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1760,(R (R Z5660 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6548,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3533,Z7714,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1172,Z1172⟩,⟨Z2158,(R (R Z5854 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2822,(R Z6832 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z353,Z4251,Z353,Z353⟩,⟨Z1377,(R (R Z5304 u60 60) u124 124),Z1377,Z1377⟩,⟨(R u45 Z2297 45),Z6094,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),Z7224,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4627 u103 103),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1566 29),Z5557,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6404 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨(R Z3311 u124 124),(R (R Z7539 u40 40) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4824,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R (R Z5706 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2649 u60 60),(R (R Z6604 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3591,Z7762,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3991,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,(R Z5158 u78 78),Z1215,Z1215⟩,⟨Z2183,Z5883,Z2183,Z2183⟩,⟨Z2853,(R (R (R Z6862 u40 40) u68 68) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨Z1408,Z5439,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3181,(R (R Z7266 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4684 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u16 Z1623 16),Z5580,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,(R (R Z7609 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z971 84),Z4872,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5749,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2687 49),Z6664,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3677,(R (R Z7802 u40 40) u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R Z5069 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1970,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1970,Z1970⟩,⟨Z2770,(R Z6762 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z289,(R (R Z4159 u78 78) u103 103),Z289,Z289⟩,⟨Z1323,(R (R Z5219 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2224,(R (R (R Z6000 u40 40) u68 68) u104 104),Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R (R Z7045 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4528,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6254,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3258,(R Z7338 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4753 u78 78),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z6504 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R Z7678 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5113 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R (R (R Z6810 u40 40) u68 68) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z329,Z4212,Z329,Z329⟩,⟨Z1353,Z5264,Z1353,Z1353⟩,⟨(R u12 Z2251 12),Z6062,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2998 u124 124),(R Z7176 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z558,Z4588,Z558,Z558⟩,⟨(R u29 Z1508 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R Z6369 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3286 u60 60),(R (R Z7375 u40 40) u104 104),(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3545,(R (R Z7733 u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R (R Z5140 u78 78) u103 103),Z1193,Z1193⟩,⟨Z2166,(R (R Z5860 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2835,(R Z6841 u68 68),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z358 16),Z4319,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1385,(R (R Z5310 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u45 Z2310 45),Z6118,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3051,(R Z7233 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z575 12),(R Z4647 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1580 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6412,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u124 124),(R (R Z7543 u40 40) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z926,Z4831,Z926,Z926⟩,⟨Z1827,(R (R Z5722 u60 60) u124 124),Z1827,Z1827⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6612 u40 40) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3632,(R (R Z7772 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1222 u20 20),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2187,(R Z5954 u68 68),Z2187,Z2187⟩,⟨(R Z2864 u40 40),(R Z6877 u68 68),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4410 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1416 12),Z5449,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),Z6194,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3198,(R (R Z7270 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,Z5593,Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z6456 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7632,Z3357,Z3357⟩⟩,⟨⟨Z988,(R Z4881 u103 103),Z988,Z988⟩,⟨(R u45 Z1873 45),(R (R Z5758 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6694,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,(R (R Z7807 u40 40) u104 104),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R (R Z7814 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4896,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨Z2746,(R Z6748 u68 68),Z2746,Z2746⟩⟩,⟨⟨Z256,Z4048,Z256,Z256⟩,⟨(R u29 Z1255 29),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2207,(R Z5980 u68 68),Z2207,Z2207⟩,⟨(R Z2887 u104 104),Z6916,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z459,(R (R Z4458 u60 60) u124 124),Z459,Z459⟩,⟨(R u84 Z1444 84),Z5467,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,Z7283,Z3208,Z3208⟩⟩,⟨⟨Z750,(R (R Z4712 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1657 u80 80) u88 88),Z5604,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6476 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5091 u78 78),Z1108,Z1108⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨Z2775,(R Z6770 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R Z297 u78 78),(R Z4168 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨Z2232,(R Z6016 u68 68),Z2232,Z2232⟩,⟨(R Z2968 u60 60),(R Z7115 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4552,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R (R Z6264 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3264,Z7350,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4763 u78 78),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1751,(R (R Z5644 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6532,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z5119 u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2133,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨Z2804,(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z343,Z4231,Z343,Z343⟩,⟨Z1358,(R Z5288 u103 103),Z1358,Z1358⟩,⟨Z2270,Z6074,Z2270,Z2270⟩,⟨Z3037,Z7184,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),Z4608,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z5541,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u40 40),Z6378,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3298,Z7393,Z3298,Z3298⟩⟩,⟨⟨(R Z904 u20 20),Z4809,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1800,(R (R Z5695 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6576,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,(R (R Z7743 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5145 u60 60) u78 78) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,(R (R Z5866 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2840,(R Z6849 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z367 16),Z4350,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1393,Z5422,Z1393,Z1393⟩,⟨(R u109 Z2316 109),(R (R Z6138 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7243,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4662 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),Z5570,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6422,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7577 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z957 u20 20),Z4855,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1838,Z5742,Z1838,Z1838⟩,⟨Z2666,(R (R Z6622 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3642,Z7790,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7845,(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z4902 u60 60) u124 124),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R Z1948 u40 40),Z5781,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,(R Z6753 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z265,(R Z4138 u78 78),Z265,Z265⟩,⟨(R u93 Z1292 93),(R Z5188 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R Z5990 u68 68),Z2212,Z2212⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6977 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z472 12),Z4476,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1475 29),Z5476,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),Z6228,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3232,Z7290,Z3232,Z3232⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4724 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6484 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5100 u78 78),Z1127,Z1127⟩,⟨Z1996,(R (R Z5815 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2780,(R Z6775 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z308,(R (R (R Z4179 u60 60) u78 78) u124 124),Z308,Z308⟩,⟨Z1343,Z5246,Z1343,Z1343⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨Z2989,(R (R Z7145 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z531,Z4567,Z531,Z531⟩,⟨(R u93 Z1497 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6288,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3272,(R (R Z7362 u40 40) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z792 16),Z4769,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1755,Z5648,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R Z6540 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,(R (R Z7707 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R (R Z5130 u78 78) u103 103),Z1155,Z1155⟩,⟨Z2154,Z5848,Z2154,Z2154⟩,⟨Z2817,(R (R Z6827 u68 68) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4243 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1369,(R (R Z5295 u60 60) u124 124),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u124 124),Z6086,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3043,Z7214,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z568 12),Z4616,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1552 u78 78),Z5550,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6388,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3305,(R (R Z7514 u40 40) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z908,(R Z4818 u103 103),Z908,Z908⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3578,(R (R Z7747 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3892,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1209,(R (R Z5149 u78 78) u103 103),Z1209,Z1209⟩,⟨Z2179,(R (R Z5870 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2847,(R (R (R Z6859 u40 40) u68 68) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4358 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1402,Z5434,Z1402,Z1402⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z7254,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4668,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1595 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z6438,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,(R (R Z7605 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4865 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1858,Z5746,Z1858,Z1858⟩,⟨(R Z2675 u124 124),Z6640,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3651,(R (R Z7799 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R Z5064 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R (R Z5786 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2763,(R Z6758 u68 68),Z2763,Z2763⟩⟩,⟨⟨Z277,(R Z4152 u78 78),Z277,Z277⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2220,(R (R (R Z5997 u40 40) u68 68) u104 104),Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R (R Z7015 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4519,Z495,Z495⟩,⟨(R u93 Z1485 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z6246 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3242,Z7323,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z779 16),Z4730,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6498,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,(R Z5110 u78 78),Z1139,Z1139⟩,⟨(R Z2001 u40 40),(R Z5824 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2784,(R Z6803 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z321,(R Z4187 u78 78),Z321,Z321⟩,⟨Z1348,Z5259,Z1348,Z1348⟩,⟨Z2244,(R Z6054 u88 88),Z2244,Z2244⟩,⟨(R Z2994 u124 124),Z7160,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4580 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1505 29),Z5525,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6362,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3279,(R (R Z7372 u40 40) u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4781 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3538,Z7723,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,(R Z5136 u78 78),Z1186,Z1186⟩,⟨Z2159,Z5855,Z2159,Z2159⟩,⟨Z2828,(R Z6834 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z354,Z4252,Z354,Z354⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6102,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u124 124),(R Z7227 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4635 u103 103),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1567 29),Z5558,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6406,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R Z3312 u124 124),(R (R Z7540 u40 40) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4827,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6606 u40 40) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3594,(R (R Z7769 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z218,Z3992,Z218,Z218⟩,⟨Z1216,(R Z5161 u78 78),Z1216,Z1216⟩,⟨Z2184,Z5899,Z2184,Z2184⟩,⟨Z2855,(R Z6863 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z4384,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R (R Z5440 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6184,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3182,(R (R Z7267 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4686,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1624,(R (R Z5581 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2517 113),Z6446,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R (R Z7610 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4873 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5750 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,(R (R Z7803 u40 40) u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u104 104),Z5798,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2771,(R Z6765 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z292,(R (R Z4160 u78 78) u103 103),Z292,Z292⟩,⟨Z1327,Z5224,Z1327,Z1327⟩,⟨Z2225,(R Z6004 u68 68),Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R Z7056 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4536,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6256,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3259,(R Z7341 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z4755 u78 78),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1736,(R (R Z5635 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6512,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R Z7683 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R Z5114 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5830 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2795,(R Z6814 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z331,Z4219,Z331,Z331⟩,⟨Z1354,(R (R Z5265 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u12 Z2255 12),Z6064,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,Z7177,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),(R Z4591 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z5531,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R (R Z6370 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3289 u60 60),(R (R Z7376 u40 40) u104 104),(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R (R Z5677 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6564,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,Z7734,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5141 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R Z5861 u60 60) u124 124),Z2170,Z2170⟩,⟨(R Z2836 u103 103),(R Z6842 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z359,Z4330,Z359,Z359⟩,⟨Z1388,(R (R Z5311 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7235 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4648 u103 103),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1581 93),(R Z5564 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),(R (R Z7544 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z928,(R (R Z4835 u60 60) u124 124),Z928,Z928⟩,⟨Z1828,(R Z5728 u103 103),Z1828,Z1828⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6614 u40 40) u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3633,(R (R Z7773 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4038 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1224 u20 20),(R (R Z5170 u78 78) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2188,(R Z5958 u68 68),Z2188,Z2188⟩,⟨Z2867,(R Z6879 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4415,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),Z5455,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2329,Z6196,Z2329,Z2329⟩,⟨Z3199,(R (R Z7271 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5595 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,(R Z6460 u88 88),Z2522,Z2522⟩,⟨Z3359,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4886 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1886 45),(R Z5764 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2720 113),Z6696,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3688,(R (R Z7808 u40 40) u104 104),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27113 ok27113)
