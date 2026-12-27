import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s30485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7674737355146901635140) (lf 57349)) (node (lf 999886538786652302) (lf 1135014320561684532) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 109961766567966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297))) (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 15637749927) (lf 819740897712504848) (lf 15637749927) (lf 15637749927)) (node (lf 1459205866317692932) (lf 7896026214343152943150) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257863) (lf 81373255860236) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 107215269134352) (lf 95668115988614) (lf 95668115988614)) (node (lf 1581225) (lf 6420223625954293252120) (lf 1581225) (lf 1581225)) (node (lf 7969930299079227113608) (lf 1130504670667014152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 864777994370547742) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 15570526312) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640521278) (lf 17181491270) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1153049061244076102) (lf 1597575)) (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 7084369471799921393704) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 6124958618387998687240) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033515) (lf 963862685005709328) (lf 7181033515) (lf 7181033515)) (node (lf 127007083520135) (lf 105565196386356) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 6789140486433576091660) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 95667712540696) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906414733) (lf 1130494775330652172) (lf 15906414733) (lf 15906414733)) (node (lf 1135041812513980596) (lf 9076536757075279380502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 864783498371137576) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 9297978754052024352796) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1130533259848810532) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1135017070347386952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516127) (lf 6715398563727063498796) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 118756383326216) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 900818886352863248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964745) (lf 8265042165009354391606) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484331) (lf 114358739402766) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516339658901) (lf 1134990677303123992) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 8265006119719660945432) (lf 101716973625493) (lf 101716973625493)) (node (lf 12470512451469747699730) (lf 1130531059751780372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 135805122822326) (lf 108862791794726) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007049) (lf 878307491996762156) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719529) (lf 7084306415907579953182) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 1130517868027969592) (lf 15101272265) (lf 15101272265)) (node (lf 3457297) (lf 9076545771971115532324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174537) (lf 756688302966505488) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559295) (lf 9297978762848117375020) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907278172292) (lf 3473789) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 16912449552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125765) (lf 138551887888456) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248936145) (lf 8560036925811680657422) (lf 17248936145) (lf 17248936145))) (node (node (lf 47830836371475) (lf 10469269532) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 6715326497336932417564) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915823764) (lf 16845668388) (lf 134154915823764) (lf 134154915823764)) (node (lf 2072827) (lf 135252279214136) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606868) (lf 1008913530592428078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 7895990176750040891422) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130517868967493702) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 8560181053094384680996) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3375401) (lf 7969930296323065118788) (lf 548875)) (node (lf 1335331) (lf 12214362166) (lf 1335331) (lf 1335331)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 1130537662458789992) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13745036271621) (lf 3440987) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416524453) (lf 756691601501437968) (lf 12416524453) (lf 12416524453)) (node (lf 1646789) (lf 109962840309806) (lf 1646789) (lf 1646789)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 548880) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187603) (lf 7895963151853741735960) (lf 3557187603) (lf 3557187603)) (node (lf 1486246156182241290) (lf 1130517864806744072) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 8389566579) (lf 108861718052886) (lf 8389566579) (lf 8389566579))) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8264925057125391384604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 16375832692) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224555201) (lf 130855843250256) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3408183) (lf 1153049062452035672) (lf 1335443)) (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091037) (lf 9297978760649094119464) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772016811) (lf 864785690750451728) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 8265042163909842763828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960491) (lf 8560027917512914272268) (lf 7449960491) (lf 7449960491))) (node (node (lf 29139004497941) (lf 864774695835664408) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 6715425574329711493144) (lf 64325255864341) (lf 64325255864341)) (node (lf 129755929673868) (lf 16845488142) (lf 129755929673868) (lf 129755929673868)) (node (lf 974935) (lf 101166076067876) (lf 974935) (lf 974935))) (node (node (lf 10330428896601853558792) (lf 11274838056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 1130504672680280102) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 135255768875116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 134149546344456) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 864791188308672528) (lf 12684992677) (lf 12684992677)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484269) (lf 130851414065166) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147957909) (lf 756694358065217564) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 16845553686) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 129753513033766) (lf 7986913337) (lf 7986913337))) (node (node (lf 7969822186296669536392) (lf 963864889196724268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 9297915704756752678942) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905540248) (lf 1130537659237564472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195157) (lf 7969822192339821985828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 819738698689216528) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 9298023798844391161900) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226791) (lf 7379400274593406222360) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035271) (lf 138552827412566) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709713) (lf 90169885884436) (lf 15906709713) (lf 15906709713))) (node (node (lf 87421443301523) (lf 963859940924637212) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 9297870667660967264284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254355) (lf 12348489755) (lf 65426915254355) (lf 65426915254355)) (node (lf 1711436585663037500) (lf 118760409858116) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86321998758028) (lf 878307492533633076) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1130534361642156102) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 8781623046772594769956) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 8781623064364780814404) (lf 1106053)) (node (lf 417827) (lf 1008906383028650038) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 6420241649148895789096) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 1130537662861443182) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 900806791724777488) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851336) (lf 138546787147792) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 12148170899) (lf 12148170899)) (node (lf 14027415749) (lf 1130531058946473992) (lf 14027415749) (lf 14027415749)) (node (lf 8389566517) (lf 135249997512726) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 98966515908636) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 16846340214) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 13422362659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 109962437656616) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 7305586267904576503816) (lf 1876131) (lf 1876131))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964965) (lf 819750793317302288) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 138550545711156) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 82472901722126) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182836931262867980292) (lf 10939990040) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 184724396580936) (lf 1130517865209397262) (lf 184724396580936) (lf 184724396580936)) (node (lf 7986896951) (lf 118758262374436) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 1008898686447255592) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 9298059818845317169180) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 1130522264866586662) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 16912769148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 900825483422728208) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 9298059838636526469184) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 810737553593761820) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 138548666662936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161584277) (lf 1130512368188047382) (lf 14161584277) (lf 14161584277)) (node (lf 7852597337) (lf 107764488110136) (lf 7852597337) (lf 7852597337))) (node (node (lf 253979) (lf 1135001675037114412) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 7379472335485979164702) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12765570287955020955674) (lf 1130517868833275972) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227927) (lf 9002839860469435924516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 963853888912556048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959233624260750) (lf 9297861658262689251352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 1130480481410842632) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941713) (lf 108861583835156) (lf 1941713) (lf 1941713))) (node (node (lf 100615985504407) (lf 1135014318951071772) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 9297915703657241051164) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719085) (lf 17181474884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 9297969747952281223198) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 972891879123910736) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 8560118003799113007142) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 8560226107782356140102) (lf 1597573)) (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 8264925063722461151272) (lf 12953559221) (lf 12953559221)) (node (lf 123709958062288) (lf 140754334695542) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 819747494782369808) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 7084369478396991160372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 134149814779916) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8264916047727113371672) (lf 1482805) (lf 1482805)) (node (lf 13624713357) (lf 1130538755527983112) (lf 13624713357) (lf 13624713357)) (node (lf 16443662517) (lf 7231862349700968775702) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 783718705078321192) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 135254426697816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 123156577386536) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 1008901980485435408) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 105565330604086) (lf 48933703852103) (lf 48933703852103)) (node (lf 1639378441399517228) (lf 91268994875406) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516339626131) (lf 963853888912908312) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 8264961083723387158552) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712329) (lf 1130504671472320532) (lf 1712329) (lf 1712329)) (node (lf 135805928259798) (lf 134151425392676) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007063) (lf 810742501865848876) (lf 119309428007063) (lf 119309428007063)) (node (lf 94298575369917379513745432) (lf 8265105201110486532124) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564384921) (lf 1130538757541249062) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 1135024762163740739) (lf 1384489) (lf 1384489)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 7305658325498614562824) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810471) (lf 13422362640) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135164195684672269221896) (lf 8265105220901695832128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943791) (lf 7969732108252646506510) (lf 16040943791) (lf 16040943791))) (node (node (lf 17044108140551) (lf 864776894858919964) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772796967) (lf 6198817663272125448220) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449493) (lf 1130534358420930582) (lf 16443449493) (lf 16443449493)) (node (lf 1693418338862825560) (lf 127555697705016) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1269907) (lf 864786796906020910) (lf 1269907) (lf 1269907)) (node (lf 864792845361676440) (lf 9297933719155262193694) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826971) (lf 1130534361507938372) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 7969876235535350530084) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 756690501989793808) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 86865915133968) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1581231) (lf 86871619387416) (lf 1581231) (lf 1581231)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 135249863294996) (lf 2105553) (lf 2105553))) (node (node (lf 118209782161559) (lf 810737553727979550) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 16846028880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548161054703804) (lf 129755660517446) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399822) (lf 963877534721294388) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130534362313244752) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 8560226100085774745656) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 7969885260326791331908) (lf 90117)) (node (lf 999903581552459926) (lf 864791188308672547) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 7896107270340352737310) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 1130534362850115672) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13745036271623) (lf 3539287) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335497) (lf 864776894657298448) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940559313576148996) (lf 8264961095818015064110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 6051198665889813790732) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 109964249595920) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564794618024) (lf 6641584554839210524696) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560226109437932765320) (lf 1130511267736879112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577880275) (lf 90170020102166) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 900809546275553310) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7379481341585722294300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 16846225512) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014103650366) (lf 118761215164496) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1204363) (lf 3391797) (lf 8560262142076933308496) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 963875879145439267) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 7379517376979811090472) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 8559928836122088685576) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 3228003) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 1134999473395925008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044231) (lf 8265006135112823734324) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 7895990173451506008088) (lf 64324987412501) (lf 64324987412501)) (node (lf 129756332376260) (lf 1130512367516958732) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 900812295390167080) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 7379562406379015110684) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 1130534359360454692) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 14362001443) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 7379481350381815316524) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3309935) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 12080021520) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 118756785979406) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537345173) (lf 1135014318682636312) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025317) (lf 9298023787849274884120) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761491) (lf 1130537656821645332) (lf 1761491) (lf 1761491)) (node (lf 1112522164304265398) (lf 114360350015526) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 900814494413422636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 7379454321087469649950) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 1130522266074546232) (lf 15101272217) (lf 15101272217)) (node (lf 3490065) (lf 1153012775078117412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 774702701744422928) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559225) (lf 7379562415175108132908) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 11745452199) (lf 5829873772398985314328) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147973) (lf 9298122893429356281928) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105583) (lf 1153022669206519822) (lf 2105583) (lf 2105583))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 7084261378811794538524) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154513055892) (lf 11140382747) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056435) (lf 17181376568) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 1135002774548742190) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 8264925058224903012382) (lf 516123) (lf 516123)) (node (lf 1126021966727823514) (lf 1130522267014070342) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 8560226106682844512324) (lf 286739)) (node (lf 303139) (lf 963870386754863158) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 1130538761970434152) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342749833) (lf 783713199668314128) (lf 11342749833) (lf 11342749833)) (node (lf 13490495621) (lf 7896107279136445759534) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 101164465455116) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 1597456) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717953587) (lf 8264898033328603856920) (lf 7717953587) (lf 7717953587)) (node (lf 1925323) (lf 972862740790706184) (lf 1925323) (lf 1925323)) (node (lf 7852679221) (lf 114359276273686) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 9297942725255005323292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 16846323828) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 134154378182736) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1153056759033544792) (lf 1597587)) (node (lf 125906229469349) (lf 1008911876090257472) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 7379562412976084877352) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 82472499068936) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3178857) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 900814488306286608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 9298059832039456702516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1153035863212032012) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 878307490654584856) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 7084360455804573614104) (lf 64324987297813) (lf 64324987297813)) (node (lf 129756332327052) (lf 1130494775464869902) (lf 129756332327052) (lf 129756332327052)) (node (lf 974903) (lf 107763145932836) (lf 974903) (lf 974903))) (node (node (lf 10330573028832560988180) (lf 13087604776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 9298023790048298139676) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401625) (lf 1130511269750145062) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 17181802604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 15033720928) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 135249057988616) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 12214255632) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745221) (lf 9298167919530025418806) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941677) (lf 134149948997646) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626117) (lf 774708756574732316) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 9298059816646293913624) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 134151559610406) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850667656) (lf 1008900885470511148) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101716973658265) (lf 6420241643651337650206) (lf 101716973658265) (lf 101716973658265)) (node (lf 778333) (lf 1130538758749208632) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 8560118002699601379364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 864774695634010128) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 109962706092076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 85772107743256) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614601) (lf 138553498501216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941737) (lf 91269397528596) (lf 1941737) (lf 1941737))) (node (node (lf 100615582834835) (lf 963856087936163868) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 16845832248) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585662906428) (lf 127556503011396) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 103364630364308) (lf 900818892459933748) (lf 103364630364308) (lf 103364630364308)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130537660177088582) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 9002983975657512042532) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1153040265016705092) (lf 1138821)) (node (lf 1351843) (lf 1135007172595253302) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 6715389554328785485864) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 1130538762373087342) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 10603446288) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504451858498) (lf 138550143057966) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250834952) (lf 138551552344080) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308936883) (lf 7379472332187444281368) (lf 16308936883) (lf 16308936883)) (node (lf 15906513099) (lf 1130533257969762312) (lf 15906513099) (lf 15906513099)) (node (lf 7852564533) (lf 17181098006) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 7896017197248293535772) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 2097179) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 129756868477016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 13422362691) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 900815587817930768) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964805) (lf 8265105214304626065460) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792429613) (lf 6051207674188580175886) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 9297969744653746339864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 184723389874192) (lf 16845537300) (lf 184723389874192) (lf 184723389874192)) (node (lf 7986667575) (lf 127554355527716) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 1134999476013858856) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543145) (lf 117658213859356) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 1130531060959739942) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 17181868148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 16912449603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 98967589650476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 8560027915313891016712) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 12885426192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 117660629778496) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960495) (lf 6789140487533087719438) (lf 7449960495) (lf 7449960495))) (node (node (lf 6641530511650192507012) (lf 878300893853155356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 8265105198911463276568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400341) (lf 1130517865746268182) (lf 16443400341) (lf 16443400341)) (node (lf 7852597305) (lf 108863999754296) (lf 7852597305) (lf 7852597305))) (node (node (lf 221203) (lf 1135014320024813612) (lf 221203) (lf 221203)) (node (lf 864792845495992472) (lf 94568603549726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 1130522266879852612) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 9076626836764408348708) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 1008889885857349648) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 7969930263337716285448) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 98966985793588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433773) (lf 6346391613663047041048) (lf 1433773) (lf 1433773)) (node (lf 114912455598217) (lf 1130481580922486792) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248886993) (lf 118757188632596) (lf 17248886993) (lf 17248886993))) (node (node (lf 118208171548823) (lf 756694358199435294) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 13288824902) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606975724) (lf 114362497499206) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10551816850382935736334) (lf 13087703092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 7084369466302363254814) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 1130522267685158992) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 7969876236634862157862) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1153035867104346182) (lf 1138823)) (node (lf 1351717) (lf 12885426211) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 7084360464600666636328) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 76974940848136) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 79791760605869320014209030) (lf 3514795) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 864783491727163408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736550504384708614) (lf 100067638165556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282128667113555558440) (lf 135249326424076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 9297933715856727310360) (lf 31339638579237) (lf 31339638579237)) (node (lf 15906463885) (lf 140754333794312) (lf 15906463885) (lf 15906463885)) (node (lf 16980549861) (lf 7305649325995941199894) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 810740302842593320) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 1130504672546062372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 17181638744) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 138549740404776) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 107761266884616) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 1135002771930857488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 8265006136212335362102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639378441399468076) (lf 101164599672846) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10537312403) (lf 963877532842246168) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447589) (lf 9297978751853001097240) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843409) (lf 1130511268542185492) (lf 1843409) (lf 1843409)) (node (lf 135805928259766) (lf 135250937036836) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094446217) (lf 819749701120606252) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 9298167905236374257692) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 140754334040102) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028280) (lf 100067101294636) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810447) (lf 1008916274136809488) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527523827993837576) (lf 9298167925027583557696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911023) (lf 8560027918612425900046) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 1130537656955863062) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338862694456) (lf 129754720993336) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 6715398556030482104350) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130537660042870852) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 774704900767711248) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1153040260990173192) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871016292486) (lf 94560953065488) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953428137) (lf 8264852997332330070040) (lf 12953428137) (lf 12953428137)) (node (lf 119311039013001) (lf 16845438984) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986913395) (lf 17181081620) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 8264916049926136627228) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 14496235547) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986864191) (lf 130855172161606) (lf 7986864191) (lf 7986864191))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 105563719991326) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1130537660848177232) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 1153035866164822072) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8560181070686570725444) (lf 155653)) (node (lf 999903581552459918) (lf 864791194952532022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 9298059819944828796958) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1130537661385048152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (node (lf 128105521160359) (lf 10469212176) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940559313576148996) (lf 105564793733166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 7231790286609372577804) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 286736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 7084306412609045069848) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769480) (lf 1130512367248523272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224480056519836713138) (lf 91269531746326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 16846258284) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249050849) (lf 127557308317776) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1153049061915164752) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12684992669) (lf 100066832859176) (lf 12684992669) (lf 12684992669)) (node (lf 876611) (lf 9002650693891923230728) (lf 876611) (lf 876611))) (node (node (lf 92919001325701) (lf 3260771) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 783720896249823248) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 109963242962996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742763) (lf 7305649320498383061004) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944596496403) (lf 819744752580083736) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 114362766885004) (lf 1130538755796418572) (lf 114362766885004) (lf 114362766885004)) (node (lf 974963) (lf 1153056754604359702) (lf 974963) (lf 974963))) (node (node (lf 48932092846101) (lf 900827139132686376) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 105563585773596) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 1130537657895387172) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 17181769832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 14362632278) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 1008905279020367888) (lf 11611234445) (lf 11611234445)) (node (lf 48933703852101) (lf 123157516910646) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 127552879132686) (lf 1941733) (lf 1941733))) (node (node (lf 99516071190661) (lf 734173611149213724) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 109961363914776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 1130538756333289492) (lf 1990867) (lf 1990867)) (node (lf 7986913385) (lf 118758396592166) (lf 7986913385) (lf 7986913385))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 92369580261406) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564270233) (lf 1130531062167699512) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 7231952429390097743908) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 783709901133381648) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 105564659515436) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3539325) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745452175) (lf 6641530511643681980440) (lf 11745452175) (lf 11745452175)) (node (lf 110514274869385) (lf 9298167929425630068808) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958097) (lf 7969876223440722624526) (lf 1958097) (lf 1958097))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 86871887822876) (lf 65425170161703) (lf 65425170161703)) (node (lf 134154915709076) (lf 11141341222) (lf 134154915709076) (lf 134154915709076)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 9297942726354516951070) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1130531063107223622) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 8560262117887677497380) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 1153035866970128452) (lf 548883)) (node (lf 319523) (lf 963870381587324982) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 140754334580840) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 40133852274697) (lf 3539291) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637749925) (lf 810734797835190288) (lf 15637749925) (lf 15637749925)) (node (lf 1876165) (lf 9298059828740921819182) (lf 1876165) (lf 1876165)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 117660831105040) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 9297915701458217795608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663115) (lf 1130522262853320712) (lf 1663115) (lf 1663115)) (node (lf 68727329415221) (lf 118757322850326) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7084360458003596869660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 16509747227) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304157438144) (lf 135253889826896) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1135012670153392192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 6124994647185017716744) (lf 1990885) (lf 1990885))) (node (node (lf 756688309476966532) (lf 3211625) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417261) (lf 11543085072) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 81373390077966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83417800140907063963435012) (lf 900803493190197272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 7379508360984463310872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1130511268139532302) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 108862657576996) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560988168) (lf 963862690173468712) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639465) (lf 109961632350236) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1130512369261789222) (lf 6510288969) (lf 6510288969)) (node (lf 3260681) (lf 135255903092846) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 15033172035) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819226783) (lf 6715425585324827770924) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 17180983304) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906218149) (lf 1008906378532012048) (lf 15906218149) (lf 15906218149)) (node (lf 48933166948361) (lf 109964048269376) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484325) (lf 135249460641806) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 117657945423896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352197) (lf 1130504671606538262) (lf 14564352197) (lf 14564352197)) (node (lf 7986815033) (lf 135251071254566) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850651272) (lf 1008913530458210348) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288604825) (lf 6641602572536254922782) (lf 106115288604825) (lf 106115288604825)) (node (lf 761939) (lf 140754334187576) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 8707691955289546227748) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 900803493189845008) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7969885227341442498568) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3441023) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452263) (lf 7895909108658213191704) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906183) (lf 9298167937122211463254) (lf 128107668906183) (lf 128107668906183)) (node (lf 17248919761) (lf 101165002326036) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879251) (lf 963877533110681628) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 92369446043676) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 13153894427) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585126035516) (lf 134153572876356) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 103364630364300) (lf 12080021539) (lf 103364630364300) (lf 103364630364300)) (node (lf 1548459) (lf 7896017198347805163550) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1130538759688732742) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 9076770951952484466724) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1153049061109858372) (lf 1204357)) (node (lf 1368227) (lf 1135014320695902262) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 8264916056523206393896) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 1130538762775740532) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416524425) (lf 1134993975837704208) (lf 12416524425) (lf 12416524425)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274537) (lf 127552744914956) (lf 7047274537) (lf 7047274537))) (node (node (lf 1204243) (lf 734172511369134104) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 94568200896536) (lf 12282388627) (lf 12282388627)) (node (lf 14027415693) (lf 1130534357481406472) (lf 14027415693) (lf 14027415693)) (node (lf 68727329300533) (lf 6125057705276382412822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13745439023113) (lf 1134993975838007326) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 8264952078723155656732) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 2097307) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 9298059825442386935848) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887))) (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538124849165) (lf 11677319184) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441399517284) (lf 9076473702282449567758) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 7084369463003828371480) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791027728) (lf 1130493676355878932) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 135805995245751) (lf 129753378816036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094462601) (lf 1135014319756378152) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 123155772080156) (lf 4362543129) (lf 4362543129)) (node (lf 15101272279) (lf 1130534359494672422) (lf 15101272279) (lf 15101272279)) (node (lf 3244301) (lf 17181884534) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 1008911876090232848) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927727) (lf 7231862345302922264590) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9298122867041077215256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 1130522263792844822) (lf 16443449541) (lf 16443449541)) (node (lf 7852466233) (lf 114361557975096) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286299) (lf 810743601377476654) (lf 1286299) (lf 1286299)) (node (lf 833265998702641304) (lf 7895981169550786134046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827019) (lf 1130531062973005892) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 1153022670682914852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3162451) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786378424328) (lf 1134990677302771728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 89620398407696) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953444521) (lf 6420178589958019465240) (lf 12953444521) (lf 12953444521)) (node (lf 128107668906181) (lf 1130484879457419272) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105577) (lf 127553281785876) (lf 2105577) (lf 2105577))) (node (node (lf 100615582834823) (lf 774708756708950046) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 6715389547731715719196) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 16845946950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975676) (lf 118760544075846) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10551960965571011592206) (lf 963869287243235380) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 7379517371482252951582) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1044949473161969744) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 1153029269094957112) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 8560262136579375169606) (lf 1204359)) (node (lf 29140078370853) (lf 12886237248) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 7379508369780556333096) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668560) (lf 78074452492296) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79791760605869320014209028) (lf 3539297) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3154485291) (lf 900812289282998288) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 8264961099116549947444) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 17181016076) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 756694357796782104) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 7084333434206809341976) (lf 31339638579221) (lf 31339638579221)) (node (lf 15906513093) (lf 10403020812) (lf 15906513093) (lf 15906513093)) (node (lf 16980549813) (lf 7969732112650693017622) (lf 16980549813) (lf 16980549813))) (node (node (lf 48929945346057) (lf 878300894658461736) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 7896026204447548293148) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 891802896575283236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 129757942218856) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 1135017068199903304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 8265105207707556298792) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 108860778528776) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3211631) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 819754091852234768) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 107761669537806) (lf 16980484331) (lf 16980484331))) (node (node (lf 12147925139) (lf 1008913529116033048) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 7379562404179991855128) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 1130512368053829652) (lf 15101206729) (lf 15101206729)) (node (lf 135805928128694) (lf 17181212708) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119307280490633) (lf 864785690750451747) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974313) (lf 6346436652957855711262) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509721) (lf 1130511270958104632) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 7969741127546529169444) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 702645106632753168) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223011896) (lf 7896026213243641315372) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 61026049777679) (lf 14362001424) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485861384) (lf 117661166649416) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1958125) (lf 9002749776382260445198) (lf 1958125) (lf 1958125))) (node (node (lf 47830836387863) (lf 900805692213452828) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 6420178592157042720796) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154915823812) (lf 1130538756467507222) (lf 134154915823812) (lf 134154915823812)) (node (lf 1693418338057388088) (lf 130854232637496) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 7084333437505344225310) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1130538759554515012) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 9076680879959936892964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 12416524455) (lf 783712100156669968) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 100059182293008) (lf 95667109314694) (lf 95667109314694)) (node (lf 1417385) (lf 9297870665461944008728) (lf 1417385) (lf 1417385)) (node (lf 128107132035209) (lf 1130493675550572552) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986896947) (lf 7231862348601457147924) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532435) (lf 819744752982736926) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 9297933718055750565916) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 14496784472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014640652382) (lf 134153707094086) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 122606218043535) (lf 1008913530995081268) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130538760359821392) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 9076770962947600744504) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3326247) (lf 1153030369411907652) (lf 548871)) (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130538760896692312) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40133315338247) (lf 3391835) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447402121) (lf 1134992876326060048) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459221259480481796) (lf 8265006131814288850990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 1335312) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 7379454317788934766616) (lf 3691421747) (lf 3691421747)) (node (lf 8560262142083443753096) (lf 936833943771676680) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2007157) (lf 101165136543766) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7895990175650529263644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 16846274670) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249050817) (lf 129756331606096) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3359031) (lf 1153051260938453072) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1008911876090232867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 8264961092519480180776) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1152999579059339272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452171) (lf 810742494416699408) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 7896107282434980642868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449960523) (lf 7969732107153134878732) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004465171) (lf 864780748853870616) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 9297942723055982067736) (lf 64325255864357) (lf 64325255864357)) (node (lf 129756332376204) (lf 10403037198) (lf 129756332376204) (lf 129756332376204)) (node (lf 974951) (lf 91270471270436) (lf 974951) (lf 974951))) (node (node (lf 48932092846089) (lf 11275624488) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 1130538757407031332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 130857722298476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 7895990184446622285868) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 130851011411976) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 1135006070465789968) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874309) (lf 138550679928886) (lf 57729796874309) (lf 57729796874309)) (node (lf 2072813) (lf 129751902421006) (lf 2072813) (lf 2072813))) (node (node (lf 10268876933) (lf 711654507528044572) (lf 10268876933) (lf 10268876933)) (node (lf 134702859460757) (lf 7896107267041817853976) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 10403102742) (lf 1728659) (lf 1728659)) (node (lf 7986913369) (lf 127554489745446) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667668) (lf 13087637548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703145) (lf 8264898036627138740254) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622395033) (lf 1130534360702631992) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178773) (lf 7305739405685070168100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3490121) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 810731499300257808) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559293) (lf 8265006130714777223212) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226315) (lf 3359103) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040452267) (lf 7084252369413516525592) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013063) (lf 123159664394326) (lf 119311039013063) (lf 119311039013063)) (node (lf 17248919785) (lf 1153035863346249742) (lf 17248919785) (lf 17248919785))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8264852999531353325596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 114362363281476) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 864790095440904244) (lf 103914386137229) (lf 103914386137229)) (node (lf 11584834534455200006170) (lf 7084360459103108497438) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 8707836070477622345764) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 8560262135479863541828) (lf 77978150488493595035746308)) (node (lf 352291) (lf 963877534855512118) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 9298167906335885885470) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 140754334613612) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 864777994168942608) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613957) (lf 117659421818926) (lf 1613957) (lf 1613957)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 123158389325840) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282405043) (lf 6641602569237720039448) (lf 12282405043) (lf 12282405043)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 8389566565) (lf 127553416003606) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026205551489900678) (lf 963859941058854942) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 7379508363183486566428) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 16510050422) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 17181573200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1135014321366990912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 8265006128515753967656) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 6789077433839769534472) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 1135001672419213328) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6051198666989325418510) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 900827138058944536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 98966247473176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 1130512367651176462) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 114360215797796) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330573028832560971784) (lf 963862685005930536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639449) (lf 8265042150715703230492) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 1130517866820010022) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 17181818990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 864796144030826654) (lf 7084360466799689891884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 12684992653) (lf 1135007169977434128) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484269) (lf 17181032462) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147990677) (lf 810733698323603484) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449555) (lf 1130511268676403222) (lf 16443449555) (lf 16443449555)) (node (lf 7986683961) (lf 17181229094) (lf 7986683961) (lf 7986683961))) (node (node (lf 237595) (lf 1135001672419213347) (lf 237595) (lf 237595)) (node (lf 7084382990303170461848) (lf 7084324430306089467934) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761883) (lf 1130512371275055172) (lf 761883) (lf 761883)) (node (lf 3211543) (lf 8781478931584518651940) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 10200743952) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8560181037701221892104) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3506559) (lf 25840603750407) (lf 25840603750407)) (node (lf 16040452239) (lf 8264843990133075312664) (lf 16040452239) (lf 16040452239)) (node (lf 119310502125705) (lf 137997836312584) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105581) (lf 107762072190996) (lf 2105581) (lf 2105581))) (node (node (lf 87421443301511) (lf 1008895937198424092) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 8264898035527627112476) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088509751603462204) (lf 135253084520516) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 846763051944411276) (lf 12080930868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 8264952079822667284510) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 140754334302278) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 9076843009546522525732) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 7969930297422576746566) (lf 1335429)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 95668786282536) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909264) (lf 140754334679156) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637881001) (lf 774711497837576208) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258185) (lf 130851279847436) (lf 7047258185) (lf 7047258185))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 7895981166252251250712) (lf 16308953267) (lf 16308953267)) (node (lf 15906463941) (lf 1130537656016338952) (lf 15906463941) (lf 15906463941)) (node (lf 16980549875) (lf 6789140491931134230550) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 774711505823563816) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 9297969746852769595420) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 2097403) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 134154915053656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 963880282359513160) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 117659019165736) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547))) (node (node (lf 900812294652502148) (lf 3309933) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477723173) (lf 963865983540641808) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639370194860933164) (lf 90169483231246) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268876947) (lf 963859940656201752) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 100065759117336) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 1130494775867523092) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 130852890460196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280507017) (lf 783720904101576748) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 138548935098396) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1130537658029604902) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 1135012667535654928) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 138551351017536) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493627318318) (lf 7305649321597894688782) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 17044108140563) (lf 864780749122306076) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 1130531059885998102) (lf 14564237461) (lf 14564237461)) (node (lf 7047159865) (lf 118759604551736) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302683) (lf 819750800632234030) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 8264916051025648255006) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056415) (lf 1130533261996294212) (lf 2056415) (lf 2056415)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 711654505045000208) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1153035862943596552) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 107212584452112) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433769) (lf 7379409281792660979736) (lf 1433769) (lf 1433769)) (node (lf 119310502109321) (lf 1130485978969063432) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908945) (lf 134150351650836) (lf 1908945) (lf 1908945))) (node (node (lf 118207768879239) (lf 783715955963707422) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505339063) (lf 7084324429206577840156) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 13959913552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606910140) (lf 127556637229126) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10551960982613777399830) (lf 963869282075697204) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1130531063778312272) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 1153030368606601272) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1153040265150922822) (lf 1335431)) (node (lf 29140078338053) (lf 12885450816) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 8264952085320225423400) (lf 12685058221) (lf 12685058221)) (node (lf 140752589619408) (lf 6051171642093026263048) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154468875) (lf 11274616848) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638012073) (lf 6125057699778824273932) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161207443) (lf 774708756306296856) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 7379481339386699038744) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027366541) (lf 16845471756) (lf 14027366541) (lf 14027366541)) (node (lf 16443547829) (lf 8560027923010472411158) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846103) (lf 819747502097350696) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772715033) (lf 8264961085922410414108) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 1130512369127571492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 130857453863016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1135017065582231619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516143) (lf 9298167911833444024360) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 864790088797028368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745223) (lf 7896107283534492270646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941739) (lf 108861181181966) (lf 1941739) (lf 1941739))) (node (node (lf 86321931657349) (lf 1134996726496591896) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859493557) (lf 105563317338136) (lf 134702859493557) (lf 134702859493557)) (node (lf 7718232147) (lf 1130522263658627092) (lf 7718232147) (lf 7718232147)) (node (lf 1112522164304265398) (lf 101166210285606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007061) (lf 864785697394393132) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 6715371534432717832222) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1130512370469748792) (lf 119311441666201) (lf 119311441666201)) (node (lf 3408145) (lf 8560036937906308562980) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 711652306021711888) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 8264961094718503436332) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1153022668803866632) (lf 15638241445) (lf 15638241445))) (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 11142112669538808283150) (lf 15033171984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 123158724870216) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958121) (lf 9076536752677232869390) (lf 1958121) (lf 1958121))) (node (node (lf 47832447000599) (lf 900827138327379996) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 6641539521041959993372) (lf 65424767508503) (lf 65424767508503)) (node (lf 118761350267028) (lf 11007123492) (lf 118761350267028) (lf 118761350267028)) (node (lf 1693417238545760312) (lf 134152767569976) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10478020865789331144716) (lf 1008901984982138926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 95668115193886) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 140754334285892) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 7969885242734605287460) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 810733698323546128) (lf 11342766217) (lf 11342766217)) (node (lf 1459221259681833026) (lf 100067235512366) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577798375) (lf 78074720927756) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 105557411520528) (lf 95668115988618) (lf 95668115988618)) (node (lf 1581229) (lf 6346436649659320827928) (lf 1581229) (lf 1581229)) (node (lf 8560262142083443769540) (lf 1130494775062216712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577896691) (lf 7969732111551181389844) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 864780749256523806) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 6715398554930970476572) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 16846094424) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652350) (lf 135253218738246) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 855771350710796430) (lf 1135006073083625524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 9298023791147809767454) (lf 2056347) (lf 2056347)) (node (lf 123160269340830) (lf 1044953871208480856) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211559) (lf 1153049060304551992) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p30485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e46087d286ab01e4254435186aa0fac1a8514d8bf21862850c07f2141452e0b985fd0b3145260a1856098af1624252418f881610142038c568317063c00e818aa28f451c8a48f3304ce3d628a4c26b04da3ca28a3ce431c7209a471a51459f663cf41958efaa28738a4724832b1c694506109804f045944fe21985f11e0944f61db83b3165544ee08c8152a273170430c513791c2205e4628816a26b199c11a45518aa2178a899c0bf01c1198e37f872087df1bfc3318720840b0fbc1f485fb040944c61bb8371080144be333814f046944b62248382a25704640c4512988de1a6c24bc8ab11aa216424b48b1907a22c2111c20b00760ae41115127829e0d3a892c0bf01f9448e05f80f88e831d843c6473d8e7a18d43a0506d83ae41b42f151218276116a41dc3e7109620ea88fc36b11da20ae467882aa23b1cec39c83810b2d446e1be859683db07540f651198bf6186288bc5450e0943fe02f90fea22b0d741205113803e190a888c10b1f15443e33d910d88de125a885c46f00d61262884c30f0801441e3fe87a6a20b025c3fac7f52207235c3d451018ffa22aa87fc46f092e025c87ec85911aa1e9a87dc01d004603ea87cc4d50976341287bce490e8a392a6a1cdc9064a350a381c6430ec61c0c2f1509387ce20fc474883091b7082c84982268f3b236c3ce88930c0d233646f875b0f3f1e7c466476988161da287ac46d09053a1601d80431d09124e2378492a1e7235442c50f186ba308a877c20b044543b603780aea1d711b432584c7090543a6192864d007e0892873c71d0ee943960b985fd040d413e225904e9e0b3c1430350e38912149286dc1d10872056c0fb50d78862435a862c71b0e2e190a3bec7290ef942ae3048f0588b23ac644c889b108d080e0eb8202851f15e484b87ea816f084c024866506860a3c11940b5816e004405a4d4780de02d23cac023003a17f407d4793801e1e543c9428180fa0a023eac609095b1e0c253c8e711210a1646787d4850311dc2c9868b0959095e10a8379050a0952043c05b00ba017c02c8057010e3afc7848f4105d6085486f8f7704ae1a347bf874d1ea609f41bc824e84af437c7bb8215218a095c7a983810e9a3dfa080c64d0445021e02d805d00b2015c23b80871a8e3ac478282eb0d1e040425690ab0bfa112c10140878216017402c8057010e3b047a182eb0d1e437c85590c51f0a0e047aa874d1f19021e0428083010e017402c8057094e1a3c27490c50502439486f90c9a1923b12140c68f218a13a4175828121933b0c3ab8ebaa18b085487144e988ee4312140c2150d1e0bac76284e90502432486d50e5a1561a3c23b8101030a12b2871c27d06f20952864d0c904a943862c484aaa1bf0854341828104a543761c0873ea1b711dc2748681095543661878384a1af102c22c50c982f22c1a417c8c1105d129e02b84a721923d12253c477094d432602b90c91e8e11dc86c84ad0d16435a86cc05721923d1c2c990d78e963d3286ac4df217d434e23a821300aa00b2868c5430bc5433e27190c68f93235c3e448bb91aa22ea42ac88f10a9433646b87f48e7f1bfc39f50cb86320f4a253c58b09ce129a864c4e9218f1a0485f50c58b16139c25550c38b121cfa174c02d0193076c06442e385d20b8c2005099818e03ea3f3d0990fcd430623b84a6a17f11dc25450bb88ee42ea3d2c7f10c121e9444e50bd8bd2179c63c50b7a16e1f9a85dc68f095142e610a8256a16f23a444850b5829a04ec01650b3826e051c01650b18d1642be23b84aca15b11dc34784aca15708543478256a15314dc29250a78a86158a3dac8c70f6942560ea9094a14b04bc42987cb91821f2a45ac8c711691dde3b08776a147235c42750a18d1e095284fc8b5118e214243cc8e910f142763e1889290272374409509ba082224a84cc8e911b1220644d8880a12f1e7c43e508d83aa423284ac41b03d9424e42a888f0ff5424641288cf0fbd423e42788d71159423621481eca1171c44208876aa11342243a887531ead42267ac87551f21421e7af8f970eae3e82842c7bf11c5420e47388d8a10323ac83fd04120af103c82b507d871a0fe4178507b81b607b283cc2170432100283ad07508ad41de0bc81c4a0eb40dc3c146cf8ec2109c3678778a0e71d1c3a28f90a0e3097c79d50578bd21c443b547a1885e415a087c7a10f82043a3eec8410f8723743ee47a38f461f0a837c0f7040941b608f8202a0d70cc4834c84110472374411506788f211ec2f15065860e0cc2831c76b024641863838560854b0c3c152505f881610245d842a5854a107c200505d839e17a40f0505ba082210282cc4210282116a82bc30706d541561e281caa0a717a43b5505182920732827c1d702e2080a826c7f30ffb23543fe504ba06e0f6a07fc0ff0036040244fc8f108aa21263d288488f231e4444f8626903f231440f50498bee1e0a40dc8e91035411e08c802ca08b075c10250438a861582820c8dd11b540fe41f903d91d21f9a81dc8ef0fdf226c3f748e791d2239a81cc459206f239c474883ea06b075406f842503d940ce21890318812073c22c80d3108e078c3dfc7a30fc511763ee88dd0f7d07ae0ea814303d5116e0ea81ea87b711741ed845aa05f073c2f3840903c140b60e885f1086607da306c50b0a45182e30685cb0c15) (ReplayFast.packedGroup 6 0x466e8b39174a317462c03782990161464e16e86df1e6d462e037912f036e02ba8b7d0c12239457625d84b11fb5455601c87929fdf1d3c7f7512f9e621d5c799511d9e6612ec79650e79e6212e47964fef8eae3fba844c5fb2089421e3ab8fdea0df03cc8aa823e91d30bb4344825291bb23747ef84b11fb1237626284b91fad235616e91930485233e3e5800e918f1a3c25548c58d0212aa460c199231522a6346911c84ab09f412a48a7842644ba241c46d09052296339916e914719cc36b489ba112421a44cc04523bd223e03691de911b01ac8ae488b80d6466a080c20b0201221e3b090e68efb17cc3be41e1839e07820f9c1d103e507e60e881f8844f082c1134225841608920f1c1cf03c507960e781e483bf073c0ef447f88da11fa240c46d0901121e23684868f430e443d041fb83a207ea0fbc1d103ed07d60e881f484870834121423b841a08ea24cc46f093108fe106823e847b083411e4885889a41ba24dc46f0935212e26591da8fe3212c3f847e590961f923ecc84b0fb11f1642587c490d3226c43448679136226241ec89b10cd1f5e44d87d6854720f4151479b907a1e6a3d8c83d0f6120ce44788328f33223c3cc4861911e21823dbc88f0f6d21964628864901b231440647c1918a1f02412c8cf1049202e467880a9073237441c479791ba1e5a435c8e910d5209e4748826906f230441b430d91820c32284c8c70a1121ce46388728a8323542a0483591aa20d23c7c8d50f1d189e454862690ef229c3134875914a189a436c8a30c4d174644685d090d722142e848699116174241cc8870ba1150643a8540906f21dc2a0450990d6142241ac8690a1120ce436850887cf20e41f34821906a0f9a407c83707cd1e5e41983e6861b208418642a3901e0a8a007c797001d1e3e3c7800e8f331e64007479b8f36003a163c065058d47ae2da914ca2eb01ac8ba438b88ee0e2a1aac47706a944d61099134a22f1d8c88b42238ca6088a887c06b221d3a1601f8e84a1cb075c87250e984d243a2274c07d09d104860ec81208e0b1d8c38242ab842e0aaa129c21504a5094610a825083d307540f441ef83aa07ba11ac213046908ce1098232845f084c1174231842608c2127c215049d1ab63b286ac8eeb1d843ba47738ec21dca255c477095508b6109822c8403075c100420783ae081a0ffc1d703fd1de63b08778a0a7105c82948d78d16235a12bc07b04ad031610b80c4a1bf01dc86f51e980ca01ac76843f587f20fd41c245958a8616526a3c27f1a8d479e0b4802ca3cb0a0c85051e380e2085413f82eb04a5478627290bea3bf0a5405651dd80e642ba8edc041090947660a9802301c1475e03991d58d0e42fa85dc4ef00e642ea8e9c4ef08ee16241c551d18bf61722152c44905491f8e3f183e7113620e28bec071050645f2403c83d100d0dde131837686db0db42004483807a120a8e7c46907ad473632086390e71472e3428738859f0d5c1675101a2021a6a8e4c66d092d471e02584f722b11f562f787d4892f11bc24b51c5815a004c07e51c38f26216a8e0c21506f61a341284255842a0954129836d05c545f610a917c98af1a2c62b448588da192c24251bf84fa4282444c7dd08a51aae2378888848308341204377841a19bc1bb40c58d5603128dec27d06f20f5a8b7c20d058e0b748b751bb85aa4492850c215214146e601981a3013122262b6849890fb174443e88cf111142861bc90a08187030c2f151b786ae1cf28bec68d22f946d637f91b38d1a1ce2458c7b111621a6a8d8c1170332059a8d2c1bb234946be4038627107a22a246bc47700fa164c25548bd8d46228636b8627117a235c450514f80ce453a8d6c681095311dc03984a8a357110c1c351a983e206223dcc8d50f7122fe46388bea34f06f48d2c047016520c6474883107cd468e17e80e0a343107c1a942c5841a0d5c16283bb0486467e16a8302a33b125404a46218c42443224ac7b1107a218c2378494a3370d6c8ba5199837a011c05751978dfe1cea8cac2152141464e8aa80f2a32306c4059518f808e02b2316c6a10c5a1ce28c6c683050e445627c9114a317010408b848502ce21343e6c8d50f990dde1ad8240813b083404e43718d461ada162c37106ee0b128c4c11702cd437e17590dea30f0b5407e515d88de0d9c8ae917522cf459c43051858a32178a870c4770cfe13b487042c78ce64432062c2e5058e0314155518391ae22843135181842a09528bfc68109c6445632e86a08cf3083402e809d8cf2445204dc09b000202728bec37b04a945ee23680370909440e3e187e8909f440c4275179806e16728bbc6ff0e7145d6106867b0481095e3418256a2e711bc1678498a2e3163439e516f90c2459c11f516d85da437a8b5c1c1052a02d2167c5670e790b1616782c5080145a6851885aa2cf223c40248598baa148a2c3c84d11aa216488645818b0e16042f15165859e079c899459d88da1954242459b8b36174c2ce516380fe42ea8b0c5b922bf150c2cc400580b6059c0028098a2a30d9c8a8515d8cee15cc24c515b915e02643d7c88f0f5d45660db806f01650e2e345807309550e261c483f30715455e32d86a0a1d3082c8745151841a45428aac8010f77231c3dd5153802206228a8c66f00ce0902252c4770949453e1068117032e0d6c12081671006)) (q (ReplayFast.packedGroup 6 0x27c257910f10b621743dd867e94e306d447acf330eae3ca246ec5a1013e237427f8fdb00e61d2c8588fdc91bb027c2728f2c8f270df48e742c587ae0b141ec4115a146018c10681f10312062c895811506ae090c076879311ba3a8c0208e8291bb464c01c8efc8f7301bc0da88991d4e02ec07881f1031244ac08a87b91dfd223603783f51d5202ec07881f1031244ac08a8f010f7300e43cd473f8f8640ba33fc063041a3a1c05d80f103e20624895811522aa3ba21b7c36f0319125e033837685d311b405d9193007a0ba442643f5808a02b21aec86b0fb50ba63dc878f01e204548d4416581ca0592140cf2906ee3c0a04ec2990139039e27b8fd681531a2c8bb40a38b621694538409d813e028c12c84af052a02740548fbf1f9648447f084ef05d23f92054c09d052a096404f84af01ce3b44769835b23b602a476b40e7813a027c05180e7050219a433690af1f750a0614a8fb705023ee4325806104b212bc3ab8fbd09de44a47dd428189ee3a82073c29504b212bc073828106ba3f1c44691db236e3f4a1aec0a309de3f24174d0b106b90a06337806104b212bc1bb835b100a1ff443088ab221e1d5c14084ef07e90a061748fd881cf018414a8259095e139427b80e71f8e3f2444688a523b63f4c7e783570d0a1d4439f8fd081cf01841bb880510c2443c843409d852a027c12c84af013a3b4476d8ed30cde02a476b91e9092e2372054c4ef2429027614a8259013e12bc04e8f1f1e2a3c5c33780a91e36443c87988ab01ce477c78c40e789ee1d5c78e40a9852a028c8588f20813b0a5404f80a3015609642578281015202747f08fbf1f963f6c2378065221e083433f91db10b6218c1ab8807031a08fc08a81191e0201043c980e7074629ba04ec259013a3eec7dc80650cda3b74886409d84b219fc04e8fc721ce3f1204ec06304b223d4120809d06ae3b5488790f31156477c39e8fdc9dab1cf47f148f5900a1ff443088ab221e0fd68ef8fd681530a04054809f1e660a5412c84af11ea3f1c7db866d221e43cc455852107ea3f3247ac4f711ea3a863ab8fbc91eb13dc12c84af0cfe1d5c7ef910f21e622ac2908fe707eb191c34d4281852a027c27783f51f920a041ae43f59e661d5c3a682811fd90ba633782410ffa3b62054c295013e028c0558259095e3cbc05488f51d423b5490d82e91f76480c7dc42e9841a0ba41fa846d1fad486e7528e9f1d46484e33690e7a21e3b768798ed99156477a1fac0bb00c619fc1748fd7007a0fd276ac4af04b202ac47a84f70eae3aca750cfc71f6e0ba47504eb39fbe3ef41748ea691eb3f847df8ea905d3018c05d8107221e476c42e83570f76062c0f880f081530a5404f80a3015602a479784ef09ca0ba21fad193109a1ff43c78241022a0d5c0c642e988ee23d475981192256063422590af0502411431c83f50baa0ba2759cee91e52069479848f5a3f211dc47a8eb303120634016844b050241141fa85d501913ace08c811f0abd237634d91df0c921d5c76a8edd0aaa3b6204fceb3013e23748738f02a3fb04f40905193807a43aa88ec6ff2395439e8738b4497eb2fd4601815b197d2fd60af815d17e9439e66e815f02ba32f49098c009dbf0fa41c64eb3813e02d414c911c9d5f175430e467f8cde19ec7f042878cfe1a8204fd1fd0382464c7698fef11ba439c04f80451d5e0a1c76d874d1dbe1a3439c87530dfe3b72757ceb31da2064c76b81bd03823b4c90d8edb05323b4c1ad8eaf022e3b5c034910f10be1f4c0b385731dbe19fc8ab83511dba0ca46525193a3fa3fbc873809f008a237490e81c1050e3cb40328f031e523c9c1ad910f0cf6218c403919304854876022921d243f01c413f80b0a43b07047968f031e523ccc793921b86b6098c8ed52198836116a90bc44703fd48563ab8ed8a427112c0ff521186b6476a8fecfef21ce47f2906c3110241439e79790e7241918b633f862ca3f7323c0b18c7e850f0a1c03880b0a1cf3fbc8fd81bd21cd47ee79791fb038215541a885c31dd23ca479c8329195e14bc561520f95860ea456951fb9fde439a04fcf2f013e47ec906cfef1e5a12c4795520b8abe48262ed8524a40f175430c4587807a43ac3368586a40b09fc03888e8a40719b4032803d0b0e43aa790cf1f1e2e1d3479051ff8fe2174204fc09f23fe06f40e0855506a232947948ee906523ce28ffcfef23fd48062fd8200a3ff027c8fec8dd22de33728c5c0bb0f2545be7968f310ada3c0a88acfc91fca098c7de4fef80e643021aecfef1fa61d2c7e5409fa23a2374797916f013e01c48c581c123f2445433f835ca3a319f488a518ba2de01cc873435d87123ca4793835d159545be88e829922de07042aa91150cfe3ca479d87491e7145be88e88c521cf439c797511d9e5e45bc039911ca2df45bc797515d8a1a03226cecd9d1b3e178a83ec44920f90d761ad835d1e41188631090f491bb23748c5804523f63cba46ec06f22ba23148c5804b002a3cbc46e81b70312063422591d120894576797918b009601148ae91fb95b247e675b81071d0d4576037915ca3e7423c8ef515da18245747f084c71fad462e037918b23e602cc0da8f28a3e7462c8f951f7a3be192c02088ad23eb428c87a51f3852a3ca28f8c5a50b622d1a8f7d03d03ed47b6336910ca3bf192c34d51dba21e) (ReplayFast.packedGroup 6 0x49f62f2908aa4f7152c0905279883a1e247915277883a1dda93ac419079211aa939c077049d49c6388875aa4df235c4638384a0931104824526d8b86187a935c825065d49a6206821d075a0cca933c14103dd49963308230a443048c91052638f121dda930c75b230e1e0292fc07b049d4976330822ea4b708e416f525987ca0cba92bc41b08d5495633286610ef1494e2148776a4a310a40f5524f87be0cc2926c5f90c39492e8da8840a493091c8965247886a1152922c435244b17cc91252438e52490621a8780a47f22042bc523d91ce48ee2f79168a47317d4473923788824892913c427244d48d6187834ea4671754293523191b2239c917c5f722d148b682d876c83f710e42fa81630e5a07ec1b5882b90561faa915c5bd0c3d48a62a3812091a7212446952278f0a4852912c7290f01488e2a18596a4431c1c1a7436984720da290ec12308b532fe394872b197d481e9038526a43705241a752158d921dda908c8e310ce1812901c72b232645a28f4c5fb209d476e2d2860aa3ab11043c0903b03f1473e34584a4a38704a40f051b791d646d6820908aa353053c22d5083a1061daa8c9c75b230f1e7c476518190d223ba2a7c54f0bc545f61588796a2df1ccc3c0516988761cac3c05155860e20c2894c5f90b6a186a440c88111dd12a634584a8a23b1994117511580a608b2883c1550e460e1a87ec65f045d43b6117822d0c52004412950dd80fa4302791c443078611aa72cc7c10fd938c67918e3100d601a47164e319e4639640338e309e47016c02e805f1e45433e02e84c10cf6026487e8498a08f01d482350b18cf608fa04dc64d006a1ea43d390cd0ffa040411287b9081a0a7417040878132021c04d42e18cde01743dc8241060e10dc3cb881d05c142b603c91d4a10f02a43d34fed9062204415f4feb809e08c27f4c46108011fd63fa82248523014c148480f8cb2203a7f3c5fd20890a96333805505493f960298665069208ca7f1c84108ad3f8615584009fbf00dc04c4fdd84f242827edc289068608ca7ecc0310cd6042c2c1c8b1012d15fe2c1857f0bc5223644682249faf0bac89247ad8f961eb27e9c2dd0f71229e45380e09fa3065404c4fcf8cd644a2148c2910cbe3f361a082329f9301fc8674fc7864e195c1124fc58cb243d27e1c50b0d593f061878386911b22340974fbd8cba13d43504fbb86b6308a7dcc07f04a93c8633a805d02120b7404b9107047d13b634084ed0d413c7e78e82550c5208cc118833505860b8c2008373049d3c76164833b04593c6e34782529e330b0c20042c780b20b1c87e80949e2f01c40594f15836e43b2780c06d017e1aaa77fc041064a089277ec06706b6090276ec66504653b6631490be9daf05248214ed582da0482753c06f036a02ca149c293009201c47534eb38cbe08c2754c5d30c313a9e341865f054b46041298233054a08c2752c66704653a8e02584f301613a8633382309d3f0b2c1184e8380de06d40564a7188de470c31048f5809208b246ac67511a92376866839704492296038827f015913c603984f1016122363e587f890e3012c27c80b090df108422d480f808643d23dcc66f04ca08fa18fc7a90f4e43343fe822521de08fc120840d063e0a7421b879710520daa3c9c05d04ca46e2355c67b00d61ff48c3823e8cff00b40bd80f88cef47cc8c9462180d21aaa2c3c68d21b9000e0018eb686ef00f41bb4533902e203a232c6071072224a1bbc53310e221bc85190f30c410ba6187834a822b1a3412940f18552190a04fc1210059000e001809f1e5e0454174809d00ca12bc8be8f3b0cee443442d90a3050601c479980f11e6213dc0e08f2b23260fd474342e9800602747948f330e9a1d4c79d91b51e710b168b482c685030cfc23283d881e303c4799411580063cb403890ac81e323d43a5917d1e75039e42680a9a1e6443a001ceb70006027637a8f3c8007027404f80a90006039c0788f271e623ccc04f84f7095e3cbc8878863100e216c33d8065022a041c7958f0305020ddc1628f28822b027c2578f2f221e216c851806510c6201c27b8f2b232619ec08a8f2905d20b162ac8d5f1ac23a1c79c87451e763cf423482c485d33cbc140d0a31dd20104875411584c6476c1d18a6081e33c9c03284af221e218c4038f3103820a0479940e7813e039c2778f2c81cf02a479840038152027404f84af1e5e01bc33f83f523f2039c03282e900063efc2c38e9e8007027c23e80651e5e11bc03783f523f212bc106867b221e216c42e886321461eec403888d022a03c400190ea85d30ba47de84f71f710ba6032849108de01bc1fa84af041a19ec887885b10ba218c3dd8807111a0ba427b8ea3022a29c2174ceb30f724452073c0e71f7613bc7de40e781ce19fc037820d00c61e4c2778fe105d23a923c9c063041a3f941748ea681cf1e4c27780e68f273f7c2728fd88cff12bc0db81b51fca3ef488a8fc90ea619bc031874d1fd63fb488e8fe9114a0b747ef823f09ca1ff476c8fd8815319fc46e809f0b4211f427f8f330ea21d2c79d80a91e7119fe33f8f27013e168424884ff095e1e4a538c0bb01e11e4e79987511e72156c887885f0fa6124403285a11e661d2c781916f1dd23cec8db91b08cff0274538867f1f7e1d5c3a58fb71f821e4c7e1467f9e5e01bc1fa91f908de))) (q (q (ReplayFast.packedGroup 6 0x4e443e19041260e414c3b680bd0c9e0a8a40dc2fd1035273603680b090371d9c3c693631ec508ae205843124fe435c5bd883f108217a440d87c32082488416f81e10ed61db41f681230e0e1abc7e1835104562732087c10f0fd91e8e3d18818a73b4bec63b539b97ae4bec5b3539998924bec5c45385a70a317a9cbc16924514e5663992fb17694e4e2dc8543229122e6047869904e91a96065852685471a9415188b90d6d4e46420883f039e48841828830a71f10f40fc53618bd2105c9c481e0a54303dc9b0414b82964a8299ac0eb087a4cd29c6cebb24e63cfa9c5c2391e7d4e268429052a70f205c3f05385a5f62e7a4f0c489251927364e68643053a27829c1d045017e4cfa93fc43121ae0a7493f883ea703427c35b537f8272052c016537d9d420d2a9bdc7dd08b14de681f8458a6ef10cc1da92e3261d4dd63778526a6e71224295537186a23a842b251278842449a9b7d03f03f14db61d983b5161547de33591f6a6d710c42198be2a6d34b0c1015367873a3d8a9b2c50d267d4d8e662839918714d8607a802ca0db080c836818ca6bf0c4c38249cd9396273432147d78fae211a9aec31100594d6e244932d0ab94d6620a85e925f642143b6535790821f0c97d5355818e02fc29253538e0e0d4a9a8c50b0a1a0aaa977c5e125de149a078d07901e210029a7c433085e2fda759c04f1d654d1e2189346a69b4bec9a5c7dd07b54d2611c8eb8a68f10bc641534588ea11dc27f534381d607e29a0c0ff1d9e32440758c08a67f080c822807501f93c6620f83351e31477628391dd09fd4cf6038824ea67712242915339891217142b25337829e07ba826c225209a0902943c5c5250d4cd62fa81f8a66710cc0fc53319092116274fc04f1d3d46a621091a8a65f058c2fa81f6a65b176c29152fd883e053c06fc0df03dd4bee2f492989fb30ec41ed46db8196043236cc6d90db6190a78fc4d51fb10dde258837684f309e478f48a780aa229a973c4bb25f541be031906ea5ab19bc97352d380ba4b52967c4c125a500ee01d92ce9f731a3c7dc4fcf89763f3a94dc65725f9443602f910ca3ab150c94d41f58bea07d2049c0330125470e2fb91d49fa7103c8e140878062021a3c9c4d70f253f1602e8fd286df00ec7e2411d823a0dba8f8c5ad23e115062398540906f11cc41b430d84220c32151c20f054514262388508906711c4419483588e220d298fc5f7263d45be21d916ea60f105c9834fd780ee3f5a858c06b21614b2633292c8a2f313348bc459d808216722c3c58d0b0d3c761448f1c98af11dc62b5165809a4592995c447211141ee0ea907a910b075c4425329883607aa750c0551d41498e20e9262918f01fc463513580aa44d2992c441207a239c9925327888e4aba992c5f7263e07dc39181550b31496692c82baa647179c20785b10c0e4274963532188b607b405f90b4a63f11043c05221882e17a43e1904103c24884829531d848a44b28b7c5f322dd4c6e2f984350e524a0c98953198a76185a98bc5ef0c0d4c562f685e70c0d4c4e1da83da851f0a3c0fb531187320f6a467c0bb0072233a987c5f502ba07da986c5fb0f161872985c607094e1e0291fc5cd0b9610d4394923f0f014c260b8844b07054c1e2f481e2a60b01241459264a607145c2f147b980ba1ee2980d0a3101d46b627c91aca5ff162439e52fd8656089297dc06b1f9d4be68518484a2030a241a7423fa20208fa6becd6f1afa12cc6b951138042444a77fc6591dfd432e0c990ca85a3013c16852f780aa499297ac179038d4bce0d880ac85a319841688230a3f70b748fd8bdea4cb0b349324fdb8cca3f6a446c657065622323dac94d01a626da3d5c7b50f5543be82690eea21b12dc88652f1808a02c2882d10521dd4bbe2f081d503b603840288522a5db097404b46778cea131c12f8676a5d70d042b0506f85ba19d483752e98bee07e2973c64704ca1a6a972c5e9082e1db2971d03f08ad4b863778d949e3701fc78d52df89aa19341358fd8a5bb205c42252db8bee48bc81d90da859f1ff48799175059e1262467c8cf025d433e0ce856d219d36066c08d6e8d87014c36152d980be126296bc37b0e754b4e02f826725a54b5613092d3834e0262968c72b04814b3e96782228127016c0ca80929b0335cc25a8d80a59f1fec3d78086a53f17c494f51898ace0d5c02d819523114b362c48386a59710cc22b41f582ba07d2443c423110d0a96347807f05494b261a1822e8d7f1afc3628642a58f179c8e152c5a11a013494252c382fa060c01652c18a721b1c2a185b7091212742ae860d21894afe2f781cf0bce20e295ec5430b3d4a362a185b70abd1b0e1a4928c8d7b1b0c35e8642a57717bc91d84a70c0d4ae622585fd030a080a95bc5070a021a0485752b58bce4a62959c44b02e207fa958c5fd02e60802957c5fd02e6080a956c6c70a514aae2f39299213a181a954c5e725324a9e84e86088f8b1f1444e52a5811e044a951c1ef0ab614aa24ec69d093a13fa950c0db03dd4a7e0fc929da16e181a94dc5b9250d4a6620980d303c54a5e8058e75096e406294ac4290ee94a4e21492918eea1bbc3bc528f904a49a2946c66504694a2e0a181e8a4cf108493352898d8e148a91bc5f5246d4a1e0a1855ea50b10a422d5283a06e1e02940c5f90b7a186293fc81b05bd) (ReplayFast.packedGroup 6 0x4bfc7da4c8399962ce6a1083d686c72d040458c2e866f0fd4022801b01c108ae8d480cb06c6508466583c7088e320c2348e4d16724d0406583632842332c1e38447190611a4726936b03ae32441158337066a3bec79e8ced0dba1bac29086f11f5e3e947b891f71f1d33b666583351e7a0c14648829d1b264d0421f8fab27060adc2fe88310e7a1f6c6768fb48457365c9a0840101820384008804d009e093c1a9822b1e9d4dae58c808b18292ce659c808b184d47de264826b23ed33b6396934319d908ae383822a99074f1c03783f486c74d043de83cb06c64dac64193b486c7321c6338cdb19762ff421f829d082a0d8a1e5cccb26820f2a3decccb07920f1c9f393a515f61ef45fb872b047211a47da91c11e9d052e210814a96f72dec624422b845608e49c48b6ea843332c9a083c907970f2c1814881910215d2a0fc40708b14fd63f5828503553faea0e8feb06954ea638393a886c70744075881b23861fa43f68797103e0d8c16f4c83a6d6101c22c883f207a320c9fa8c0899072f8c59290db1905441e2fb8441207a239c8834b7b887e2deaa0ec34b0cca0d3aa0ac44b070944de89b876e87cf0f9c40d4ccba352332a9dacc6718f2102c72b903f27690f9e3f783e6a823032c84a5403a6a210023dec0eb087e4fd49d287bd0116043257dcb3915f61cac9b1c0eb2385396672c810c99972ed40e78ccb0846500c64893fd0826034c14e9363282a5042a0dc8ef0fde4c3aa0cc8e7263d0afe9c382bea73308dc1c24ccb976a33ac2f48ccb273240cc9fe5399a682102464b9399282f1f0c4208e57886a1162665cccb19a9061e03a81869997324420c81cf28064d04a0b8c791cae104c14e9411060a4d8c6658c79053a10dc418536388261f6c40881df26c60aeaa08c413069a0d3c10d81232821505e6488419039e500c20b93fd01a60a7497d87db0fc2205c15d821b069a5056182843f1061504e14e82baa8234f740ef536382464d8aa07c06d015950367458ebb2246502e0089132a813416c82953fb88324feaa01c71d2805501e223904499970c3c6655405876e06b2a01cbb527fa1c1c9c48ceaa80317f40c28206a7ff1a2c39d53fda68231ca9fdc78708d54fe63df88eea7134e2497d53dda70e0aea5bdd3b50fde23bc5bd4e5b8fca4f7222ec0d308b9094e12983869caf31e40698bba9c9f395c72782691cb54fde2ee855ea70b332c9c28bf70fb610fc9fad03d10354f369e68e391e7e09947ac428f8bea0a3a9a0d3410d924d0420f87790e3a4d029f6c05d04814ef69de93ed185d4fce12f8f3e817b02f466a53f182ea49229f7c44708d54fb61d083b716714e7e3918155273d4fae39491c2a7d3105c82e53e799062f8c96d8b24a69303ac9a44e338e66057c7195391888217dc9c89048a7cb1ca466453e3896a39aa9f0c30f07054f7e04685b303590a8e20b85e905454f0e06593c2a7bb23943b753db840601d482253d9a24a07fa9d2cc27274a2f1c39591c2a7af1e347cd53d59e8e1bd47a753c9a78e3a0c0378013002a4f240c642538d1a01dc12953d380da449222ed30708ba04329e8c5f5088245bc0b19390a79f4f3c13382611e4d4f3e71b825b1c694f369e6826304c2390a9e6cf4704da38da9e5c43f24494d0617f9340a79317f499f53c783fe471603691c4a78b09a479353c38f7e4c1a9a0d34119a94f061d08f3ea68311449a053bfa66223929b6c30506a54d4e04685b3035d4d068d49340a1b717dc86d534185e610d405e93bf26822d5c64b9313263620fc676903d2572206c6075341a6da4efc3c6838f086a02f420584531b2a20fc81e88e727824d0421a838f0816114c42090410f86365c187841f2572112c78c935326362ee29a9d05d20a6048c9a953c1964a206c9128afb25722d4a9dfd36d017a0bf41eb46bb82461aea9b6c78d017a3d8c17e936ca77b4ef41d8839b184d4ef659c8399161508ae1158ccaa777102c3b553b98f1a3d8a9dbc7411b2d4ed65eb881b189102f605e93b388461b1c9d8c71d0ef11aee06581de8d7322240ef46238d76188c35c53af8e3a1b3a9d6c14906a14eae1df92f4817b02f467553a984360d329cac6c70eed08ae61f8239192d02f682c80bd04560e3c205843508ae21043e182f3272908ae1c783bf079608ac205843508ae21144068c39198a324411c8cdf0d32023c139422b871e102c21a8457108241040a4883f11ce0efc1159338a74f041c7c753a5983203ac5e353a38372080a05ed05901794d9e205843326cd2dee5bd8c5ea74305dc24f859aa73f4c7c9c8d03b03ed441e98f910703ed02f605e9390a73b176c2945391886a102c9b3c45910821f0c9ca536384360d429a1d39d177149fe1d983daa3cf08649ae477f8732284205ec2f301790a8e3b69085260d08ae383876b20a6172c8b48b9e817b0a8c05e840b086a116442087c323ce416421a840b08b220fc81e881b10821f0c9cd840b086a116441f88e7061e112c9848171046e08541c387230d1a1e043bf85eb0be61b4410380e300ee49fc1298c770e6a08aa05ed05908164d0c5c48435017a11629a1c2a30862107c187840b08b221049108bb4a3cf312497d905917110a8e82c82a296f748bc5eb481b8bee4d0a151c81b268e102c22c88410f864e143b3878d26cd05be0b791e6817b17a420f82ad1082)) (q (ReplayFast.packedGroup 6 0x39fc0858e1c9cbb17c494e81f69ca710cc9b74e5198b22b249558b989c9f394c72e8e5104be09ac7274e5d9ca609b41318e4e9ca339441328fb69ca7394c72e825b04ce393a72ecff104ba3972729cfcb1f7e0984729544f8b6216b45834f1f8b1a080a720ce931f223e0c7ca8f451f263904323805d1e3d513621893be87f30fe41f68352a89705cc2df859693b303ac4ec5449884207549aed07926ba1002a23c707277f102c9df93baa88b182485b81f8a8874b8c0fc5441887a4a7a5f9cbc107422fcaa1fc675229d0da621b8368a87b169458b543b8b5e023429784d8913f10d444f9224a6d74dac84554399d4249748a0852aa86f16ac0ae93f5261d50ae3328720a6d3509c9b48642830f01d40c440f981f2061a1ccc399184e307c1c88c2e878f004c1e340f98046007407c5369a226009c07c436b860e10e41b547eb843a30ba212c1cf03a22d9a09fc13f28550e9665783a518710f962fe9368863b073c1f2831d03c9037e21280de835306a43f581f2a86b0f447b1481b887e206aa19c393271550c62fe915ea85f447492e9141226a44541d8542d880a0cc2a15c0db03d1506e202840718a946be10691af04794e7e20284588dff465c37f939a8e071a2c38153658baa4d929ccc29d081a1e5a98ec0e302aa41f240fc44128364892122c449048a11042fb931d273e0e123f6c443078211aa190c8130f2e0c8415e42df8fd21fb43cb881f060a4e6416f5215884e48529fec54327f941fe207907ea8532104a055335a2064cd2a13c025003e03e2a12c55f07de15828aac43722a91c0638087208fbb1f749d85423a06e48ba64ed423193a328aa11c3a9072e32eaa10c307065d41d621a9074a83b4abc39e5417872a0cb2a05c4052761500635787070edd4ed620493b4a7fb16e42b053f3874e22247e9443b82be10ea9c1c5e927054ec621a93b0a7cf1b1c3b9526b91ce4892410d26b10414ab623a847919964ab29f2c24920f9424684881de8e171c2c3898626a7931a043214c9d873a32729e3c0e30a67112ca00431d864a0c7429982ba87cb10341f253bd848a41f29dac43520ff41fc42093b18752115a8ecc04d23b1417620b905ca23f1f8c0ef43e58fb61f84418881707ca0c6c15d443b88761ccc88f916e824f049c095879a84a74acc0b8825326114e9e32f8232a6e714e49b95383a706415a82ec7c3208241741949052a74b011c0a9532f88724cba9cdc6290e414e162f491b7245d3a963e181e090570154752436b82c617d41b5882b03ed196e32d872087330e6464e83a519750e661c9839919454e0e47187bf1fa54d9e00a801d0159396e2f484171cb64c1a9abd3f31eb14d0e23d84750ab94d0639593e4a5d3506441f40bda76602f2880c40705793fae88083529df71cac8c94ccb804e006407043638bee11040fb422b88464ec2022c045243d03a622092e8817b33ac9c280e9045602f49a083bd077e4ae49fe838f0f1a46a49e388e706c60f6c21a88410f8648949a1436386c62ea472680d3066e3a725a0c48f02a2157a1d8c5290bb6158a115cceb23523fac9d2822b276a0c3c0748ccb270a4d9c5a082f726ae0ec40458efaa6af10549ab8b6ea6cf4e1466a4feba74a03a49da92b9270a4d049c14efb9c723d8c1fa80ad00961bbc37c852a96f74acc17593089003331466a839b169d0b9e2108fea85cb2dec024834a81d333ac9a09385017a4ef43c680e917ae2ff420a8e5710821f0c8d4939a81d336549db83bd077e08ac224830f06ae0b5477d842108020b8c17382e51e9e3ebc767867501d2090c3ff8801214622fc36b86a31f561bc47c7810702123a7472682d10a4202d479e8f71095e203a77dcd95276e4d041de83bf0456112418785f708824d9c9e38b41207a239c97481f7263e0554391838d05c60cf477d8195033239347cd80b5066e13ec9d38e9ca6cf4d9c63353bda70a08ac05e8449061e4d048d493bd17ae2ff49cd8415282d4ef69de9107278f10543ed883f25f6395c5d453bd98ce102c2198459220e20fa7f5c1411fd6499a05ed3b5270a02f411582f707ad2d0620a8b4115de4d5e9ab8e56a76b4ed417b822aa76b4e949c293bd27714e9605e938585f208aa9c1cc6716324c6c63b536b8b9a15e28aec2a701b2457297fc42f08a547de06591f6a493197c32d8350a3ef048c0f747eb850a1faa676c4890abd332e0c092489907108499b814f1fd52dee1a5941d04612ce62a185b715f712242ae47bd830205ec016422ba682332c11583bb077a0c0a1e5ce431c6e097c71a43c7802203f219fd40b224908ae9d98ccb04560cec20c833d067e0f1c12c878d1e7a3bec7d9803f0cae4a6c13e8297052a1fcc3fd90cd1e9e3e9472687fd0f5e22b402e866f04821e4c676869a878f332c1158419167108ae9a08ccb063208ac1e383cb0f7a09643c68e9d04fa0a5c14a82891e9e3e947268f3d0cde19340858031044a3e3c86686f1115a3eac34d82b9011a2c623decccb16720f1e115934119960f241e387bd15f607b45bd936b01a62bbc0458b6e96f7111c23493c91c992bee2348e9c8f7b332c1e493410f7a2dec9f380d315f642549c292db16cd08ae66583190456320c12c878d04fa0a5c14a82891e9e3e947268f3d00ba19bc3268035044a1fcc86687fd115a090434d84d719db130c3958f9b1f02) (ReplayFast.packedGroup 6 0x19bc324869a8d87175c10984750eca177c1ff86670e0636fc3618d390066433c2aa8dc29a4b133c2618dbd1b7e1a2ca65488b851600146808da900ba35341468dc504b20fc41fd9151100a1ebc17e888b09ae133c6e18dbd0aae522489a488b8e8a37243618d3900663f42002c28d04b200144458d251b66355c02e8679033620143d78d4b1baa00dc04c8e01899237dc6aec6f91c19352e14687490e9e38242aa8e009a4b1d34002488b851a0a2c3a68d10800b0a341fd83f707060a2c12c8763000a222c9ff8d18911711dc3b285df0ec60ffc2eb82131a4a36cc6a58db900b6066c345870329961d0c3328dab0b1236dc6ad8db111161ea2692c05d10c21a2c7058d5d092e066c40287af1ab6377469284d71c0e1554a704d5b899e3f7a430c05d08ee1d943b182132996190c332886129c21d0c2c487630bae177439d859890c321843b18d571c163754704819b0e8600dc04c85890f523804445d0a322f121863b188611c1637543a184cd0b123802430c76309ae133c6ee90c31ba5001614683fb07ee0e0c14582590ec62184a65800529d2539ca5f94e50e8653142b3888b0986133c6e7488b851653b468240059c621d8c002873b1a31001644580051ab5222e3b1873b1ab900161ad819b000a222c24b8de4800b1d8c40188050fa61ebc00280990ace00dc3a18ddc9ab71d8ca694861851638c414683fb07ee0e0c12c866910c236cc67f8d4b1b5a36e42618d5b0f4e43cc8b94d5b8336130c04380991a4200cc1658d370d86531a430c28b1c620a3412c88610d0a382c68c8d5d1bda130c24b819b100a1ebc692c08701321d4c69280331c2a0b2c3618d4490c30a2c718828d07f60fdc1c1869110c20d6c67b8d570e7a354426186690bae17742b385970932216c85187531ab615546a78d418c9645ea430c669051a0a2c12c85d70bba090440188050fa61ebc430873d0ace165c6a08de51aa234148a7819b1a7a001426785571b9d35061458259093253b42618d57297e453c2ab8d40a9db0a2c12c8d1119ee12d48a78d030aae33d2a75c729190153a668c8ded096e3772a73ccff1b5a12dc6d54a0f8e52283aa72d4e51a1a378c25b8dd2a9cb539468184c11b9d539625984cd1a09538e6e184bf1b7d5306a608dcb29c31d4c70a54c18e9a5302a6fcdfd1b831d346e054dd8e9a36f2a6dcdcd0e9a3862a6cc58b21b9535ea6b84bb098e373aa6bcde1096a3742a6ad4d5096a12fc6e954d59bc6132c6e754d38e7636e2a68cdbf00d636a2a67c6190e8153363a6874b1b85532e3b28763042611d43338642a9931d3470954c78ea636daa62c66d0cde36b2a61c7570e96372aa60c7451b9152fe6f28dd5096e3442a5ec64b0c92376a3bac41d0ee952ee0388283016109ee038804904f602c2a5cc41b03dd48269048562a96f0d048a0423f8cde08faa55c3cb04d6099479354a1886a1794a5050ab886617c485554458be21794a2252ff873a4bfa8c8c5fb088e080a80fc0370ca243d246dc65911b539ee0378047232139a67348e71200e133480f4e699cd239ec25b90129cd312cc2608e68945352ac45b477f93621dfc51452ed806a4bb2a5ac2cb1d413ace1658eb2a21719ec88554b39e523cfc12e8e38a9630ae472254afa6f640ba941c4350be64a0ca3154ad8bb61572978d48525e152ae42a848691b7236c24343e5888e0f92a54c15b087239723bac7890ee9410e2da9042a94f17a4302909b20a552969f4910303ed528e7e99103261d10ee183843aa943102c98b930b11262274820884927761d2422b521b861e0efc90d549f88ae3ac4305549d883a1e1c9ca549b87221152340c681094952663058eb127613f0e2f38a848e3710141d4889e8d831b047e146cd8d9a1c6c3bc54978bda16943035495881e07822bdc7290af5524e21f930aa59f00d49675471881251c2a48c41b27dd4e5e09b9396a53700fc94d52c7881e4b1a18fc03f063d0b8613282e08137099404d5259881a4962538c06914e119fe03a867e918311b4460526f80fa49ba444c409111112b62f784ad0c0d523e73284c71cf150f62d8943ca91b10543b5548b8826078aa38c41328e1222644481e29dab04d476a54898aaa0d3aa20c0eb2881521e219930e956f2adc545538f81d64e3aa42c01b002203827dfcfbf0c11520e3478642a90310d47f1547f881242aaa34ce6528d239e2a3ec5db0ac151ee2f7924087e70fcc1f4834ca8f317bc21a90aaa8ef182ca3aceb107b551ce2f285e7176151c620b8c68a66f108499b546f8b5a51ba188c547062151be2d88a6ca22f02340d643138626445aa36c4cf201151ae20481e2a8cf519c80784b7203951a625a8e6ca8cf130c2679002a8cb4aac5b154638816395aa30d1df090b423c2424ed58a963b52a2fc5ad12bd4f860bc93e0a8bb40fca0f537f886a4efa5cec72b17394c2e2f7930aa3cf10848f3834f069a084c9bf51fd8426085414d4311862247f276ac3111da9516e2198458956f2ac49978ab6a22f1c6488b5357a6ae3ca2a2cc14902a202b2a2bcea10abe0d242ae5455909e4b4aa29d0172046130c73954519e520ae47ad529d87e60fa41a94bf397e60ecc1ce8bbea16f1024203840b16f93fc675d8f55020e3a2a7dbcfb71fe23a440828e3e9fe3041c0848e1a9f9701cc02480b09f7f42dc0fb4fb79d82)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c6e4869b04da098c68b8c291b6d06fe5df8697037e22a2322c7630d1a4b5a0dfc6f909c217742b186f706ce00143b1882f068206fc322862907aa1ce41bd85671a6234b46ea8d111b6600dc88591f510b534c627d80b49a5b346c6dd8265051922a65df849106ce00143b185d70bba374c70384e11c0a22a469f882f0c521ce488d873a915312443b185dd0bae22a46d880e70b392efe5df8e308e631cc48c14bbf8dee1be45df4c2989f609ea612c04909f645625dfc7230dd21384a6d482f80a63f32401c6691c091ba670687451c2d19e613086788cd300147f293f687731bcc6f7436786ce00143348ea105960ee2334c3670cbe00142ef86f11d6614a232fc0050bbe14941688522877300142ef83b91d42149437485288773177c36586f70a4d0d9e6c18367077235d42618cfa892f43e468484c31bc10ee61b384af000a012470083b9274e20ac32f8de529aa02d4038806f1aa236b41fb83fb0382125c6df465f86ce00141dc882b00924e9c700806f00e2197c25a8d828cbf12bc1fb83fb1baa36ac6a794d522d6125c6de43b987ee380403685d700de081c0388367095e00141fe83fb0bba0ee44018e190cd2197c14386df071a167c178882f096234c46d78d5323f637e2417c3fd07ee0bc42eb82071b5634b46a791fb1bb119a6a6b866890070ee41b388030cbe199ca6b8de490074c141dc8049000a177c11882cb0a4d0ee62578005016a0d9c1dc88030dee3792401ce0100de0d9c6a880711b5a00141fb83fb092e36fc0e08ed8892f0e3c131835b070630921dcce0103260c641fb806d0bae01bc1038071000a1d841fd8e31097e12d47e8838f0706200c1dc83f107f6355424b8d4e90070fc41fd8db11b56125e0de948887730d6c131849718522efc401874d088220bc98f83b911e2102c9984fd187e20fec76c81c1037a52246de4ed986ce1774a7180b725d538c637b8d829c0301242578005016135766f286699baa12c46fb4367895e00141b38fcb0cd10d9e1b382cf1c0237546ae8e19800a177c97b94b50a4d357670082cf1ab938061b384d509ae34962c48e010e9a1d1469284e11bf61be470b4e018bae11dc10987650bbe0ffc33387031bfa1a5e37c8e188b131d8c6e986970b12377234bc74d0e8a36f42708dda8cd30b3c688869706ce340c2eb847704261d942ef83ff0cce1c0c68c82cf1a2219a47188d088cd33b641b38d032996175c23b82130eca177c1ff86670e0634646e78cff0cd20b3c6888e0111661ff434c800725a13b6610983671a06199c6e78cff041a532c3438d150bae11dc3b285df07fe1c0c68c866900aa0b3c6888e311a1214747008d13116a1a8c43686fb1a2e3f6c3a68d009c63134468685550e8a345a700d4cb0d0e34540028ea1055a14741b88d1286cf380426784af098e0d9c68486f91a350d9e0028fca80fb199433086290c9611b41aa8ed900ae01f403f807319ee33fc6868d131a2e33cc33786e51a2a1a8c16e83671aae34621b3c20d0df60d9c3138e13900e090a700c005059e380468884af1f950b3e109865f059d382e3b1868b218537b68ca92cd118d356e3708dee8337016c0cd8d5a9bcf362c3a98d6a9ba300dc8754dcf8eca1d8c23b9482800b09dc0024dc58b1a36e63b191b2800b0a240024d578ec616226a2c76327fd162634585890e7134f632584cf22f5348e2678dd0914f1d1470944e18ec61d8427046c380f203f2270c34328550a363b187390e76159c1ab84e0800b00141468d8289c3466c88542cf8eca1d8c23b93c8800b35ac002828b059e138467f8d030516348c68287571a1a162c45387630d85348e3378259096a439a270c2cf1ad6001412c87630ec2084c3ab874d0ea61384332942b06924fdc69e8d231a96133c8bd884d10ae1ff43d88d450b1a1cf439c83570cd21a2c9f68dac9a8b36e46a2805d0342356a6a5c7650bbe0ffc2eb8ddd1b9e11dc3814d3d8c96191c6ef86ef1bad348e16784c30cda096434d88ad214645ec6b844e18ec652f47028e151c2e36dc2c691cb00ba1ce4708868b1bd63f3c37c8dfa859f35ac2708d231a7a0b3c3ab87531c090b3e2ad82cf0eae36c2167cd4b0986017ca65866904b21d5c3a68d3f1c0e00cc04c82cf0f4d352e0d381a11a7d34f62aa83f107f6155c7f582fd2269348e6b58d230aaa0a2c3a98d169a470a2c3ab8d0c89c3199c23a828b1ad61d942ef83ff0bae084c2708d050e06229e3a68d1889c313844538de70dde37ba453c4e11ad6199c23a87650bbe0ffc2eb82130e06229c37794da914f1d347d444e19ad60014453807d09c2175c333821308ea1d942ef83ff0e061d34a618e06914f09646b594cb0cd200146d6805d0e9a37b43428de91a9622ac45787fd0f5e09047e283571a5e45c46f184d7034e1e4c0438d3d1a460b2c05f88a69a974b5426b87531bc615546f544e18b1613848604d258e8a53342aa8dc8911700c408580968d871a2c39c4005851609643b183f707f60e0c14680051a0236a46e28d4d00ba19bc4458dcb1a4a1b0c6de91df115e352c3d78dbf1ab61a2c0ce87430b12370a6a5c66f00ba22ac45787fd21e61ebc8ba849902be356a361c28b1a020a346e28d2500ba1d942ef83ff0bae084c23a86670e0636fc8e4828b1a020a346e28d2504b21d8c3b08d4b1b921b0c114942a9a97) (ReplayFast.packedGroup 6 0x3d422c2c021003202ba0dec90f0a9e11d423b8f651146340468b8f6b097e3da42618e3b03ba1d9c18c81bd1dde04a42c2893d03823d420dec02b003206f40a94585863218bc31f847506521c847b6454f9146340468b84af0042153c25b84b3096a3e4472185851eb21954065930723321f0c3f28ef51126239430590530652243a32ac8a30a9e12d46808d17095e12cc7c884b71c8616147ac802100323a5401e91991e2a02bc77a8f0f0326045c32a88930c16243c18c88a68cab4174852904120a619542434585804200642c2454f9146340468b84af08ee008400c8f77099e132c71e8f750a9e3d4c2c2c1c1015d153e45184771a02345c7bb84cb1eea35d423a8d8108f2346c2a7874d1efe16145df4d1b88ee340468b8f770ea63df268bc6f50dee3e3a686c4c509623dd2680c8a319ea1bd46114cf588ee11d467a8f6509763daa67ac4b1098e3dda611c47708ea3dc42588f808e071c0c23b8475184530a626793e29847308c73084b91cc5308e26284b31cd51c0e2668702914f1d9c317863f0e4211e423a847b0ac614a409186af114e4fa24fec20f04221e5a427c84f1aee35e44e68f8e926b113410148a391461d944fe8a348ecb1d9451a85e9126a11d444987c320824fa4983905325ca048c06587070d5e0ec249ac60b0c1217ac2f885ed08ee11ec4c68a490b62512c49a47b998461ee423a86131ae235bc8334c2388ea3d9a5dfc6370c7e1ce23b2c7651469273630890668ecb1d944e689fd8b82293a4e6c7650bd227f444989cc93fb14b482092e508ea1f0c98380cb0d5e14aa4e6c5a10b6e2734303490f921e02f44fe49cd8bda29223b2c52d0ec9229e84292e4914711d423d93430abe2186383812326c1213e30a8d950c2a183c6cb90668547032c15147b988ea3dc23b2c47908ea11ec2ae85230a4a1c1c35780cb1cb51c0e23b847509a6130480046e98a724d12370d11301f91a5e16e89dc86e71354325803721ea213c04b436d86e60db2346c0712349025e02c810909aa025a332c05f006a441232fc64d0d35191638e921a8b3b106c9904589a3d250722b5c651090513862708f911f0612ec7ba44e989d23c242b78f7e89d315b42b58f1089c313847c284bf1ee5138626884b91eed039e25880e7101d0ee635188a2800b00141bdc6f91b2d0d7e2eb94ce859f20bc2b040059c320014296865e837f16c4a50407d9a2e1d143a88d191aae3432002c005177e06fc03e8de5037e0ee203ec005059e360a002cbbf00fa00146ec86e11bbd001603e8bbf000a0d7a1b3c06f25e50d7e697835f1a2a1b8468d435f89d6475c6c3400580fa2efc00281bf1ab637a2002c07d177e34b41b3800506be13843728e1106f636d496a88ad2146407a1bdd19506f6229a1ffc26500ba08fa1afc07d177e162437284e70d260d9c00283f707f6371c13683ff09d237b41c18d591b6a308c1af88608b1301f45df86e51c061d5c6e343ff8d16532203ecbbf07fe34bc4e6866b1a5a0d9c03e85892146167432285a11a823492322cd2d0c8e06fc1b382130c8a09b434d88ab0ffa1a346ed86651b9e352c33c8daa8d1b0d9c6a04645800a36f46e18dc910963f9469c459d977e0ffc34645898cd6191c1b38213115a1a6c96a826d1b52373c3328dc90ea2458c2738dc280fb34b432383671a0201f4456869b0ea61d343ab8d171852343203ecd031a5a191c1b380052146120c6788e9f0eae01f21ffcd2f139a34b43238367000a0ffc45688ab21461ff42708d310b12340c68b84830b3a33c43228cf48b1313848518d2d0c8e0d9c00285891f8a36ac6db84830b3a348469b8645859652da2c4cd2d21461914335864706ce1a5c132805d04820d5c2c446979b5634ac2418079224a3482322c36705aa1ee46a08daa8b13428c69683670dd2351480f8ddc87ff138423b8d2d06ce1d942ef83ff0bae084c3748d3b0ea21a5c3818d570c8a36c496a807d0b1134ee68b8e1525aa19146db46e989c21a4c37c86e89a5f06fc6ba49cd837e34ec4e684fb1bc634bc3ab8dbe9a5f06fc05b87511bd5273602486d106ce00141fe83f704f627346d68d2f05e20b746444d3b800a3092698c0050bae1774347919500fe3f741bd90bf215e139c2cc407d9a1a139c03e4d2d8de21be47074c2589d63f2a5dfc1bf1bc20b3c6fb8377037e37841678df708ee1d942ef83ff0bae084c332870309c2537a1bbcdfb0e8a1d446fe8d571be50196032810706ed06fe0df865e9153428c23f4803887e1794985476380ca47b22c3d0eb211e161a334c729186d161e33691de837f06fc2d08669037e16842ee855c837f38c42c381bf0d1b1be43a98dcc8b0f161c37b8e090cca1a3400285df1d3e14a2346c6ed1c19161e2c3864b0c8e375c3768dde8b0f22a445688ab115e428c3d788031b1606fc5df8367000a084c3328fe50b0e30946ee8dbd1a761a3427d8d0300be00cc0d080988d1b43cc3b28763134a190c346910f1b5530961b3847e9153200c33681bf06ce22a434d8587800a3f9433681bf177e0d9c6148dcb1b7a34e402090f5109a43cc61285871b7235342b3806909313096336849106ce00141fb83fb29a236a424c82650ace340439e8c25070530a613682631ace00147f2866506ce1d943b182131852346467a85870d1a36e467b86430b6e16e40cb892e9153)) (q (ReplayFast.packedGroup 6 0x27a2015c1dd004200640de89431a3628ba00cc5a1003216c44a140198056006469893430e3a054a696c0210b6224aa480c5e7262d23de010890111ee34962d88d1b876a345e2f393171d62263239fc73f112533d60a78d3e936b10144da4a21a07a239c8168d17248126d61d38456933b102c89f498d8812491a4b3c021144124be4978021076a0ebc4f4492f804224ac1d489229217175c30e4903a7464fba081c44302051ba61dd90d88c773d347d682dd1d99008617f8020894f129c91d40218042242a23cc1231a7d040e1dd8fc0804f110498740218836263423c852d0206293c3178021003218fc84a845b2352032c0918235060202b4013949d0a721bcc39093430b42259c3058897112a1f04142863b228e0e3c37488f7254a24ba374c1af0122022c481463b933a1c444da46379a363cf2013d09503aa1ba4833898d0c76008401382f9055618dc20d81d5088e17f4a4893d9023b04742004ccb9d1e3cb415c8f78931b4ca448549678df23eca485c9670206293c23c852d131a17bc485498d8f0e36ca31bc6370c7618fc3179369131a3b3a611c5a5255527762f28913a116169490843e783a211041f3490b8bce06f495389128b0b07040da859a88f31614665847921c6242a2c2c90b0b0a11d423d9286938f11dc23a869f0156140a2c2c9c7121611e4871890b13ba040c527949d08f211d400c802701c2148c35786e91a5a17ac2d0858493bb11dc010847509fe140434f83f48b0b161452a49a591264c5a485cc23146a006423a802701c214ac4858103149e008400c852f13ba2692611ca3508f211d4291841b0d2e040c527802108b646644d28a0f8a5e242a4d2c47708ea36dc3738dc68f7316c430347438bde4aaa374c7b90e861a5c23a84790a4628d437586e88f731d0c34b8a350dee1ba43a1c5d70e861be469247438ec211d423c85230d5e16840818a4f14aa271c2f785858bca1054222c79d0ed9040e08187890b09064625d84d51cc1040e4878dcb0bf217643dc85850eea107461187610c6e18bc01580210032040c0c8927907760f040c4823304aa17048ab80b319ea26944978987147652ac0ae8f0e832318dc31f8739141e3ed2081cdcb0bf2161420e8c230c6e18fc235844508861d0c507802b0042064431b90b9004e040c6df8f111f5a3b348fd8f4c9b971ee430e49dd860202c24c6c98d13ba03ac485454f8a9e293a6e4ca4f0b86243a6e3d00d203612dc73b4dc388ea11ec0a185629b7f11e423a86e50dba148a520c433283d257e94a855925091d964af8765148136f62188458941f1cac507410f821e07e26ddd487207e4b2a67accf508ee11d47b38f73096a3e124a1c943037a245a6dcc5e7081242aa6dbc47708ea36dc94b84b50986398a6dbc47708ea4004614901893a73ac422b491392264ad44e94db3a42a4ab26d8c52d177d36be8da88929b5b09747974dab85e64cfa6c0c6c724a535f62f8898c9aef10f4a514d73877611aa6b7c129035524ee2d885a51275356e8d487209ab3112c0b88fc09aab07843e194809aa7052469f4d518f0e1b2493b4d4f8f0e221a6a6d05b2595352e21487209a8310a40f7434f88320d3a69fc47508f61c742b14d3b8e52420498f4d378bfa512a698c47508f6157a697c7611a5b0754833434f861e0eec1a74a15a4762852695c30f0776110c1c14d259b2e36548334d21886a4c2a68dce4d04ba3d3a68bc1550e46166a253c4a70c092efe23c84752511243e487853d177e1bd430f4d0d8766227a611c76108f211ec6114d018e522922611c1d718452efe34b8a3508ee11d429e84fe8b0b161452a490f8d2e28d2451c4e91e191c0e2238fe68d2f1c0c34b890f177e1bd44514bbf8df21c0a487c697098a132c259870308ee1bd437c90188e07243c34b870308ea0a645df84b3097e40525dfc47708ea401c2659020927b17ec30d48a388ee11d4451900509a24002451c4bf0972402a34bc70308ea243c49e86970532228a34bc90f0e060a6437c9029127a12d423a8703121e2efc77284af0032487c37282f71fe61a5c8084c238bf6178a5dfc021121e009c17b80fc927b11dc7ba490f8032008425780b10e05228e4519009096a408a451c4bb0962403a381c47508ee228c381890f0de639a2487d4670982135c266900491471c0c48786f3177e11dc23a893d096612fc73347038e06228a46dc04311b52efe23b847528d127368b3849a927b39842658e6e921f11dc23a8e68914711dc23a88a31cca39b42588e72914711dc23a88a3097a132480148a388ee11d480484b7202d213e2f884391f7d16163dc85850c3e153c2e08a348b0b06f42a785850f72213c45148a78d464e02451c54f08f211d451a88a30d5e148a451c47708f211d423d85e30c2217e427f8bbf14921b9c3948fa8909f1ee42a785d7227228d23dcc53d0cab153c51a458583aa257c29e85d92271153e23b84750a9d06f623b8475114606f42a7c54f0caa16146be8d730962213a32ac4771aea12d42588d171b0516162c2854f08f211ec32a87b90c22178a3dcc4771a1a345c270465588f211ec30985e28b0b153c23b8f81184612cc4278f9a8a9f1ee423b84751ae23dc47b28d6f097227347b441bd914612bc23b84751a02345c2a78f651ed6130c25f8e3b1ed206f430588932082414c2c281c10ea6) (ReplayFast.packedGroup 6 0x7dc0aa823c85f700041af80450772027c2eb83f71ace35ac8228697263e2f0a04fc00106be01141dc84550b421a4c0028761013e0a6c61a82fb186617946b38cfb1ac235ac02e864d0d2e524c11f42fb80020d7c02283b90d26001404f829b01c611541fb8d6719f635ac34b91c31b222f0c2c48b070ea606846c585591a6503262f285ef0889027e036808101c600041af80450772115400283f10ec20fec8cc834b013e35846b5845b1a660c946558b8f193e17a43a9937e813f00141fd83f106961d846b08d6b08b634cc1928cab183a2e3c56082fb08ba3142022c045000211543bd8001013e01146cb835f08aa032419483fd1b8a53021fec00507f60fc41a581c31a922cb467d81951a65032600291630d261be42aa9147000a35d46b08cfb1ae235e401a8586813f00041af84550ab2379a022c0451b2e00041af845522c6027c37c8496813f0fdc1fd807104fe04540db80b4808b365c000835f08aa458c10a869307fa177c1fd85dd05d61be43ee807104fe01148d3877b0192027c48647dd892e1a4c002914705ee30c23bdc00507e20fec038827f234e0d2c6528d6b1ac20c94699409f8032471c025809e822b04541c3824e8e6300146b046a98c8e0dda33fc64d06ed0ee6002867f0772366a33fc00504d2098c6cc445586be00046bf87571ad50ee6134825f1b510d9637a8d82865300141b28d9b1b4a0ca469a43659a860c9c1958d38847b0e0c7dd407d80ba4bb2000cd970df2365c002835f00021934323867e800300046cb83b900fa0d7c1b2823d1ace01741ab800508aa1aa445688ab115e433487987af08d21dec3988da68ef701740028d450e7a159c8858d9f0e6300d411290cb01311aa6337869a88ab0ee41af800106ca1cac11e4365800a09941358d98847b00041af807d1b2e0ee4371800506ca368c6da866f00ba08f21b2c00106be01f46cb80050cd6115402e824106ca1ff445592d50cff1bbc6d044558772359a1b2c66b047b09043fe88ab0cbd000600c87dd06be01f46cb83b90dc60e3c0028d0919fe345467e8cef08d20834337864d04be197c97388ad1156341485190cd0ffa0ddc679807910ba032c05f88bf000e00040338225020233dc20688d71a320d9411e82d908aa0b548918185095618e4407867f00a2340a22accb70ef61b4c22a9183107e1bf44184365881a001c1068365060e1cc435486a31fd922fe0028cfd04be19bc32f88ad219a217403c864d237608fa42ec00519fa33c411186ef1a251f761af807d0772001414a8d671ac2097c618437785ba018c11f435f8fba360a03ec7dd1b060ee43ee8d9700fa11a41af407d90ba01f42aa837709aa131c68143779a46342203ec49700fa13541bb485d838200141f883fb08d20a541ec83d710ba24342aa855706a521761fb83fb1aae3fbc2c5838c8773365c37187dd1b06365c3ee916304fa23dc0028917123611bc336890f1fae28c461886ef124624ac67e8d1319e61934351876310b621748c188bf07720b5439291c11a3124ae002826b1ac1248e0028da304d6345248dc0050bbe175c2ee8d051b3a09ac6184917808a243e6cb85df26e923de47b9163121b535c6ae48f7a2c623dc02594ba91ef125c6fb8d11097a37923eec6f51b2d1a5e1fb83fb0e460e148784655886610242f3937b03c511ee1d38dba88ef150c2da855c88eb435c81f881a80573c1c71c81951dd900860108b0507522c0a010c3af076a306a00ac01522a500660158a4f0042259c00c847708ea35f423d86550fba168434b898714421f6c8ea945f1a62048c81747dd91ee1f72480c4091e0923de32a80190b72052469847dd88f628d44f9802b149e259c2028a0f29311d9620294988cab340432a87650056169452747658056293c4b380211afa49044778867086a4c2c30585e50a5a2efc52a46558056293c4b380211afa4904477886708f628ec2d6860b0a5e243231fc5a5261511ee00c8539138e11ec010802b149e35f44b38a490c7e40dc921447b803214e44e3802b149e259c0108d7d08ee11d42df850108f6490447888490c7f259c93f89aa88f7006423b847508f61c8c2cd81b10abd15ce2b98f74837b10d4a0f402b80561952010c0191b92259c01081bd0812179c31f8019262e224444e88e710921d9450a8d1728f64ec42258171071e1c8c7e08a008ecb259c010863f0bce4c5c44987c3205e048c00c8d310b7229243b081d720ce17ac4b380210c7e179c98b889111ce490a010c63f0042075c4b38019294225c43b090670bfa25b438d8d5312a518fe31f8021003211dc23d85a528be34dc4b6463f8b421a5c0eb896703ba10240de85a50c7e1d849a18d3120ce1c7409185fd13f21f74817463f803211dc23d8a5b1a6e1d92317c40925fd153e2258171077e3f02015c02b003111e618791068057171c4874021a3520064317863f03d6352c6e140198032293c48785c1146a153c00cc019004200ac2d88916805700842d0934300421684015814f1a6100ae010862f0c7e24ec390892f1a5e17ac2fe85b1005600842d084771246246c20292cb144220fa015cd2d0043259c00c802b122e0ed4a50802112e100aea508a5519ea24bc010d4751b62182a00cc5e711ee00840ee80191202224c3e192990056250c4958d17205e11e4497494380424b1c68d89c1275e))) (q (q (ReplayFast.packedGroup 6 0x245c1df83c3060611242158971021624ac37b86f129563e7415c8f32925708541098dad1e8510ae12c8017042e007c10c8213016206ec29c81e90856254410e892b1ac21002495d2e125dd10ae00f82130a7207a421589510d8e08742938f2f213247e248bc259002e007c056892b12a6110c2318917011633ec67c9078922f032c84a891692e3085410983cb1c6a1baca58496d8886259e231907892a709641ec4943a9664c24056493b82e21ce41c644fd84b2085400b801f0432084c1c793cf015a4c2412c8017003e084c10a93cf0162032c012893b04b2005c00f8213042a4f3c058802504b609a47a384fd1e86041c07d8eb892773c9c1318f3309fa3cbc07d91f8925f09640658215002e007c109802526ae52cc05884fd01f63fc2495c92f04b2005c00f80ad12563932497c0cb042a084c040808b279e52cc1df9337122d24ae10a82130dea0f2a491c99701a6252248dc025003e005c10b83fd01c208541098e8b1d0e3a2468e83bd077e41e405684231c3609744d98997269a252248bc91501a6247a487c71d1dad047605e8ada818b111c2fd93db23224cac0eb8761083a498c3c4846b018a0472486d2e303ed23de24490a90b82176c2af48dd88664de49c746c1889a4222154c2a90d812356297860a917f05742d38e5c83e705540f948b78f8a0442457c5a70c0d1ef620d81ed0f7a116a1afd04527b60d7a42ec5a7262920be21a83b50fbb489481b898c8f7b464400c932a857f034c15f92b48f6f102c91684588f6710246aa47ad82461f0c9f441af835e1f5c22b477ba07a40b23a6c435080a17a49f94741871e263236cc7c32082418c9f446bf86f24cf235ec03504ba01748778240814f029c050802c851b192c1468f2a803302fc02680188d2f41141f481ec8d130d4475083b08d0f4d2c94c468582520e9c9a581de8c8701e486046259f1a3b340848e4a8bbb14ac89a8f2e8b3b102ca2d459591b2238c81e87bf03f2161e9f488cf260d145e2fc859485db1a24176836d04a1006600c9046892f00642ce43e580320f9222ac01923cd111600c935c87fb0064a2443fb80321ef20b7c01902dd0ee600c92a081e30064078435f80324c821a1c0190db10ca600c92c285f7006485942cf80321af2152c01925810a4e00c86be8373006485a413d80324312059c0190c8500b600c802c813719bc02e8267006a026c12080b307460262059c64d11ba1ea204dc05d0c9a099c01a87ff100a43343d78225075e026203ec05d013601f2018c50d0a22146475082ad105602cc2ab835f0062471c18890d300ae01c4039806d1e823dcc7478ef11e123afc1068039022e02ec08380d70f6626a43c7403181660d7c2888519065200c409e8f731d1e38f47bb810b09aa2a7209ec0190aaa142c28685110a3217542ed882b0cce084c62b94d926be0c4432190d3094601e41008fb714c22a745448aa102ba3c2c71584d51e1d00c605983290aaa00c4a6c81b91eee3df43a98f52806320ac059819306be155c28685110a320c6418890d3006201e416740319ee63a3c71e8ef11e1200c40858117025e1eb404940b38bb620ac059813d20a205241a18560827b199c09e917f1eea02cc71e82930a323a3c2888f730216134c53642938346069c778882f1ea504f6059850d0a2214644158667052620bc09e90d30772144428c85e1000a0a9403c93cd059f3edc54f4293803202cc2ea85110c32142c28b85190bc2176c4158667000a084c2b083430e32414432183b9054a1a1c9e68e41289e30cc2d98b0a8167006428685db10560154333821305260bec059802d06223b540da90dd059e3d4a17dc2fb00e60b3e7ba87571eed0a4e28885190bc2015400291ad05263dcc7478f41059e02c403683fb020e3afa1fdc0050bc246b41498f410a323a3c0368ebf017641bc8e88f7a86bf143428885170a323a84156882b0aaa155c1af91c70622434c02b807100e601b47a08f731d1e3de47be8ef11e123afc106864f0072045c05d810701ae1ecc3db878f116e189435b435f8032155c2aa850b0a1a144428b85190bc2176c75082ad1056199c002821306520ee462b82a529b24d7c188864321a61a1c02b80791f6e0d7c87b8e4286bf0d7c10682651f423e7c7ce8ec51dea3a54787864f06e202ec01c8117116624243c7435f9e8e0d7c7a143b99ee63a3c71e8f7702160d7e26a8ad8865345fc37a8f80859f08dc28885190bb60154415866706520d7c167917f1c7a09847a982911fb615821afc0b100ae01bc17d807300da3dcc7478f091eee3afc083835b01761b7c46a8f7a8653006411b850d0bb6084c3498263059e0bec059802d06223b540da90dd1ea50b3e9e68fdb059d0bee0398f53016e0b3a146c07323c108f608490fe813f09dc152404585163092000cd9700020d7c22a8045013e1be411e94d9047a0fdc1fd83831c160a342aa82fb1bfa131c6ee42fb85f6131c6e042fb8aaa5372146c23d07ee0fec1c18e0b298108f61fd84970d2624342aa804b07ee3c541c194c10e7a08f414685b9016908f68f5873c813f011422a835f0d2600046cb8005013e0a6c11e828d86021d0211ec3b9000a18546bc8d671ac235ac326874d1b22474c6ba92e7051a1a146c3409f813e00041af80450772175c1fb83fb1ace35ac82282fb178623bc22085f70fde) (ReplayFast.packedGroup 6 0x1a1c79493cf07ea02c498481790a7203ec0014687802e00940708631042a007c1098687279e096c13483f506ce06dc7a39059250a3d1437a86630eaa3eca343c21504264d5c37a8f62885708541098e871d12096c745409d856a085400b801f042602747438e890856097c12e8e951c3613c443886f71d1e3a340738e9088570ad404e8d1d1a3e10ac1c786390c62190410c8999089203c4354841d134242344a48e9d0d0e1e142f389b08d5310ac4cc8449056a027468f838f0d520eec48d89a08d530ad404e867f933626cc31886410e421c4474c409d88560e3c15a8631042a005c10b864104260094070867f0d520fa40f38429084202744d089991366266c37082210e421c447a5914507b61be437186f5108a3e2c1788fa10f82038c08684d507fd1b864cd89b30c62190410987210e223ce204ec017004a038435484210852079c318801f0c82084c370809d1c6a226405887212671027610982151e4e099404e8f328dc3005c01280e10cfe1aa4210842903ce085449586e104ba4f52495c631042a007c32082130d26097ca55889903823d1439087511e951b861ec86390c62005c00f86410e424ce405886a11c851aa600b802501c219fc0ea86390c62085400f86410432084c22d86a9060611240788d611ace097467d81bb11311aa633f81d508560ad431c8631042a085c3208219042626844cc844901e21d846b08d671366518c6cb8001108a1bbc37186f5095e1f046c282f11b06194c07183ff021919fe0ea8631042a005c10b801f0c820864109867e88570ad43188215002e085c00f86410432084c01282d5085603840ea919f0cff110c20d83c30776100405687611ac2359c67d872104ba362c4cd8711136510ae68f8d1d12da0c0a15ac42b0d520ad4491867f08360c0a36ec0eb13110c6e00f802501f90ad635489c501a60c6c06586dd03e2509c15a83e9125603ac3708eba925707b44a642b58d521b740f89427138a034c18d80cb002e007c4978ebb1fe204140758e39129a0ad449580ae925f1aa436e86e113890ad615a80d3129a14dc2fb892e8dc307c4a1380cb04260a547db86f10df21b8424142b58426100c15a8d611abe41e236ec6a9138a034c18d80cb003e009436e80fd1312075c99f90890bae17ac83c840312c624be065908d212a287400f802501fa085410c843508a620fc47387810e460e143c68ecf052a1b860828e4c8dbb0fa422581ed12891aa621582f7134d120e75b82b91d8d0dde72983da863710ac18d899705ee0c6c1c7821504320ddc4ba92b907cf112c8e6838486ef0c6c4db81f101d6509c1f3891f06ee247c6938d29002e00a42219079083610644a58153137204a475643e7863626dc07581f1284e0f9c2158997071e032c354848304263adc10a8eb90de21b743758ec11f6e3b2476280ab071619349738ebe8d5307c4a1389b701d608541c48ecd02f21ca44e443e786360e3c21582150432084c1f3930912ea1aa41c28443089226fc4db942708ea03ac7638eb70c47088c3fb88b50c451aa618d838f07ce18e4320873909071c8c10a8219261225d40bc912d26c626da1f3c31b123e0e3c065821904260f9c1d789b908320d2c1a681230e0e07b44a59361045627421f3c91f06ef0ed44df431b871e10ac10a821906360f9c1c2838306ee120c33bc0cb26e5120e10980cb002e007c05788d71996120c15c8e4502163e1c37b86768907084c71a810b1e5e1bdc8fe84831e6519de8fe8f9d0907130c4d1437788560c6c1bb8677002e007c05680af0c7a18e431886410426009434f82f70dba1bbc35484830dc23ada354c01f004a03f47624483895e193449788ad2146120c354492f8d3619ac7d746a9803e009424480fd1d7919de33b810b0dde393233bc6f10dde3e3a1bbc0cb002e007c10980e3020e041433b86af0d5202bc05683770de23cba354c6f11f6d19de00b801f042619dc05694b11c6919de00b801f042619dc15c8e351e5e02bc14c84fb225d19de00b801f1c8a3e1c057829909f63e743ab8f9287cf10ac1f483e7020e041433f8215002e007c10986771e4e38d47978299015e1bc43728f33095e3cd43548f368cef0ae433b467f819607b44914677842a005c00f821306ee02bc4a9829a86ef0854257869f0cee3d247ce8f870c9a0ddc3728fa68cef1bc436e8f431f0a19fc7c443e788961124a138443042a005c00f82131d6e3ae415c8ec7060624bc37886dd23fa3b147608ec9015e193433b92e71d7a139475f431b81a60e3c10a8219261224ec4a2831b07ce44b41c4894d0e464d8a1f3c0d3042a08649848945042605540bc89690bea0f9c4a1c149069524be22494270dd63b1a1f3c0d30832255c219945d03ed0c6e215893b1246034c1c7821504324c241098951125e02ac4ad831b036205e40db89690b523cc41928ef2863710344a2838f042a0864109912d284e2534075829d1d6e0c6c1f3492f885624ec4918213042a0e3c14d8219261224bc15c894312a71bac722494382161bac37b86f5204d24be00f8213004a24ba49dc0cb251524be71a810501f63ada495c215043207a40f681b109fb0fa41c1442b89fa10aa48bc443083641e2215c639042a190410c842b2572112c495893b122d24ae12c8215002e007c10c8213128510ae4e2892f01a6096406582150426)) (q (ReplayFast.packedGroup 6 0x22604483950722249a044c9210736279a031c017003e009415a809b0112018c38380f1026211540708e8b05321d4c74a413193de018c383823b16720224014801f01e2026c11d80ab0262062410c821507cd04c604480630426085410c8383225a112c098423b8112018c078801704763c54383809b0532226a11dc089042a08640788017003e02bc9848063042644b4098d427026207364c480eb13b504c675d83271d6d03c603187070112026c10a8219042604c41c1912d0712112c1f98723284e0f040e6844301e21c442068593145907364bc831b238504c6109809b042a022414d806304b20ad400f835702623a1c7448e8b1c36195c1938035044a1fcc3fd87fd0f5e45d433c8e8f1d36438446b8e93095e4b4a098c09b0112018c3838017003e009407084550426085414d87070dd61bd43b989ef0e222942031c08901360ad41ab8131039a112c224806283cf005c012845b01c1018ea1383e904b2079c2ac855b06ce12bc1b28299047614e403184fe847708541a340638ab6084c8648063051a3ccc7b593010ffe1b7411d428d8c72084c33782410ffa22ac34d865f05190d9610a821306c90d9e3188215002e1904109802506ce0a6c1e086f70e423edc8d480e086cf005c00f8025015e07ac0708e8b06ce3a4a1e0c215002e084c012829b0dee1bac37a8fb724a603821b2c69f05350d1e79f8f450eae3d1a0f3d4270c62005c3208219042600941a58721250a03847438e8b1cfe3a04192831a839b04c4044809b04b20ad410a80170432084c0128357070a0e0c0f380e11d0e3a2474581cd0ab215547408e8d1d0a196477f87f30ff61ff442a917521ea3a3c25788d6839b0ad400b80250262079c0708d1d042e347c04d8089043208541c184011d163a241098e871d260d1c7408325034a0d940e683678eae0a6474a43659242245448f871d271224fa1a3c3470ab644ec74681b10086196470d84cd28aa45ea0f3c215011208641c286310c82079c3b08d5a83cf07543188017042e007c10c802507fa100421486628263005c01282b51d3203849498025002e022400f82b51d32038422a8d8b06ca3d7c09881e70892509c765831b075227644bf431b92f203ac4ea41e78262009400b801f08aa362c1b282131e723d7c6c48215042e08641c1840102aa079c77b83251372279c4ff89790866507c9df883f0b9647ba098c025002e007c22a8d8b06ca084c79c8f5f1b12085410b821908964c2420081e71dee0c944f383b51241022604d8259056a18c410a864106ae0ef41e2808902620d9c3908f4b052e0a547d08e490cde017412087ff21460c6c1e08eca86370bdc18d43c182123e2c14b851f1f4234f47b64367802e00941ab82b501360ef41e083c5011203840ea82170ec24a1421490792262112c1ba83670cfe1a1c35485530d8e1ddc25585150bc6184c2ff44ab803e18e4255838f052e13844e189eb142e28dc206889e8d53005c012929301c11a1e31c801f217e166a33fd2850ab24a4a1b3c017004a038494284892526156414b8539003e22642834131802e00941ab82b501360ef41e2808901c21c1c949809b077a0f142c68707002e00941ab82b50782022407081d503ba0e3c12c821701e20d9c4f389ff07b6210c423828510ce04c409181e726a627ac244867f0d0e17042db89fb06fa27d2343cd7f052e44c48398f988cff16842d5855d0a8627d2098c707002e007c109867f13d602342d99117015e38d4714803f2536045c3fc87cb026119fe244928d0aca27d42e089fb06fb1794a4b4367877a0f142c6870703aa0f041c7825904260d5c2068711145a0d9c14b85930cfe41e40f3868722863ba479981950e8a3c0c1be8f3a8d0f085410f832b1c523bac77a805d011a19bc51e824109121ffc97c8eee8cff33ec6c1808d0ea2227c51e8d7f0b6e295a2c9c44b0892264c4f185f711b90d9e1e2801f113102261b3908d011103c64dc871113a1022631886410e423a642c6859301e2022414a8e1a8b27085474482131d0e09641958e81052e0a5474a8e1b0cde1d4402e808d04823a4c3ff855726023a322c6c9210e2224fa1b3c2151d12084c7438259002e00a40a98e81007e03c41958e99052e0a5474a8e1b0cde017412087ff100a428c3d78d3d0f263a342aa8e9281e3085474482131d0e096414b82951d2a386c326866f00ba413204ec9b9123e04a44a5409b938a0ad410b82190d0e026c68f8d1d013a26842218401083a106433f409d856a027404d8e8b1a3a347c34386390c62190410c845106061124078858d12920d9c21189b325f61f0c42094628b1b347c00b8217003e00941fe899b074e4a2c48e409b8d0e027431c8631042a005c10b801f0c820864109802501c2075404d8d6b1e520d94181844901e20e141fe81e70852266c776832b0cc63d7a1b2c1d5122d026e343809d002e0094070809b1342007c181836507ea41641b34365843208542248385225a07541b2842106cf0ea44cd43658e46112483c876113664a0c6cb8001135a1be437a858d0b26141204dc1d5042a005c10c82130886106c2359219070641e41b38d611ace000467d84af01360d92343c09d056a085400b82190426009421580e103aa1a1c221841b24320e0c83c8367279e35aa343c017004a085400f821904260c0c224912d070a) (q (ReplayFast.packedGroup 6 0x2bc14a8f61041a13aa0d8cef903623c42106c4e50b72190a005c25909263be40058fb1259244741a283391ec20b94020c26d1c95002e020866b0c9611b438487510e221d4c43b8f991ec208340058f4d025e428478881952176392a249cfe5222a3ec41a087531ec111fe33584c70c9611fc351884d10a243cc45d88b510e6124c36b86b50a6210fc2f2863e89ff48147d68f6104fe09a479d8049260a3ea427584f709f63dbc7c687531f623f9476e834506723be41728041055a43ac84f877e89d71d5c7cc428180e2012413c41659ede192c2368f9904b21a4c2578d8f1b221d5c3a88fb51ec23ec405b8f3b0416010c12f8f4d121e3b3427f84eb23ca46547dc8f8d1e220d5c1408061032606ec77c880f1182045c426885110ae16943cd87cd10e6059429a44ff8d2613fa487d1e30d1e13fe37c84fe91ef0a54479c7571ec1235e00c8ef891a7068c0ce8ef900323c4235dc5d50ba6438c35d8cec919b179438888cd2115233e214877891370f0c39e48898a2215342f14805a58e427442e47fb881220fc420903d0f8640b40cc81e08af717cc2bd47f98b72243a23dc40508f5027e002809e8fbb17bc92147af8082121a0cdc26d03351dfe32383708dd3131c614443b872a10ea346c4430dd11916211864485070a0c346476389761d8a190c40d06410c76209831c8e834f6c8364705800a3c6213cc00504f10c5e18b87048d0f14bc2d687648d0b48e4448462f8bca30ea311c9d30c0d02264838089293a2872169c391060e50b2044c08905a6292a2cad0711e990b4e169903500c6281c1ce904b2475113e20484330be236e422c810726dd0b4e16982f300c60224a4e8623002e0094070821312de02f44fd89cb01a63a1c17b821d13610b4ea4e80890ec2085400b8217043200942ca81d705a6038431784270802112c22789df017a28444d8877f07a24e2a169d49d01120b4c0318a4b0c4728744e28963140e10bc2f390308b2b1d9c10994270b2a096434286c7039a3adc76384830c451a162ca862f284e073473f462f802e00948d14595a93a02242ca80cb12c6292c50e865513111656a4e830305a7085c10984270d920b4a2c6c21504263a1c7448e7f1d2a3a5c16e825f1331145e20494ae889f113c4788849143a269c9888a06889f48ec503413192aa034c4dd4089811203ee2148785272902762048684811352749138517002e00a41098063026203ec2c6815301120f4c7458eed013a1b1ca2840fba44e018c3c28017003e00941f487770de218742fd80fb089e3edc17b80ac8263145c3c285c3026116363c28761002e085c00f8025084611143bb85d90de218722a9c45f1d75145e00b8025244e0382270cf6718523e121cdc1b314390e1620b85e5295e0cac9df4383842a085c10c8d651e9e359c7f44365882e116442388670bca4efc38394af0246272498a83650b42270c244856486cb168c98a41bf836627ec4b181bf13ca18bc104d23d107d06fe4b181b313f627fc1c182150432082422581bf0b1a05c41c68723239a0d9441f88e728f506fe0d989fb037e27fa104c963036627ec4ff83830bce0e140d989fb12c627fc1c1839b0be210cc2f388f3081208243fc8889295e44fc1bb81170b62018446743858e921d5469043838bce23cc204820926c21aa446c88e311ca40f44338849292e4bfc4fa89e506ca25e421985f10bfe07e48168061022e16521b2c2150432112c0c28741070506ce4b1836514a20e140d94477876a0e744924385842610d43d641b383660e14318801700521904390815320850d964b1838514a210d41c7840908ae1a1c42087070aa508ee38384e083670e1431c86410b7a0d940d983bf0a8605242af873b0b7a1ebc28b41b38c62190439085bd0bf211dc82181b3244608ec30c436586ca0e144b184350b7a17e420487dd13fe0ea4229883f0a8614ec88c932513251f7621a86310c821c8420484591082154e3e1855286cb0e144b18409042a1f741f493e1255e184c3fd836513251fee10a83850fba0fa49f092af0c26258c10987ad8bd2102422c87ad277d0d9622c883f06ca50623d9c219042646823d6c70710821eb41a8434b869a21841a5473988ae20fc473916f124a36ec4be438592c61fec21a86410c721ce410a82190f660e3c1d48389070a05541a383e908961f744bc89f5244a40ec1b147dd8432084c4a147b3886a1ecc3ee8a568f6710d432086390e7210243188215002e086410985e9100a1a1c3d988890e0e1c4409180cb13ea0d441a983bd07d226b41c688f71d4e1a8415a48058812227a3fdc963086a20144c6883f11ce1fea402c39d1426282c3ffc72925051fee9128a448ff317c448647af84764a02370c5e508160ea46a6908a8dbb426ca4b46a98bca4eea343d40908ad19fe2d892ba8cf3410493e4613886610bc4be45ff8be216c42c9c5e50c0d154e9f484e18246410a255c5ef0f05115606981de87fb1d6c46983da87e717949df43e7926e16cc51b43cb88623c12044c08913ca28141d3892487831794a46439b8e2225e21b3c53926750d963958a12868f085400f802904320624a0a818c863717ec00f80252402080c22680fc856b52ac1e58f4704ba3cca146c21504263cf47a7825f0dee3e9211dc639003e4352098d3190a761b1c91940f18f2e3f8a04dc40f27e5) (ReplayFast.packedGroup 6 0xc47b781a724263e8a02cc1a71f4619bc0188f6f04be016445691de80b300c49808f6e80ab0b147d6403ba40a3eb2018c03b1c9601547d18031231a3d32018c03100aa3e8c2ab8f990076392c27c80591efe08dc035867b00be39ec78884e903621b7c31d80b50376126c7b0886306b6384a02fc0551f4600ec14c8e4a80b300ec72591ad00aa3e8a01dc03100aa3e8c2ab803b1e760a447cc8f610ab61d547d8403b80aa3e8c01d8f7f09c63f247a680590152431a02ccecd00aa3e8c08c803100aa3e8c01d8f7f1f923d3412e80350aae3e642698f210dbe3eb201dc035006201547d185571f320204260803b04ba099c7a68f6121be095c76686f71e2218940ce820d00b100ee01885571f32130402f8491006a00ec78884e9033a125404c403b80763d3401880551f46155c7cc82571ec202e404f403b8062155c7cc84c1006a363c6c890cf0cf63c4403a8f8d0a3e14742888e9b1f5215443298223057200ec3f986bd0cca064c3fe8357020a42c476682d503fa03e203ac0350062155c7cc90cf0cf63c4404a8ecd00ea01f205cc657006a4b3c19382670fe9027e2ad8fb080ab00c42ad8fb100aa021e3a88f9880ab155c018403fa9b23c42018c0b900623d840d383451f4500c60d38fa3006200ce33682b11efd00c605c81a71f463be46c78d9100623d3413e80d71c9600fc0198f3b00aa199c78e809f04f23a7c1188f7f00ee01ec74d82c309863b3478882ed020a065411e403f80623d3408081a71f4602e413e80d71c9609ac77c803f010e1f3a080c0311e9a09f405c80d71c96069c7d1826b1df2197c4568087a19a021a06bc04b09ee070478b403f895e09f42618f7f237e465446391891e2100c60188f3b034e3e8c12f803f0c9a3be406b8fb125364334456869a81af155405c403f80623cec05c803f1c96024e14a8198807f069c7d184d5007e3e32043d29b0aaa3ec201fc51d1f5200fc15c851f1d3500fe28e8fa9034e3e8c12f8ef9007e04043fb88b50dca1dfc7d640318172069c7d18ef91b1e364402a866705123a7c1188e9b055a00e404384af0332392c13284c31efe00c42bf86431d9a536408280bb1e22024c3d580d6833312bc096c1c10169021e05c81a71f46021c132812c810f015433382890462363c119870508be3a7c74d8fdb1f6202e40d38fa31df2021c096ce4b09ee45aa043c649025a22c4043412d832606541eb83751e2102e60d38fa31f32082c7b08199034e3e8c0968f7f04163d841588f990172392c77c80331b1a193413581a31e9a01743c9831f0f521e9c0aa90cd0ffa0714112824106320d5c1e984691f69068e0d38fa30172392c135864d025a3dfc1058f6105623be47cc81a309ae00cc8df827d1e2207145838f1b00b6137c17586250b050ac6337866b1e9a3eb403f827d11d1082e0d384eb1f4504b67cc81a71f4623cc0d38fa31df23e6405c8e4b025a066679d80551fb60ac2096c38f00be19b424881a309ae00cc6c6864d04d602643d487a71f6a43348798469044a4b64310831909d20c7c7a6827d06f20f4205ccf99034e3e8c77c804b056e3cec32682e1058e3dfc33687571ec23ed414a849308d2216c42f88630f9243343e9880701723c440da91bd07ae3d341ab825f22e902e601f820b022e01a40cc856d236229c41ab80b907a20c64113812d055a033c0ee80e11d35124e0d38fa30cda012c3108e831e210b1e1638f988673458c7a642c7834e3e8c02584e5058d0b8602581a71f4612bc25f8f7f058f01cc47b80b0856f069c7d18f9911e602dc158c7511f6108f61638fac812b12f411e405980b202543d390f3221e0b1c7a6916d1f5908367668059010201fc37b8f7f09d21894260919c834f1bd47da41198dee3e32054c1b11c96097401a807500f23c447bf90cf1f32155c2aa8ef91f62065408b888c80fb01f47d181b11c96097405482971ec2046425784bd09a63dfc7cc88c5215a155c2c585671f5a3be4a1f8f10823301f47d181b11c9602a414b8f610232097401a805d01321ea48668fc71f62069c2ad8ef8834f01f47d180a9052e3d840d88e4b006a017412e811901321ea48668325044a194c3758fa88233069c0d08f990aae3be2054c07d1f4606c4725825d00ba083415884e31efe02a42b3910b10c6201c3d890b111160b548928e9a815301f47d181b11c96097401a82b109c63dfc27a8f99219e3c4410682b71df2046402e8d8f1b2202a43d3888b01323a6c0c988d322ca44ac0c6844b20f102a603e8fa30362392c15884e31efe083405442b780fa3e8c0d88e4b04ba3e6402e908723710ac603e8fa30362392c12e820d006a01746c78d91153a268c0858e9b00a202fc01685190a8e178c3ca88c51efe1aac3d387f30132234c7cc85570aaa3be494d8fb0841b197425e84d31efe13b47cc41b180da0a64438407d80fa3a6c028820d1c9601b40d884af09a202c47cc82950aaa0ce47b041b180da014412f866f0c9a1a6c45688ab219a1ff47808f7f09ca02c405782951ec243a477e81b0841b01f474d85211f52097c32680e31b1a00d426a92d507fe22b445582d5219a1ff40808225056e0ac417092e71efe01e4892407d81c636341068e4b00ba135408592df00f90836106825f1efe01ac3268fcf1f5a1b8c7da43458aaa0ce63a98fb0841b012c03684e50162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c22381d706020be410a8017004a00dc070803f02621ed411c8d6720f2118c9e04037888e075c10a80170836524483c85d70e62359c101825d1d0633ea014c0d304723a2200fca1d008200a42f2807d0112084c2058f3d006e0bf4179903512c6007c4cc8431277e0e14a578707037e048c3d9401f806e0bf403e82131e7a08547a78017003e18dc146825f1f1e3e9427888711f02039c7b840378052010420585e500fa241c031807f0606021c01b842f08b21edc0228840806f084c79e8215002e007c4cf89bb043a18dc4f280370159011635782151e9e102c00b8213138a01141b083591e263d8c7418637134d021e0318215002e007c109802512c6038474e844f124604c406989750c6e10bc1b2844d255e02b203fc90700c601f4109802900823cf410a8f4f0112005c012807f12c6038474e8131085e0e140df8097071e1eb203fc2f7120e018c03e82130052010479e82151e9e365c6c98d950816179403f8087012e0e3c04c89d513ca10c414e90d706b2424a04cc017042e007c10c8213004a1084222834d085a511a04bc25907b63d8c4238295052e219c7268fa5006a19bc3268225219a22b432f80958a5e024e2d6860a810f46a44dc407f85ee241c031807d042600a40208f3d0bca01fc1c88327289a275a03fd24b07b500a60148a4a80fb00a4044878c805300a402040658e52002a014c9070c7219040328a1d081600a4034807d00c6184c23b807f0df2186439d85f900161ce43958a0a80ff11dc309840b0c3e186c29e85f91f361ce41f3407d80d2241c31e86390c62005c00f864105fa0bcc056936900fa0734767407d842a084c37a82b512e611d44cc40298b6a00a203ac28510860f6a014c06500ea17ec483801f0052009418d818d00c6112c6d5407580ca24c40328017003e01d42e080ae80eb019448385a1011228740d9807500fa01fc219840b076a06bc71c812310de037c03183d280ff16d44c7407d803e00a42b381891c56057c0ae897d206a018a03ac40b0116023403a897313060bdc17e83b50a7a004c4bb8063131e10c439c407588164ddc2e085b5146d01a688c86f912790196032808920b20e6a032c089143a06cc31886410e42170c03480650c3501a637c861900cb174c8a4405b8bf2015694085bd00a90166841923680ab1be430d40459b263cf48be8faa80830224528403f9a3e259c215403b9a4e34a483c4037884205040f39266806717943db40318a8616d42cc401b9d42014c2b240138b764532005c0311ede069c7d1800b095e12d426384cf1efe3e34725801322c601142ca4013834e3e8c0188f6f0016133c72584c71f1a12d47bf8013008a3cea009c0131ec2002c25780311ede069c7d184b51efe01f42678e4b00e6132c7cc91631e9a466477c90e90fe61ff477e803e8027069c7d180311ede002c2678e4b0996024c7cc400b80623dbc0d38fa30026392c01d8f8d00161ea48518dd08017069c018801300b200ec28385031f1a3dbc725803700163e8c04b8ecd00f200cc02e8f4d0d1e006a019c1a700b200c4009803b0a06141c72580331ec23dbc7d1819b1e22162c01b800b1f1a025c76680991116064c0d08e9b068e235a019c1a70062004c7b78e4b006e3e8c24281a7006200cc7b7800b23be3e8a01dc0311ede002c0d38fa300763dfc33691f3034e3e8c0098e4b006234f47b7403b80b2069c7d184e71f3200ec15888f28077069c7d180311ede004c7258d3d0016069c7d1803123e63dba00dc05b215e162c7884013801600c47b781a71f46192c009869b115222b2009c1a71f4619bc335803b1e99002e0058fa900260104725401380363d3412c81a71f46363c6c8826d04d63d840098f3a8083002c7d4801b1e9a016412c81a71f4600c47b7807100823cec1348f6102ca13bc27d81c11efe3e3444c8e9b06de01944268ecd21e60bac8f686bf00d23c42020c00b00e9006e0d38fa304ca097c72593051e75002e12c805900623dbc0d38fa30c96002c7a6826504be098c7258f3b1ec2059402481c109de13ec4478f7f1f1a3b343b1806510b63a6c85182cb22821ebc1a08ef8801701640188f6f034e3e8c0058f3b04d6392c0b2920509de13ec7d68f7f08fe3e32005c059008209640188f6f034e3e8c3258d8f003623a47d6866b0d460a0413c8e4b009e3a6c2b5884d10a2214c42a90f3116a1f2c1b886b5055a002c0434041834e3e8c7b084ff0081006e12c81a71f4600c47b78d8f1b22006c008807700e201fc7668e4b1efe09b47b08f1d012a0b2c1618e9b05da01542b540959e3a08b411883350c5218ac171825105560db2009c661059a4994117801300220cec19a825505c618cc155836d049d01f60d38fa30cde0ce202cc0591c9600c47b781a71f4601f48518d3c80fb016472581a71f4600c47b7885b00fa099434a8f4d22c6021e8868f7e80fb01f47da4033834e00cc7d1407d915a00c47b781a71f46192c34d866b0dc63eb202cc0591e9a09fc61881a71f4609640438f3b04d23d8403e812d1f3101f602c8f4d034e3e8c0438f3b04d23d841418ef900fa3dfc33680311ede212c42690f30c423c440da8d46810f016413d8f4c80fb016419c405f862a49ea02cc0591e76069c7d1805f04c63d8405b8fb122d6021a03ad3051f51017e02c8f3b00be3dfc1458fca80bf) (ReplayFast.packedGroup 6 0x9e444e42698b724f5a111c559044509462a1871d0456053c99b85210ac5085e2fe846d08de1c0c22394b9017e080c07380511ed2162c7b24017802e080a106c5b70ac106fe239847103a217c423241398a9605f409c920c8333259410b820d14a606fc2f28198837f004c99481be844b113405c81fe841b085c99482170326089410642179266259410b8251044a287a133c5e50dba422a128c41b08b605744c58155242e03e403c846d08de3d942ab8f748447156c7b442178336259410b846f08e617b42bb9097112a181c2f2822314a609442f6846f08e615dc44187d904ce287a11ec7290479099e942812303560e3c3c3949084a352744c04223833617b423784730aee425c44a923f0c0d085e23784730bda15dc44187f106c506fe1128a2a8233106c22381188337004c526419983320f8c1114013856a004c236819b052606fc158841b042e28e499491a91272099c4fb83af04a229643889203141a09a44d7878b0fd909a6236846f01221a6426d82990ebd094684a878924c6257c2909012842f0a4c1588217033606fc00993292352094415b85a908e611bc39482690aea110443c891912f623241d79270856f261440f892c84a34254009846d04a21e2493185211ee1094651f825113290ac610b819b056a004c4ae896b128e09462208268842f066c10b8292847b0ebc3ad41bf856a17cc2fb896b020226420cdc251143e004c15b81bf0562066c11e42b18be6073c23984710bd2066441c85a911d60b1a0cdc1bf056e1ca40e782b500260b140cd92790465066e0cd85a90b5624b20cdc46f0336262a11ec2b7039e004c2378a3f132a16a40cd8198837f0adc39485f3039e0ad4009919102aa0b0c0df85e910fe219415885a1059a031451f8941122208f4296930c859b111c2c4800a856317ec15842c5858a004c23984710be6066416188390b5205544759191058f48dc4c242c5856a09440098a19144a16a40cc42c388e611c42f9887d037d0666239846f08e217cc0cc42b7948e0ad6152829285630a0c529407f8a1601fa152c78b22510a8e9f485e906b90a6641e88d08527094450f42838f12186a128c29105060942148c5f9051b16d41404283886a09a4523407580ea445a140c53b0c3108ee82087c327d208ec82940318bf200c213dc0a9005a123c2af41cd839a15bc98f42799092502c4f842698b52088a133c5a90b6624e212bc5970d160d52128c013146508f6236846f011a136201dc357007508ce39e800a84630ed498987d727bd08be245928c844b10d4111403b8e7a00ea111c47308de1ca491285f31101057e244815f0e0e4d6ca5686af0546438a10cc7070eda1abc9ad40138a7a004c2fd91388027004c4c542178202259210ac5fb0c39084e306807e837f11cc23787290af9004e00981bf0a7a1e1430f420d925249444ac40138a7a004c0df861e839b074423984710419004e52985f70f16073450f840b0426057452385370025084e21983b5121907f606c80db00e600b20e6ca53037e073429e861f0f1624a40df81fd0c32174c67641fd8bee07442398471028607f44ac92370bd246020e6c5f714a6073429e81bf042617a400986190ba6085410c86af0ed223644739237042e24e210cc5d50a7a4cea10bc0a712d508563838afa84270744239847110d620e446c88eb27761d1c98f420da3fe07da0f3c1d108e611c42e887f10fca07e408381e2839b079c0df81cd148d082e28680a883fb47ac52341cd88da11bc7ba8f6909be47aa0cdc1cd0335066641c8198837f16842dd85c7037e24e40f3c5f508e611bc39481cd0ae906fe2dd8a470b4217d40df81cda12e23b491b41bf88e611bc0ae8576833321ec0cc41b98bfa488a0d9c419221106c6383948c835f02e410341a78b622cfa0d1c5b128ed03c621a829d080e03c20d0c43724b5066e2e685cb03331ca42ba418d8812395a0b7c40502521ae2053c4890b8a050c94380632416151c2a2809701b2029c0b2c69d0a0d057e9b090530246238c9e1920a82830e741d18397165504f62fd80df040504c62f291b7247504b621a840b2942179422b874f0eaa420ca3d411d8bde182200cc11d1951005e00b8018814f005c0534119802e0d7a080c0170f7903e600b849681cf005c1f240df802e0fea06bc01702dd02e600b83b8816f005c1a140b3802e0ca2054c01705f5027e00b82ce8133005c1524097802e0a4a044c0170371021e00b813c80ff005c059402d802e00b203ec1490b8a018e1b385db19d9011610e9258807f14f430f403b8e5a002a01bc5b11e0900a681b8a40803f3cf47d2825f1e9d005e00f802908ce1184377801703aa41e42ef802586ce000200bc01f05fe005c01280e10052118423384690602241c1c1803703ae41e43988d6b1a3e096c4914037920e007c17f8063002e009407080290df21b8c37a846906020be431e86390c6219049b480450b1a3fc41d081308053007c17f82f9120e18f431c8631042a005c3208025006e4da4022806300760384014803f02624d243da403f9a3a00fc22f842a8053018c10a897512ee2514014897c8077241c00f80370c8218c431e82f90c724da4022841b039a08541098eb91d6e00ec12d8552808b0c044d34037803e0bfc18089070c7219040318037133e1cec020c72b001500de483801f05fe)) (q (ReplayFast.packedGroup 6 0x337435785c100c501d6019820500ce0cd456e8c7100ea4c4c42087c325f62eca03ac44d0bf6075c16a845123522214360820328c6055442288430f820a140888281076a168403a81ad0356048c0f4845b01b606fc1f8813d023e1d048c283d30a363d447ad86f505d619447ac83ff1e7d08fe23e84dc82231b0407182d5042a14b437b86f105d604447d28fab1e9e023404580830c8e08fa118c8e72092301a113c2ed108108161798067866a00cc0338c8f15ba0d1c56e853b21ae210442288430f861f041428c7125f62ecc88c85c1044e038c102921d06dd089e1b78cdd0246023436d81e880cf0cd40198067191d034645a835c80cf2b74218903521ae210442287c3208220345d985e9013651ac9f4905325ca033406881250c9e0d0c1568a4319ba0bf41da8231011a30dc34c827504e6089c033835f0fe50dbe66e83b526a5001e003858686cb001c8d74361800e1c2a093c007024d003e003800e86bf001c3c7435d800e21b21adc00710ed0d66003862686ab001c43a434d800e1e421a5c0070f310d1e86b883f207a206c6034335866a334c17c803317660a8c56e82ff180e0cec07487e90f864bec6384345a1b6330a1a1c5370b82057a19ac03315ba0cd466982f901fe1e2c1a0cc071d9e0cee0758c8e849b1a741268690866b0cd401942b588420ad219ac10119a50b3e2f48fd28067339c67485e515ba0b3c19a852d0a5e33742f7843528c64dfc01988470e0e1abc43385930b424d6a19cc31501710cd62f2840b28f10b3e1678cd2865302e48ae432781964cda18fc30706d101060208cc8859f339c17c82ce8637425483d912101b2037c11242fb8bde0b4a167cce915ba2d3416785b1235217bc2f2860711260bb6820908b19590b8e7cd86f91f050b3e167852d05fe2ecc2f78c7127124d6495587070d5e16849ad91f0859f17bc2f2860911261f0c82082e3059e4b1c65642e38bca17bc304889320821f0c17182ed170e4fa482985b12576048c383834f19010bb615685e50bde182444990410f862244473843f0faa1e043698bb3039e4c1c9f4905325ca0334092864f0df61adc45988350a8221aa171c5ef17664aa463842e1986e0874656421984321daa16fc007082a11042f286090faa224444988e720824c7ca46876d0df619c432786b111410b6e227865485a716c495542cfa1162e4a0e6c3bb03990b3622081d1103603ac14e91c30e460b7a163c5b10bca09e2162c30f16f50ade187825280f749cc127807b242d0ad60f6845b009a04f6225813d017e4222114c41f04520c3c1a540c58bf6111c20e8789018a240c14142a38a764c320d1c3b5034509169428133211a4b1411280d901ad08be424940a83cf20fc44888d908ae164c3aa86a8839b106418792210019006e116911d0035066e18783bd048906362059169206e4bfa009c363002603a20b3c21d04e21d1493491f724b104ae00385f70882101422c883f11ce1e0c3c0867107e600cc3868715117903ce09d8cec80831cf40204013800e1c44030938320ae4d84471811702561efc0b3930723161f3a006c7e911d64c7c1b1872302aa040a004c443077611e2003c0130336179c0e7800d0012001c23984710bde4afc15a846511d61fa44498609031a0adc0c9822f054641240e6844101d20d8c98f81550e460b1491d8a0d02ce110c1e18645070e1f444fb83050f76103c41d81e705b603ca162c47308e2066c00992bf11d617bc2f3822f056e06340e784650b420ad43f287f913e2525491d812314120f0c97a42a3845e0adc0c680130336179c2398471039e17bc23282b50fca0a8c99387f912f616b4a4a89850587048c4f042a38336004c2f3847308e24afc4499497148d08be15b818d033617bc00985e708e611c495f88930c1214b40e784650b4221a447182b50fca0b0c1629327045e105c151930720a61db409180cb0e0e1abca3e8526858b0adc0cd85ef0026179c2398471039e21a44718465132a16b41519053130a048c38393388587066c2f780130bce11cc23892bf039e21a447188eb08ca4c7c529874720a50ade499819b0bde004c2f3847308e2073c2d88464831b066c009847308e24afc420818d143d0ad6009819b0bce073c23984710bde1742151c013039e11cc23882a2822b111c1e192b302e23c8c0e183eb05f20c04036811526110ac60438b3885331d1c3b5419982520ebc8324013802606645264017888e17f400b8702840f17f40598206852741a4169419983322592128c5d30a8e051c05c9044841b101497f41bf81b2036c0164199841a066412881bf0b5a16c451f8941028627820dfd251037d094611785b10b4a494449c422f8b4a296210bc18301660224117420d833208342d28a46814f14e405341cd88e611c40e8918108820732106c1bf0bde1794239847103d64e4c1f484030e0e4abc3b588d910d607444c541bf833216c449940c38bfa150c0ea8201208a1a5c05983f7018506660cc89650336094452381bf126617bc2f2847308e211942dc8d7a837f291c2f285ef08e611c40df829308ca17941ee8607112641043b58707112e2194236846f0532085c47c943b130a150c106429988da35b42ab8d7a8527528450f42799b5e181a128c199148e0944a4e8a5284a3294c0cd8965143e0944484852f013228ca128c2510c16) (ReplayFast.packedGroup 6 0xd6e300878c86930d247b888db1e790b0e2d68bb0845f08bc569835b206a08bc5618a85080a483c1f88a93259621043e182c287f70ea421a8622845f08bc1ad9035174a0dd41fbc09919ad08be1ad9035045e0fc416d8beb276a026460543f1a06a0d6c11783f105861f0ca1442c3858640ba1f8d03506b608bc2f386cb07e221043e1867728d50fc681a835b045e102497f92b9193508be5c8822f01322eda117c5e5211608bc4724375967221844f0435b86b60dd456943e38c0e0e6e2d68ad886eb0d6c81a839b1f86211c4338ad90b5a4c5a1add03506ea0f8c81a835b07e217c45d285e70c12224481e881b05e632121f8c35b06ea2fea1add03507e210cc16d83f70c1622741ad8b9087ef0b6c2d68bac87e30dd41f3876517d50f9e2d68c0087c714bc6668c0105b62eb21dcc5e50bce2eaa1bbc0eb19090dd6000903503ae17f42a183750a5a14bc5d68ca50d96037466685e30a1a02cc1d493b519c21b3c17983770b42345a1bac5430bfa075c000860107720f8c2dc817304ae452c0dc85330d1612a43c6919706e90ee60eb86c9084e48543bc83b90b7205cc179837687731be41dc43758aba178c8c2851106e90f8e3c683e281bb123c06e852a84af05cc2fe825722950ee695c83b887cb16b456843e3a5720f4c0a08f6287bb10c49cf43b982820f4c7aa4141877205021d1c3dd0bca2ffa0a0c14107450f765f3908b17fd0ee60a083b8879b0f4c7b143b9876a0ea459443a3966a0ebc64c439ba8162b0a1c3c30f07190e1621a89b4870722dc30541af889a06ba1bcc82b1dba1572089c60b0f8a044a1bbc7610bfa150ca1881b90e2e178c345873b010e14cc28786c286df17bc1b787810bca23bc433860b0a5e33821bace771dce04147554371891a15721b7c5430bfa06e42cf85a10e464c2a1b4c8e5109216721adc849273d05b60bb816c869748ec65c4347a1ae2d420bec5fd089a4114101817d01710d162df93a086870e841b4434182f2040a0b6c16d00590cee24f8500861348ec395839723250b860b68133038d0b3617f811e849701043c3811e8237206c0758e588047008c08d8fe0848b0104a4e811f8082047c36387850ee614ec30f861d046317542aa8522823f047c67341d383a60c24078411f823e0b34669843515ba31c4a0f88410f864ad45d9420ba6e60d9c03194850415047e1668cd300822b7408f8245049610d436388cf18e2507c41f903d11ce08c4a3d923b0da21c8c154834501d240b466180e302aa4f94043424b848a334c02082cd023e1b1c4679285211a036421a833b107e40f4473823128f648ec36887230552021c044824b180e03a4816931d1985091666982cd023e2b740208245068210d42f786c7119e1c1c19d883f1082239c409882328f61e0c368822b068614bc6388b4d195a33741da93730196496417b82e086871b1c46782a9010e08ac122860b23e21d3c3a582f70a721a741ec8ff8823f010416686c719a62b742f78343023e301c1158377075232b21a2c6c717aa101c053822b18062fb429785ad29310d0e214843503aa1b1c3b081eb06820cec5a6883f0b620ed40d188e7262e14bc91d85cf18e2323c66e8cc301e20d9c225830528050b360208cd315ba0d0c81a8bb30bce0b3416d8c06859b10d481a85ef0d8e0b342978bb319ba102428b8f0502461684031434399a640d45a685b11a362eca166c5ef0c1251e4448889d08120b34473884928f60f6c3918b9d071e35621a0c435113a212419dd41f07b60ed458b42ed8b623b0a0b3c237075a059a166c409080a2e4a110c21f04420442079c54701e509ce2f784a681a3193c06842058266116a033c40f03c50106674806705f2010209ec6af27390106020806715ba1e2c151813c80cf2b741028cd300ce17a421a903105e631c2033ccd300ce08145d99059206a518c4208813104631c465683a90e220bdc94582e101964962113c53b24650816020806715ba334ca31883f207a081408f80e9180d08162fd85c3050104762e18618808b0eb40224041823a1144020411d99ce334c56e8067023a10d420584592352081208ecbb3086a102c2f283f308b252bc38388470246219c08e852f26723372102c5e5044d03460688370835706fc84a404180820be466941a190660d6a088c34b06b501060338cd30356044464a8add03563034075843d03a202f46598041079a0f0c61e8cc9060e081463b829d273220740d04205981a40d49c28bb880832b7405e8cb3082206ac6068c95040a31dc02084430599081605e8cb3206a2ee482b87e7103504f607f83408223019c56e82ff02222f8462385f126522e1c9c4935925564aa438386af0b4216b4296935b19150446088813c835b17140af41ab99ce2b7417f813d03560f0c44d81ac83572b7409e82ff088e0c0410293ef1ec60fac129873d001606ac3a49388840b077456e86ef0df2081482792b3067e48ca102c73d035b002c2f781ab27121d1c95541ab8e56317209ed329176504466038c710222206a08fc33b180d044688192b481b71caca7540758be21e9440d406799d22d341028067066a2b740198075086a31c4a0f883f1082211481e88e70f86410440692fb176608c436883b5180e17dc0fb80e9068a4c7c0aa80e30e46457417b907d186e08dc123808b04e602243a286990ed2))) (q (q (ReplayFast.packedGroup 6 0x8262f3820881a317bc2f386071126410425681cf082e03243b589fd01a117461ba8c6a8b934f2c16645bf8a5e4aa22dec5a50411036e39e80db001516ee2d885a5164516ce2d885a515d913d62d085a523e2057c5aa44db88a20ed426d4479873a11e2188c12d16aa13d42d2949282f705ec188457d8bca16842d1821915d1098e1318c7b2766098c2c48c9284c7098c56185b304c615f45c8842903d6098c22885bb023e4c6c59745bb84c616cc59781a30a5e0264652457d881215f46de82cd108e169443393148b67098c2d985e5196116ce0968cb08b3b525c44888e70fb9166622885928b2b3f0c2bb8f05080e29ea2c9c5a5023d098e9d982628b1b525c239d26b1121098e8d4826315c23f0c096426384c64164218858d059a17b423985ed086216942bb8bb68b1b10c485b845910821f0c2c085898bca04b22c0cc75256a2eda131d1a904c511ce2f2840b0b01098e13184728b0f2bac2158bb688e710c423982cd176e1694a5045838c0247c42e48f9a88e7180485b8459107e239c2399225006511ce85b8459107e239c23945818b4a3c12131c4090bce10c422886010bde15fca3c878d1e0a116428b883f1082048c47387c328d6042c7268263244a0b32131c5a1287a150c2fe8ced04c515fe2f38435206115f62f3903318a515de2f38900864b16bc46a42c1881a079419282c08aeb1c443ad88c9119621e4820936a8adb16e497a456ba26e0af22a9c3ad1da51546797925d0bb9152e1328ed0891b1abc352407f8a56149c246807e8a6f041c29b454987d63b7a262c3eb0241041e262810709b9131626284d109a6399a2a3c29707b1150673a9453097e39aa29bd48f1ce50ae615c8bd682a72f5c15c8bee802300440a94515860e14521a1c307068514d61da889e86c316e42a1809906c114c6043929089fb0fac27e4315862a04dc91443438f2e20a41a1451fa5d2263228ecc1f060e309a28dc5ab06b10cc639e934100150abe217840708a621040e782ae82cb059404342af82520c1c15742b9843a2f1a016c52b0a4e123c286802c85630aa483e82490562458a157c8230f86077c196833105720abc1904519853a0fc496e91008a2b0e9c83589b4809f10a492a804e86c3095c95843598e52464c9e5430b843a309a129c44b04a5049e093835906c20c2c19742e7881234320a2c30f05cd04d609a81450059003e007812e8a23083c1088830818f4cac2fc876105f2031a0dcc1b916410166388841100b1143e208841715c914062aa877289ff440c9c742839696023c58640c7818e0a0a27cd2b9018913d63948b5489e3105c36c4029805248da276c391060e03c2275d4232815139e9fc922489c70c3c1a944df801641cc7cb874b1f4113768059023099a39d2010c021075a44f226dcb37073a2cfa003c117000d13660aa803089534f4459d44a78e5a2332147c4390e5a0a3a13cc5b104f1128611c8f26893f17b4457445b81165012153c2a708b50c3618683548937224447393ca892345bc2484497a2de4f2c5bf44958e7a0192249c441117d12469e58bda853316ac104c7292925079e21e88be825b102c21a85ef294204b40f3884111ce410414c947a833f082497f41978812179c2f88433033e181c31181971cb9004e82b88d9207a004a245c6791125121e2038405154d116e2249108834b10ac5ec419f8812069422d92cb0fb6067c3bd4485881610245b441a5a05e102422d81a5259511fe2038b5a88fb0f647b18021075644f223ccefb247511de0e787e32531040e3918185020511ce95c923b173504662fe811888e316b42d88af688df16c42d68b1e88db0ebc6b7445f9e3e3e6a0cbc1970e7d0936250824c82df0e9c0b7445b8bce1fea0ccc40f03310cd63b383348367110c0d9403b8ace00ea166c03d05990fd603683f4889f10cc48644458bde288215fc413057d10ae2f2842a885b179420586228857102c01b44278bce1024311400f8f96003a210c2dd1e850ffe2d883b5293d0fc6218941e80a71cac59a404f846a014c0278d4086ef16dc8af403d85fe00f21b8c4431ae50dbe246855e86b748ec59b43498a86157a1a3d2bb18fd0c5e2978c3084c7150c0238263015d011e02580470abd098e03780732445096e2a4825a82ff458c254838880bf05fc02f425b8e6a0c5a117c0eb1925039e9ab80e704c64f12073cf3304b63d1a063c3c7088e17f40eb820301ce031c2c041b981d62be2083c4d70996398a01ec3470372041c01e822e868f041c569422f85e603fc1178ece855b14bc666422f86ee2fea083c22f0b4240d40838fc30bde181c17e889d153e212493f422f820e08bc15686cb03723e6c03e839a859705244f042ad820e08bc30082cb06320ab47cd946f167212241a489e085974ebc3c641b9845e4ebc1ad411b8bde181c1d99474820f0bcc1178601206a4ebc083852d0a721e3408d85ad20be51cca3c411b8a5a4ebc7cd860b0b722274424927f05fa068c1a38b00820f00f4117860101fe4ebc18c82ad0f1a3e3c767852f020e042474e82cb1e7a236c7b884891912046c60040dd8e3e0dc201ec601045e4edc36593af0a860ab40eb85fd05e6178c286933f085a1e347d580dd0a2214547b88e9d0ca200f43728487114e3eba06ec5fd0a8603740598311040200b403c81b90b3e16842db872306dd) (ReplayFast.packedGroup 6 0x159c03e93b306820c4203ec5a500f90d062f391a915e1084e218858d0bce46a457141e7967e069600480db002e4ecc1098431034a079c98785e5207a20fc1f88fd90c5e46a417e834e834b4ecc10984310bda46a41a3849f113a21247ec81a508560bf45e441a5a766084c1f884310bda0692109cbfb03ce46a41dc400984260024089d49d0081002600480db0226084c01e85f120b252742a185b905960d042f384ff09e21fa4449881b07c50d062f88a85271e1fbc477931f06aa1c8c1a044ff8be22b8427f85808013002408945a38b5a2d12004c21301b652742ee8ae10bca0024a3789e106ea053c54240098be2181c00485a28bbb527401e85f1271e1fa481e87c3112217742f28b51064a1604670814f13c117762f8938f0fd241043e18543293a00f403a94410a5e16840d8814f0b0213c414c41b18a8627842b08ce1036231aa2d1ca6f29522b2a089c213002e168c08945bb8a5e2a4a2d1c5a305960f9a2d1d059064e52741a3803d0bde2f4c3038893208252342a185b902924182193d49d1815044e1098017293a302c57c803d17a617942f785b10c0e224c820948d0e0e2ce45498c01255614bc0468b65064e044a2cac12d15c113be20b85f1253e3974303909d000d084e109811e893b0a7492d434f9636065c5be4213869e084c06d93b3059a13bc82c849c8acb03ac57044efa35210f42f883f30b0e065c0968b50893b10f41f9849d0b42150c0a482cb0ac21c1c9df84ee8a1316b463544ef8b5a338224ed0b7227d0fce2f285e7176d0d3e10980db27660fcc165843d069e0f9423b80eb055a51121a7c34f092f179466b43f381b646a41dc83f288ef16b46684473877210f42f8929f0c0e39744498ba519ae286c3e19471000d0fce0d3834fa8822b4a109c0db002e084a17dc3f117a5084e603854317f64ecc10981490b72158438382fa868f17942f38b6885f710c41f98c0a8427150c5fd91a905f6168423880dd81ba14e459c84890e32127410942fb88622d942f7857685a701f45db42998b622baa139c59515a5036e63d8033802e036c5ef85e500660b3434294968067005c01980db05322f7c1e484190ece4ca41698b7304e616942d680410596310a139c417029217c42f286071122224c81e904124421dac187870727fa09ca169cbdf079210643b382d305f616842d285ad00820d1c1658ab2868f05241e493890e0e4eb42b283011d410bee20a85f103a2179430392ab11261f0c820922103c61db4182830f05662ac421c879685a74ca45c242b78b4a010214cc0db0bca04b4642400780c2001c0f040db8066324c3fc864501b509ce2f88ab72556311c9978c40801f00e40074033806631ea131c48926e650049044033802e098c019400980122242131cb2117be098c2ff88910012098c2d885e5068d098ea4e8c928067005c01940c989de3932019c03327660322019c5a108de00cc29c811f0912150c59c849d01ba1c64109c097042503266428bdf192601f62f2899c8067159c2dd401784c601f400b8c7b190a111c99383c906020adc06d40258b4a09ca00bc07d053231ec300949d002e00cc2f6802515762c9c2d391a917164aac17f8c4a804b2c84300949d002e00cc8d482ff0bca127c44990410f86169c2f68b8527d2414c0918707069e032495582d2802f527420c844703ae17f401e8017004a2aec5c58b2705f6312a012cb210bca00f420c802506ea11bc00090d126a206cc1a342d38cfe3102064c67f156100962f28b73082a16c433f80c916fe1abc1878543041200942f1429980fa098c64242118c6a4e6a03ec2d3293a0844169932700820a6403e835d17210a661699329042301f41318299206a0b34239843f0422125a239c47708e5084621f85a7293a0afc1084497857e2e32169c07d04c6328214cc07d05320b4a23bd49d16550b4e5618b2f0bde2e441698c52853301f41318299293a328214cc26300fa328420d8017048a0a64239cb3308cb169439488028533098c03e8ca10836005c1228cb10bca0a6209ed3d3242d040e561852f1949033e98392e5019604f203ec0cf04c601f4081844724ea4c9c125835d8bce16f2081cad300fa10fc08182cd057f179c2c6410380fa17bc0818c65023e4aac2d682cb1999040e2f78c65053a4aac15f85a10b461abc666814900c501f608182ff088e49d43c39059088e49d4993824b07921bbc18082b7092e23ac47787c310ce2a1403e85ed0b022eb42d285e50a5e1812081d0591749033e06782632766040c8d48ba48207040c8d48aea820746a408142118e5207b4a4941038c02084401985b1176e179433f949302062e6a1aad1691735084621f8473093e07b62f28bb6802f486400b81ec8413177ca014125a0821f0c20b930727d21db406581230d5e1a22067d3b30c02033c09282cd006608241088a6f15c216bc1a6c37515b1084614e8413087e17bc2f392b501a611dc3ed87e1057e084447388170f0212ac15d86710dfa1b4c329834d11661ad43a3938884132c5463a85af0ba104962d085a70b462d445a2853902bd033e21f85ef0bce073c25694930c0e1b4c36a88930f86410410482cd0bba29bc4828ae1155a105c064930727d21dac35980cf024a1bec1aa835d106e142423245dd8bde179c303889320821f0c0ee92ab0b02105c3b586fb01a1)) (q (ReplayFast.packedGroup 6 0x7e01b8053003e1d8421180490ff20bac4434049861e0efc03e401f806e052400f80d10092037402082f913c20f9206ec5a501a101268d48037029203442d0801f01ba01242f8811b07924dc438385a5008204842f88037176e4aa429782cb19c1048601b85e5291a4e2447188670c1214bc1658bac823717c42d08ba519ae4aa42d6852d02be0c42024c0dd006e052406885a1003e01245fd83c926e21c1c605938916c9037606885a50b5a010463a85d116f103468d480dd003e012406882f91f8617c4303889320820c6401b819315062b5c47f905309de1c1c21c8125077e2b22068c0371f862a5453b8a8f0792269482081250e0e034206ed1a9003e014c02482f9006e052404083b9023617c406e86071126225c820886502421054955948d0eda2dac38386af26724bc45d183b10d3214bc11f41218be2181c4499041063200dc0c989bd16ee13bc82984390e0e39441df812482372f3c3a18b6280fb01f417240dd97564aac63440d1a0a652345ad401fa352114402980370c0203742d08121023617c42cc81490a864eac09c82cb06de515c058817700e601c40e385850f1a0344143801e824303742d090b7006e046c21982db08b2210482085a5008205240f690b7215614bc0d8411b81ba16842288049006e164c0a4854327562fcc09a40dda16e03747e1913f0092046c54440dd824217bc06e412185b60b4a06ec049068e181c449889d208221241ed838f18161aa4383812516c9014e01b80dd0ff246a409085a101ba00dc02983bf07920e3c0a285f1029207140aa818d032e0b2c1f24197806e05240e28155077232e4427852d055a2e940af8cd6831b42dc22741458242037401b8053079201242d6814505962fe20a2c1210b4200dc0248053071e052406e8543026b0f6c420904118164184354412181ba00dc02983c90c0209a206ed3b3006e014c1e483bf071e012415b811f0bda03748d48121026a0ee43038891207a4cbc72841358bda42dc219844f085a109c0b18ba082430d1c303889d109249fc5e79465151d037631780410bde181c448889d207a21241ed8c21265e2f02029c03700a64142068ca9915360634551407d861e4fc4068813480a700dc17c80530b7201f2029c2f9006e191402940d183b60a9a029c037028a0c3c22485a1009218043c68e4d1ec605242dc85c5012e070c2f7926f1ee205547c084b728e6181c448903d00a609841368f4f1f4a092492486a0812f15541684053978640b46154049889a00dc029830f02e2153c1df93f1225a0924957904f2566174c07a813503860484112804922ee0d42029c053089a00dc957807d892a047a029c03707920b1401b9327089a0bac93a4037806e0c641798004806f014c01b93b3235201f48f8853909ea16ca03ec0530b42025c9d9803700fa46a414785ad167a04b45a540978a860372029d3b3006e01f45a894a1167d00de2d891a9006e014c2ff88910882179498587250e4e1c8c72e815702aa224c256807d0c021d9c3c694a125b6074418c8005276e0c4c0cb844903363f041c382470492025c7d586a304aa03445bb42559f3636542ff8893208211042f2930b2942207c1e087070e8a09547d28335067a3ef48534197a0821f0c62c8b9905de4c1c15992e480a7014c8d48037032e11042f893b30b0d091e2248247070d014e03e93b319ad00de01b807d0bca17bc30388930f86014ca508bcf23522d8c95a8a8e806f46a403e805327662ffc1a384350bde00dc692847e85df19c482090530df6410420b92e520a627f4418864f0d460c32174cb9905d231620c3d0fb030d0bae1f1824a85a33a842ab835082f73a9444940c9897a407205cc1ff040644cc9194051a466014442c405380a6159c18c800506e2160c2b383e306ae05ec17b84891ee214e417991a9095e113416a82d101ee0bac17780b9069e3d3c7d7802f0cea120442687fd048601ac02e80c91f010b462448f711f1e411476785d510b2438c37582d1066e3e9479e8e4d04d60dca1f1c56709290df603880ac86e30c64002860105f24ecc3c6434f8a72122495b833728b2482a18bc4db18590c461568ad085d3104c2f381e0842714bc63587431759054618b8a9e80fb0c6417c800480a70c6400282f90632001408f817d02a2014c2d0813880a7180418c800500fa17f422692b927660a3c3c6845f00a6002a0d2c8e706b5014e5a8812d00a5054608f85b10c020c64002807d27664edc0be802f0bfa1134101803d03ae1e347cd858b1f0243440a8848f0b6e429c7b887070e3e1c6405b8faf0bde06942f2860711264104829948d0d522dda0d2c14b1f56144c7c784b119c1052e32886a314521ad209cc543168101f62268139029602e48ae8206800b069403e800901b6005c10983bb061e110c2b382e90622441c448800506830a3ca4b431188ca2bf2174c3bb08864fea155c1b914dd0a3e2f285e715e1084e00b80db001201f40d282131122353c147837d09510a3e1be8afc842740f44738213092109de9978163207a22448ed94970b9a180c1474213a65e206c53441e7891e158a0d9c41906e10696004807d01b6005c0d24005a5fa00120d2c81f293a46a41a385bc800b0eec187841903aa4cdc0a7912719060364174800504ee06cc34682ab0c6645da03ec0db001206940f380170426) (ReplayFast.packedGroup 6 0x35e0bc9054812714bc3b24033852610bca4d40298052319401280290bde00cc0078ad30126035c05382ad0c12182c2f2847681af2b4c2f78891112640f4473904101ae4e3c074931f2092039433880dd02564e4c38383c119ad04ae473903d06c64c7c0e8811f0ae2125c41c40dd8d4e1b5c41988c281af224c82083a2812700cc0148ad301ae029c66682ad0125035e06b80330852003c0148ad30bde22444498897207a239c4098823101a4e3c0748363263e412407181550e461b44650834b190a0bdc83e81671859035e01480d6812b0eb445c4029826a00cc014802502562f4c09980a70272025406e4133804a00cc014813502562f4c3b380a702721014a2d883f0e36047c28481328273003c04a8c50826b00a4556412b8052009444e8849025610cc014800f025f4e7c629412b913a2124007940b179900a62c4812b086617c42038033025e290446e883f108e40f44738867205a07e40aa80e30052050c2dc89e1026651ec25584450e461b448b1819f0b5a32f483e8c888267050c4f085b90be210cc81e81f901c640b40aa88e711ba182c2978ce1191251ec2558445033e1c8c36882b1197900a6014811e825f00cc9288ae0825b1c6c08f412b80660094549812b004a00cc20380a7086a1164423886707ce182a095c52f014e300208ac5b920ed03460b5831480fb00940684033804a00cc2f78ba50bce2fec5698c6525524a64955852d055a1f6c81e88e706c64c7c2b7811f035a0fda019c025001e01f42f381150bde2f4c21982db154e00cc09683a9023e2abc21380990b5a2aaa08ac07d0bce003c08a85f108660b6c561920f0e361654213811f01320e6a08ac07d0afe0094549407d96f217bc007840700fa2a1446e8b9112c204ac5db86c702361a1c5d64113860e0e5c0fd40dd8dc231ba06ac0d501b5035e0128bfa80a3076c02840d58e362e1a068c00f17d502a60128bd280fb00945b2406d801e3282033c4050bde0fea028c5e30a1a09ea012c02500a24c9c0894051804a047c95880510b72150c2fe81730b2e095c03c80fd091214e49aa40518b72150c2fe81730b2e1134872825700f203d40544025804a07ac1f5939725160fa40a19329027e01f406c81bf01ae07fc03681c307c60f141814025801e009402880d100ce14b42978c5301aa52741338c7481ab035463a86c702361c6c63140d5835a31aa033c0d10bce01442f686091122224c47387c301aa0374a4a80670246032c489916f293a31849e58171209e04546258315044a175424785290dda149206ec0dd01ab03442f385ed0c1222444738051001e035438d8c6481ab1f7462740d196f2014601285ed18460354a4e8025001e04bc296852f17222edc0288171209e0f0c2e985d501a22eb2028c051173504be06a85ed01ba2774092d49d176d037617c801681ab00942f6800f01ba308c06a40dd994215fc5c840d58e362e92012c00f1f86009455380d5293a2abc2d287292116233446c83ad11ce2a5c9e582f5154903560078aa700671c6c55440259f860374223949d004a14b45428ae101aa169439480512116233446c88e111c6239c40b87bf244a4f2c1f08acb02e2413c18a80330baa1abc16080cb0a4a123c1128ab481ab14b42b3800f002e169439481030912171408d80d50d8a1c84331863520561b9c8ee4025801e3f0c06e949d0bda04940128913293a17b42d286051122239c9e582f9157500962f68017004a2b1c2d28abd294e05c48278707062a08942e9814703cd04967e185ed14fe244c54340d18b8a438c0e580d10279037600780dd024a3f0c2ce4125957e099c56b40dd801e3f0c2b386c70b4a037498a88930f86522c065849502e2112c82780330baa14b429486f90a020b8a08dc5c5041503460e5804701a1037653f871b150503562e28489267209442ae40a9815233b2068c225026e071a05cc00f031e0f2a03ec13f00fa05a419480d680fb11341128203026608142e984c480a316940284061a572047a028c397094d00ce10180510171007e54a92ab16d1003e0198319003e005c9d9800f068e0342007c319003e00242d2800e8067416401b400f806e416400785e70bca01845db400f806e416418c801f001217b4303889d1092224c3e18033087a39740b08891253e03bc076807d00c200dc0c980d5087a0c6401b819316f251c402981e103c6273c00740d587e211ca03ec319003e00242d28037265201841f98319003e00242f6860711264104019843d288200dc20c932900c2064c03e921b0e0e0354a468ae081ab2abc53d88fb09dd01f621e8e5d02c65104567811b11fa13ba030c319003e002403e85a500c101f618c803720b2353c11586af0c8a1c74211801f006610f40e881490012159c2f3807d01aa0a741f884070a3220fc418821b26d9035613b8b7480c30c6401b90591a9e191400f8033087a00242f6856703264a7c3038e5d01da2244449889d02c640f43e1884901ba0fc45cc82e92916035403040dd806e416432280dd16e9048607593ea823710f472e944102c62a0208bc5e10411037618c801f001200cc21e85e71cba058c62d40d18632007c00485bd006501f65cc8277174d01860fc81f700c2045c09787c706be280c0b18a2280a740f40e881f90a22001a00fc2f7003d01262f886071126074420b89fd09dd)))) (q (q (q (ReplayFast.packedGroup 6 0x3b2090c5ef0bca297c54692c7100a1f0c56e889306ea181c2d78a90820f03b406a80050012041c21f812508ca0b34090412594be2a343a68a8e820f01640048b6481db0024193800900b20354002843f01da041c5b281218bce2fec8188bd2820f0b341ae8ae3024a2d7a076cfc314ee2a5452f8a8d293a026c54740d580360b3402c80090b7a179c1a38d51275e041c5af40cd83c20b3202cc0090386001402c8af917d601d62f285ef04f101660048059038640d4066824515f2302ca4e809900ea033e1928c00819b00241938009038640d400285a501462bf498d8bfe814710a43638d812522013c94285591e62088c7c980430dc6052c7ca4075913a212417d8bfa80b32a4c004c5f10146002402c80cf00ea324c06682cd00822e1462283750b7e3222066c5e509262c8203ac0cf00b200140518075059a04bc020407580120164067881b0fde23bc2f8843d0f061b4c07591c30ce21fa4820800503a21cbc06a85e5288201d424985690a5a143c41c80cd0af90356051800900b2033c40d903d1122035442e834081ab028c0048bb6819f016400280a301a9016600480a300360b3406780db01da179402c40ed88820afc5c540cf81da033a066d0410f86105c983905325ca27f406640cf80360b3405180cf02e2036a067c0091f860682004c0a30012070c06d8c9303122c82004c0a3019e00241668245024204be40d903d11221fa482080ff0036028c09785ff103640f4448801b0fd24104097832501d633842db82ec825f2cbc93e8b508243006c06acae11586062453740cfa06a006c00781210146207c0b540a38be2028c06780db01aa0b3400d949d023e0264237812f03460b6c3b2852f1705068e06d8b1d26462e02097c0db14fa4c8c53240d5a93a11042b382bf01a9033e05180cf03465274007843d023e02640e9881b0fd240f43e1883f03ce0fc409741e7974a4ad463241db80362cf42d6819e83a7006c21e85f128de09ca0d1c0a3087a04840f040cf81460b3409082cd087a0782051c0a303862ad40678245013252746428b21191214bc0d140cfa93a159c06d881f019d028e21487670be210f4051881b01d61fbc477878301da00142e4804f0d8e4a4407f8ec71d6e4a142ad8ebd01df010c0a540ed90361fbc47781da814710f421485f1038600140518add059a0264a4e929115a62b0c4828aad241e0e6ca058707090e0a740e983fd2886210484690750e4e1c9407780ed1026032c36982210575028e21487670ace028c36392c525221b3481a8235250a15641118f931e62010c0a5939102ba29ba0d0c43d03ce006a066c0cd0c9e06820f3c58d059907867e1858c83b7172400d41d98bca2b820e4c42b196105ee54a817b17c905161178144838740d400d4117860a045a0d8c01b15e5067e00d8b1125562b9a0cdc2670599065e00d8b50831f426c2ff418d875e048ca1b4189891617fa0b5c16b14cd05ee0758c0a82e3099c55d416b84ce29d20b4c2ff0035059e01b8a6682c3087471a415f853a4f720a3d141222a07ba0a2c565157504f603781888273455441f413787260c7a09ad141222a07a2099c307053a08741c9882082630e9c218842c82570ebc1ac4125903e041e38d8b6281ab03545c040e984ce2d4206ecb2304ce2c9a067cb230e362c72028c05104f502a621b849c80fb1684083404981b631f2014c193006d001618c800480130c6400440238bee0b7a00fc1d90045006e01481350092007c00d8c6b0b8a12242f885e700fa1824296815f18e901f644987c3208201f463a4013a70a004a024c01b026a31d401485f10092007a014c01b0151007e00d802926522de200dc01b019e104c2f3800f003e00a4a4e932902361b1406e812303c21f7c41287e1102e1f6c81e80e9026e171429c815f0b4a01042a18b390e0e198c1a2827b0a1a438c0658ae1103632c4649804505ea30ea06ec5c5267233b42a28720819f007c29c80cf082a17142f2821911c6219c46c80292652046c36287670036003ca4b804116721c0447385f1263e0d540bc8723078646aa067c0292652049204ac2f716e101f606784f0803f003c00f807d15b24ad43f288e5026a338482b8ca480fb006c00f807d0be201262f38193012a179c2d68048812b16b43ce905680fb04ac00d85f1003e16fc20985e70052003c09a8ac7154616b434c83ad01d2181c09188950f3e1d7439185f10c0e224481e8441257616341b18acf008205541e185b90b3605fc0e4401f80524ca45d6801f0bca1d9c00d85f100524ca4012800f00fa224c820908b01b901f6304852f1509007e0149329003e52745d8401f8256003c0149329026a2e5c54382c316e214bc305821d112e203404a401b80520c0400f813500fa10340149329004a0d1c00d81310e22422c46c88df11c6239c41287bf256a2a241d6821d24d20cbc09183df244a27840204131826a0094605401b801e007c2e2801b026a01f40149329004a2da40988b5916c20eb410e83c31faa1bbc08d401f804a007c600412b860200a200fc5ad001e00940149329025604d41a385ef003e422c09988e2826b5274014413380524ca4012834710ce17bc2dd860882572d7c5f48a8d0a5e17bc95440dd972e29fc5c7894f16be14bc06e40e98be205ec303404988820122072c3ad06b103762f8807505bd) (ReplayFast.packedGroup 6 0xa617980048047016401b8029004610d42f7804f0391008e01b85b1085200dc9488707258a016421a8023000a0bcc06e804f005211e403a82450bfa026405981af020604ec1ff805f080e313203ac037263601660118037009e00a402c82450232328202cc023000a159c03a8059092901d601b8029009e3282011c04f006e00a400282f3004616c40318be72942028c5f84023800a00dc179804f00520b5403a80790bca0da49dd84930e0e091459c810318a627b40114079806e16c401b800505e6013c01480a3196101d6002803705e6013c01482d500ea1794249824518a627b420a80230a5a040c2db818f043101d6027803700523284a4e8cb0809f00dc00280b7074e01d406e85ef086a0e1441f8841108e239c820886724821c8c02785e5085a4eec24f85a10e0e0914a188543030602242b0404f816e00dc1c2884710ce01e419285ef107e239c9208723000a01d406e804f0e3609140748ce080f3013c5704075806e01d402780d51815013e002803705e602dc20283a708a200a40c9804f0bde0e1483a883f108e1b4447388670552490439192c501b603bc122809900f2113406e85fd040e02cc07680f728624af41e980af0b42458c863829b1c9e05443054079806e03bc1228099016e17bc1d3840520ea1b44014800505e6013c21492910d8e1d9c06a819308e201e2077c037000a02dc2f783a7080a41d4368802905e6013c21492910d8e1d9c2d3807881db113406f824920fa0ce41c640e98bfa085c1bb40dd81ea457206ac005006e17c405b8405074e10cca2180e322ba4b2c41f88e7089e055423d8451048a41d492086d10e46037401480050c021e3406a40dd88524a4494282a90ab2022406d84a30889036e214853081ab064c23e8f63277a0f4a067cbc30116058205bc063016e01d401b40b799ae001401b82f3005210a43639291009e1b3438b80b70b6201e6942855904463cc47c980ef1f2900de03c8589006e00245a84079800a0be403c405988360c6a01bc009006e001406a82f300b2005c0d2883e80b3001402c82f301aa002401b8017107e033c473852f01b61f7412240db81322d1200bc435002d033e2149291000a1b3438b80b70552021c36380d50bde002441f884711ce219c920860b0e46168406d80cf23e1036e9b9824d01e606fa00bd41f002e116206ad49d00f3002459f406385f20012012c37f00c9005e2028b0e80130014179801a800b0014a4e8025000b001400b8079001201d4649402580c601e40048005002e047c0128385108e219c55a83250132322205cc3af26a501e600480791642026e166801a80f3159c03181690012001400b949d01b9018e00280170e36009664280098012018c012949d000a005c2f7932300f100260028063088e00240128017023240d412293650b4e527421f849b064a127c2e785e518ea338414e93cb02560d9c47586af0641018e00480250bde001400b809b00c60c942d886070bce17945d28bad176e026438d8bb2813700942d88009004a10fc2f78005002e026c06d8245059a17f406a8385026202e441f884718ea173c473886709da1e041928cc70e4633840c2837681b71c6c06ac07519ad026e0048025087e17bc002801703ae1d8421486c7258a4a44383809b048a0b342fe854301324344285850d010e02cc06a8405070a3c1441f88470b9e239c4338781064a182c3918c6b0a5a50c42cf84ed254615642518cbd00be06fa06ac009004a001400b8ccd055a0c240468cb9278e0e0a04dc02508524a4438380050256005a004c025000a005c004949d013617bc7e180d5093e181c56e85af150a0d3457040d591261f0c9638a8481370094004949d000a046456e93cb11de219c0ec849e80f301d45db4063912622743e18849258e01e2004c009004a001400b8fc3087e2b4c04d8a84801300942f78005002e018c00481d90f7100260028017004a035412285fd059a075c3b08429252202648688707000a005c01280630bde064ca3786070b9e0c64569920f155a11e4078800915950356031849f0bca2b8421492910e0e03361d7851a80c7018c44e4079870a2e92031c849070a2b4a012c005002e01e40128063019a2baca4e8b5101d20b343889389162903360b4802480c729bc21f80790199009603c843f0bde009406a8b3f15d6179c818857728fe145c58a85a10a5e048c36580631689035606a801b059a10fc15f8ba4819f02642d14025800a005c03c80cf0e36009206ac005002e006c38d82cc819f2cfc21f80cd819a006a03cc005002e01e408c8245038652740744079887e17bc002801703862cfc1ee883f11ce1e0439180790b122d4203cc0050386005c0eb876106b61c6c12285fd21a214cc0c2850d01fa01e495e4059838629ba012c2cd004a29ba004c44b022d0016002800900b22f9406d80cf00ea2bd2067c005001201645f280db0336006a02cc009000a17bc54580db00b2006c5e58af5081a52743638bdd086a15fca0f83a716ba20fc4208843108e233c942908d11ce204c411879f10ce1c1c09180cb0f020c942d8804506661d7c3938223043e518202cc009000a036c166871b1aa22f72002c00900b2035400280ed0bca041c2288b650bde048409282cd066a0dd409780cf1fa64ad45e640cf8f86224c067412f836216fc57b412588ca)) (q (ReplayFast.packedGroup 6 0x7ec03183d31ad2019c0f6819f038e034c0b7419f89da0abc081412f825e067c00c81c3055e0372026c04d1c72042429c8f54809b018c07180810446013419b81231fe213cc27d8349040d088e25782590d3e0a2c13f8f591e523cfc326866f0d3622b4851880f09123d420f7d2930e0e07bc061c0e300c6008e002928503260f4c061811f00461cf42ac85ab1ff9030e96280c283df05b40d281af03de101c9428063024614540d34221a93a013a10fc1cf01a60a7488f421b82da00245bc41d3a5b6017a0c8d041102610543b793a905790606045804c819306040c880c903a639b210cc21122ed084e10983af075a059a109c161076e065a101c5c10c3d07f6108915681d303a438880ee83cf3a64888914283c30e44202820d1ad23cfc7ae883f05b245520efd16f00bd075e0eb8e231dc2097476d41d783ae388412f8e1e83af09ac2a541d3832212ec73c41918302032426884b91cdd032626a84d3019106062a0945309ae130480c4153883e138a015c353061e0f5a00ac015005505260a484e10dd206420a4c4e1029213242588e6e8293399c25e9004823307bc07a843d0349041e0a4856c820304a4a5240139a76004a07ec3af0be61ca42d5857481f30be407b40df824a00240a540bf9e460f0c1f5825280eb04a484880748093040c0f0815303ae022c031804902520eac026ceed1c724d9c9d240258b5608f2004c1190202091401b80f30012017c1228101087646a4033400985f20bfc0808245006e0094a4e9217088e080c84a80bf01fa01dc69592190bd6048c00481eb0336076c02681708013037c02481d703a610342d58729075e1c4400440df81e6013c033804d8e220332012c41b088e09140ea80f9280e175c84a9219009a037c0608025080103e60c080f880eb0c1c0949416800b003c00281fd073a018c0f34005801e084c00281070752018c0cb4005801e0e3c10b8075000a028c10c83a903be0bf40cd41df886a1024069941f107e210447387c3244a077c08f81230ad908661d4812a842f018c01e4213876a003a002c0050749082e002851c8413001415c4207800a0cc200cc00500310816002839883ff001421241fd800a32720fdc005100107be002934e83db00149a341eb800a2c620f3c005159907860028ab883b7001462441d9800a2f8a0ebc0051649074e0028c96839300145dd41c7800a2e7a0e1c005198106fe0028cba837b001466c41b1800a2d9a0d7c00517ed069e0028bee834b00145fe41a3800a289a0d0c00519b5067e0028cce8337001462a4197800a2cc20c7c005194506260028cb4830b00145a94183800a2bba0bec00516ad05de0028b4882eb001462f4171800a31e20b6c00517ad05ae0028c7282d300146334167800a2c2a0b1c005187905860028c1e82a7001460c4151800a30520a5c005178d050e0028c2682830014617413f800a30fa098c005175104be0028bae825700145ca4125800a2dba090c0051865045e0028bb4820f00145394103800a2e2207bc005192103d60028c8681e700145a740f1800a303a077c00519c903b60028ada81d3001465440dd800a31b206dc41308a9036622085f7047623ac3f4931f03ee1c8c26c40d581ea037a05ed059014502de0028c5f0e6631da059c4e90ae6002a057c48926761dc42ae40a3806e091492880a3015e06d40e081bb272607ac94591d507d60fbc93d81fd0b3502be01b8245028616e409f81c503d203640b640a3806e09140a1928b0b720b840e38177037d01f629b807d01461374264900e81471354a36409b800a319c3f58ca2813300140a94093800a30e2044c005283501e60028cde80eb001456283a915a900ce202803280e300146044059800a4e3c6484037a0b200da01fc5c7007d00de1f1805924a2050c2e18281006e174ca12406d8bea0e3c036405980b2019a036c72908824982033c005195d018e00280bc80bf001466240598e364ca4007404f800a33aa01ec00515bd00de94581eb028603440df8175038a01c42a44017800a005a014c00501d63242011c0052681006e0b187331d69005e1858c5e801f001466a4009847a232446588e71046493c3c04005800a00a4007400580c6005c00480050052006c0118d25005200140364023965615fc587401b802e002400281671a4a2afa00bc02317220016002801700be013c2d885a50b5a0b34020819706ea1c44a379389162500160318017007a006c01b84050bde1d9c002814107a641d41f1811f0d8e3d6c04c946f005e05f403a8058805f00bc247814b1ea1006e01e85ef002e008c00d85a5059a019c08f403d80be00f400b81a70b4a047c95c809928de01d616d847080cf16c404c81db14d5017e01b8016807b00f404d8059802e013e0118298807b169400b40378b4a026a00bc0630bde00dc01e8017086a15da00bc5e70bde181c44987c3258e410400b908b168500f600b8023007a07b4033403d806e008c2f7801717560b1c573403781361c6c04d8267002e335a00dc01b007a1cf4032809a802f018c00485ef004600a401b85e70c0e224c44e87c310924b1c0278017033d013e2f385ef0c0e224c3e192c7113a212453181bd14d500de0148009004600dc02784350e36047c04c8059136a211c43382130c150166011809315d1013e0118ba4806f008c7e180671505) (ReplayFast.packedGroup 6 0x33c006805b175a00641678ce08033329401280450366016c5d681cd00f21e2400c8b4b103e0a446714045804a003403c801900b62eb465e806902464fa404287890089021608c807880d302140128cbd00f2006402d8bad20861c7406c8045a5b62d2a012c01915ee003402d8bad293a30141678be900f21e2c00c91290189003603c8025008a00340638be900f201143c48886801b009465287db11ce1f0c98f800d01cd0116022806901763002062c1b3020502ee06780250fb640f43e1807900b62eb401380d90222329a034c045019e00943e18cab02223012022c0790f1601e43ed8025019e46440aa87e511ca1f7c142887911ce016c5d680450b4244a40428041007615ec0d987290be632ac560800b0af2116c1c0853f20a64b943be93cb1e9e1c3c351867306c901160348078804b03743ef879f104a0a1403c801900b62eb402280e90eea1c1c05d80c5197a32fc012839703320dac5a340bb80f21f7c14280dd008a03a43ba87070f3e1f6c473801909f2009405d9237168d02ee06e80790fbe0a1402280e900321e7c3ba870709f200943ed903d0175009657b8025180503a603c801900b62eb45a58ce30b5611b40aa815d2322301206ec7e511ca01e402d8bad01ba1e2482b8ce081bb44a403c40cf80322d12022c7e511ca016c82b8bac80330064067853b24d90066067805b175a037407682170032034c07a80ef25f61f843ef8817104a03a40228301024103d63b3841d1e46008a06ec2ff01b9033e3c5807880b703d408e8127019e00dc93c805b0081033e5a280f5023a033c152881f0489033e07a830101ea00248d48be9206a2f4454880b5285e033a093c11d0522021208ec0f5060203d499480ed024205dc04580b500c6006481a81351c6a087406e4119a2520212088d2db001a32f207acccd006300c407a807908a24a0c29d91eb023d00c60888c0100f200c45d680bd0e4603d4a31883f168a40f405d84d906c500c656c80f5006210d42f4903118d504460188c6b08a204442f9811f2572039a088c0f5086a507c228883f11ce04443ff811e82234ae48b48cbc81eb046467040318232338401880f523522eb2018c031194903d6205843508b210d403c8451107e210447392250476047a02ac3bd045100c621a8031017a2eb483f80790062046407a8c0523d2015207ac11915b210142fb88dd01e900c62028111023a3004202803100f1047656c8af705e617dc46e8b1e82231144096811100f100c621a89b5107e239c1d384510bee11ec98f8031089d046603c8785110e14ec9268451023e1c6c65241118bf60a32087c6f90239040e65f818b0e7a2fd479240bb804e3372029c5f7088240f447383630f0248dc018c1550e4600c408f4039881610d422b883f11ce41242fb903d2666113c42090410f864fa42f492e520a641fc983864f0e1200e428f805302b2055c05d87270d46044207ac2f31919039e3958cbc80ab17ec02a8084818f031c0624085997e08ca02fc03d00c6008c02f871100cd017e042803d00461d9c3c680e700c6017c3c682071f6617f40b986ff22c1039e002803d00c60f32042c03d009a017c08b8207264e03cc9c1802280bf00f4031805f0362071c095808509d6470c09880eb01f1017e038805f007a008c031923120ae019a061c5e90f8606449f493070d5e048c065937d0a5502e60498067013b08740b540898f1600fa017c1c70472040a011c023005e03ca02ec05d031e1024095405d880a103c098403585764554408402f809e494401a804f293a00f402e8063040a00bc1e882f301fe00a475d402f807a013c01a949d0d8e018c10283d11eb6022437186f50df23d74a1c8093005e046c073921f228d0226a4e8063040a50d202ec05d293a018c1b0811f293a08141ed883f11ce077a02ed49d001d00d6027805d0069021639581c680bb0d84103403585ee0bf401e8063014607fc027949d007a03fc01482590046001475d829705120a5413e8ec51d6e387475c866f00ba00d426a8ec1009e527401e86c70a5a1be49ca8403010900a60148070810b001407f811900c601d404285f70052043c0fc903d051220fc241845302d102160d7816d034a069c27681d880eb00147b14035806a456c32f4049881e0c1c1d09421065a09c413787130d2a02140934033913e047a011c03d009e08840118049001e013402f8435136a21143e0883f104e10a494887070066048c6a080cb021a065439587a0809b018c03340498046013c11080630092019c0268075038e05d4069809c80eb045c026820d10860a1421783a702de04a406586c726e602e4097404d80c606fc0b48131031e0c1c20680d3025201d404d82f701ea10dc10f40498326018c02481bf0262063c1ca812905fa0f3c0c081408093018c033819300c60e9c17e82f3079e4e340248237242a1b8c0f0805e8047013c11081d3009a1b2404488cf0046030c03181a680471b2404488cf01c60c6438392850046048c0d28033035d02260c9806307a6018c07182fd05e60124033820700e217f4100805f0126497ca19404d809e08840e9819303de018c0fd83d3009a064c0fd806307a635a4097808d1c7202d417b827f1e7e067c0b4819b02ea076c0f6808908a60b5c09c419f80c6067c0df8131031e03d421b8307082604a410f419f8326))) (q (q (ReplayFast.packedGroup 6 0x2f12001cf2f0006007e71a81091d6d005e17c949d00120a8c06480ff06020bfc29d831928723adc63a821d187500562f493352531002617f830101f2013418c8015002e007c004820f053a0a7c150802f03e24c9c016821b016e05d40128239105220b4411880d009100be07c8009053a007c00b804d06320bfc17c8301006a05b407580af1d6d002618082f905fe013418c801f002a002401680350786005c07f80290aa5002600f8015009a0c6417f82f906020024994802f006b50e447a822d0df214e41e3808f0052389a017c30105fe03e4058804d002a005c017801f05f20c6401a933d049e01dca4291f90aa21be429c808f1ca900d602187110069010e2508174806b104401a810d038d00d621b8132805f4ca40ff4009803e0be4180800900f600d40e7802f1ac500d600a9327003e02c4026841101f20bfc01a8175016e10dc1a140358012007c00b80b1009a104407c82f9006a00bc0e38437060e0e4c8aa93991012204440e826f28260414054403581f210fc17f804d0162104400b80d30576204440c87bf0bd2079440a880b003e005418e8831064601ac35780a7011e036413a401f802e0054058804d082203e417f830102a20a7400f81f1005a037c0a181cf01a600d200fc3010162005417f8151029603e4075843d03a20a7400b804d08220be4388801f0786015a00fc3190286082c1cb8820802f0054026831901f20bfc180801f02a2010c10481d1087a01c41e1801704164e64475922e80e30c040588015003e0bfc0a8804d0086082407c80eb087a0a7417c8057a652054409285e901a60c74a06404381f20c0417f801f02a20a7400a80b1009a10440f8802d01be005c0e785e901a645543ed88d903ca0caca46402d888e002417f82f9060202ca00fc2ff013a013200ac01524320bfc00a804d060202c4091801f02ce07ac10e80f9082242540659413102a1c44947401f802a048c0a6813b003e0c040268319002a084c24482ff0836051c00480f9212a06ac0388057087a03ac016808107ea229403981a91d7a3adc75c8ebf02ba196402181390cf621348798136805b122429c9437048a16dc19d401f860202fc05a8015001203e417c807101d603fc70e4015809a0c6417f82f90602033c23484670df2118437780f3002a476400880f1005a149c000850b003d00561098015021702d405f8e38802b0d9c9b989e10a1a4d9419b801501c1033e0678301012503c68ec9372819f03c4026831905fe0c0410e81eb0116033c008918f1c99033e17f8b79009a07ac04581291c52013405882ff16f207ac16787e511ca527485e830108220cdc06780b481e302c40268411063203e417f82f9060203c4a1c8f2f021638d49b380b5274a27848e28002821b034c086410b821604c4092810d02a104c604581eb03060436a09938725f503c6026831905fe0c0429c80b5017e50bc71a40bf811e02340b340b1a93a02c410b818881674acc05f9365078e44cc37c937481630bfca4e8171081a0c0409f821d01f20be40588319021a504c40c87bf102240f401193290392522c2e5938f01e24acc19f80b2821b032c0699095039102c60b8813f01f205f404580b1001203c40758217031208742069411021a1e8ca0940b182fa0724069804d082602c2059ce8721da43f447a8e891d2a099470d40b1825208740af80da815f0be407f40a182c636ec0a5405189121d8405780510aba142c05081648123012c02c81c10f1614ec30f404b80b2070402585f90501012e0488157009602c40398059036a07040dd811f01660a0429d85d3029204c20abc09100b207040dd855f0ba63aa42a1861b1fde1bcc0774131823e3fbc39e80b2812304c40e080590a7a3aa401f8785014206d40dd84e50122047c059873d077e5092098c1bb0382016429e8ea90abd03be0988f771f2203bc7b541498c3e0efc3c282190ac104c60a4811d02623d920a4cf7501ea3da2048c5f91d461394754859680b302441e1800f00b20e3c04883bf0786028c02e81bb13c200ca02cc09301220efc1e1803d02924ae41c7808101b2003c93f883f108a40f4406827500e2019c10e816b0bee0bcc02c414981220f0c08f83bf0146003c02e838f113d024601e80912652017a0a2c4af0d3504e625790f4826f12bc24c400d899a003209ac4cf001904c6265800c811f023c006412f89920032096c4c7001904ae269800c824f16a400641218986003208ec4bf0019046e25e800c823312ec006411189720032081c4b7001903d625a800c81df12cc00640ed89620032074c4d70019039e26a800c81bb134400640d98d32003200ec67b0039001e20b8006819f14e413140a7814e046a035c4150ad5007603589cd0485004600e8010819305140bd40c79c863e140848ec4816702cc45140c5978a03ac60b408d811a003200dc009003601b617c82aa8037002457c806d06ae002417c82a501fe09140c5873d003501b6004841b0f160a94a4e853b15f22cdc0d9824516a2187c2218b2f0b4211ac388806c80fb01f4283800c81771ca456e409180c60f42042c317076e0ecc1d08b3480f3024400640698a0a0324006405b83361c6c0b440458a06052400640318be61ca42d59260804b05d40a88137033500662f484170f86410427881e325ca176c246400d8062333403c82a3293a) (ReplayFast.packedGroup 6 0x12e88c8004809344e400240478c220012021c60f000900f62da80048073170c00240378b82001201ac5c7000900ce3c28004805317ec00240238f16001200fc53b0009007630f8004802b187400240138c2a0012008cf7301ba3dda007c111023a3e12006c729009900269138005807a0024008800d052a003400780050026005475d4013801e003417b8028801b0044006800f00c603cc00283d90092004c00e85430b6e011c1bc940f1e523aec04c82f3005100760078005001a03cc008806307b2012400981a5034e10140194013a6ce004c021811e8027159c2a185b7008e02b4a07837d00e601bc75d8f3f1ea63c1c075815b00390046006800f00c603cc002801307b2012471c853901163d540b081410296042420284332596028441f85b7207a07cc00840138026003c00ac2f701fd004e009800d00c603cc0028083011a14e434f80c705ee03dc011801502123d547c4827d0841005612c8ebb1d823b241e9827d0512007c33583571d72193400a40238dc63b3c00780288027001471c8e1d04fa0bdc71b80f705ba391c3718e4c801f003c0118767001a018c1e980052771003603180a300be004c00283c500ea0bf437a86f90dde3d647aa80a701ce037408c800d1c723d5c7a980a50716487c0db83888027024c009804b014601740028435006e114c3b386c9242a1b3c42180230e0e1e7c068804f001a00d408f40138096050400980a300bd004e0c781a30146045c00780d1034a004c0d086c9242a1b3c383804f001e0694220800d01b206f40938038809f14e42e28489265a2164028404b8146045c02583d100b2003c02781a30282063c04d81a5285e004c71a81a1011e1b1c053404f8146012c1e8805d022e001421a845310821f0c027805702e2016c363811f014e003202bc0a3022e012c1e8805d000a10d422988410f86016406d8123022a00ca027d2fb276a066a025c005285e02e47944043827a0574783402f8f0a185a006c00d0df200ba006c02f001a16e489493e7000600147cd93b9009e1bdc72680e91f4900be021922b000600340258217272600ba025c043001a4f9a021c5b902f2010c2cd804b00d21cdc00685430aba197406b86a080974a040258043000600147aa8f5702223d4a021c179008605fc025c3c50121010e0bc916300860e241e1854925020034948878c80870004006825b0e6e16442c786f500fa010c981918500fd010e021804b1bea03a4683404b8256037468740438086342a006c04b0bf2043c006404b807a00342dc804b0012001437c86f5009e3d5c7ac80dd1ea9013e1e28058809716e437c86f500fa156c08a400d82f2013c1e183c5009616e40e2855b0019013e0bc85b9009e458c2cd92230e6a1cdc2ea8061010e015c04f83ed0d5a48140e5404f82f213f41c487350e6e013c02b80618b721cd408383ef0cb603ba02bc09f0eed013e0bc85b902fe072a007c003001e013c98d8060809f003c10b805700ce085c035804f25720612035c005042e01741b0803280cf00dc10b8057814603ca027c71b032d01362f9843520724902024c10b0079011671d811b1ec900ae01583d8808737c40738dfe8083010472f8ffb0236039c7fb917f1ffd010672f8ff5025e3fea01cc729244a461c3ac4025804a38fa006cf711f3600347264037842e00be027802f00cd00d609380d90ebd00be00793b5022d005600a8240805b0ed401c4027806e0912012cf85026a3d9a00bc0171c76390c07a8e3c802f005c7b581031eed005e09081351ec900563fe88ab0289004671c8f57033a3c1a001c011000600f43c582ff05f20c04a4e82a30a76187401e926d152600f42fc8ab5155a29bc05a8add02ba2a7c5708079002a062c565839f047238cc71791c11c5900560ae8015150a48640a780fd1585005614e85e91aee009c56187e908320eec18780c28023000c01e853d0f16080a001c0090a761e2c008861d00060024a4e85f9103e0102008c01500220024151806c8007000c00482a3002e46a45f54017802a0024151801105f206e418080c5011614ec3c582ff0c3e3abc72680b5066e13dc854401580120a8c17c80ff0f163b3a008c0090a761e2c9364003801214ec3c5926d004a0c0417f80090a760c64a1c82a30f16527417c8015071e0a9430f8041000600d42d08011003648640ae81f502464fd2008c0090f1614ec30f85c1001214ec3c580150c3a176418082f905fe0a8c012831928720a94001803501fe5274757890b07aa118c00b80b50022148c293848f01c20304016913106da002c0eb8668805b00d418c81fd0cba0a1c00587110cd2023c7124011860202d417f80090f1614ec18c9439054a187c00b949d0dd6004402285570aaa14840164011816a0c6425290c104225214008802d8e22079a00ac00905460be407f830105f20bfc00482a3004a00bc01a949d005a010400b878b0226010c0248c17002a10f45b6801b031a4862024c5f51822304c57f843d0886057492b810116f1010e18082f905fe00241518025005e00d43c583ad1dc500d607580c5043a3112017c009054a002429d830105fe0c64a1c802e800703fc001402f801214ec15180af000500b61528008804b005c18082ff001214ec18c943905461e2ca4e82f9054a187c02080ff0b42000c3888025177a03945e54025843a)) (q (ReplayFast.packedGroup 5 0x2cfc40f8bfa801f0ed440f889f0816302a004ca6f002e2a4a003c5e9082e17d40e88729088234ec91b91c311d623bc3e189fd0fde001c0fb400580420014220802f001e01a405e853916c600ac01c40058022139c010800f00d202f40048ba500420064017800f00d2004401380bd0a7200d45b192fb08262ffc35d8004801300bc0078069017a14e401b8b63179e002401cc1ad17fd00de0078069017a2e9400cc011001e14e401a806900561ca498f88eb0032335a010c00f0042004401380bd006e4914394800d27d623c4941840901d621245c5927f012900de00880bd005e1214006402f802200940278494804f009c007869f006a14e4055848900f9009e0078069005600bc66b8025004e2a1c2048d0d154500be3ff800f00d22b4a015c00f004300cc01f4011804a0912007c01f007200740108039005600bc008800f00dd00460088f7480570094013802b290a4302015c0250d96017c42c91cf0d023fbc86e81c50ab6137a012c0510df20132010c6ef00b5005e5698ae108160ed4965801380a620fa005cc0b0e3600ec6588063198d000601c803d006e004c000800b017602340478729161100060008039006e02d401e862d18ae005a009c037007a00e405a8001002638ec0218020802700e401b80b5000238ec0158e43025a004c012402b807200dc05a802b1c7e004e0098e4c805714b437a8014804338fc022812d0d02390a000c03d0042092c0328037004200042a68039016a00f412580230066011c2ab80730082004c71f862d239e00aa020c04100ce023c14187ff1609019e5308a5d05ce29aa020c079011a01aa015ce43023238f2010c00300420dec0218d951111008601c803700560f6401080b5008100ae01c8037016a00ac1eb8085008100ae01585570aaa0c3c03883531d421b2c0334071807200dc05a83e900ee01ec0388075023639f203dd0252036048473b4077807a00dc4638c5721ba0e1a03ac11900e100ae01b865d0d4219f41438683007a155c2aa8039091e1bac03a854707ae019c015929d07f2054c2a4830305e203540c34067a96a019c00a4075806e00e42aa8557016a01dc03a8041059220ac91a808480eb02d41a8807480ef00dc01c80b5012e01d60108040808b0114076812f1c7901ce0ea918503d101c681080e71ce101be7c881191f0501b6363823127cd01ae53c882f153500be37a86f700390016017800480d302240024067844e001200dc01b0009014e029800480c70ad4002403f807e0012030c0fb0009017e140800480bb0854002405ba40e001202cd24d0009015e844800480a344a4002404fa3d20012026d1eb0009) (q (ReplayFast.packedGroup 3 0x6c000801f00ba2be42208b3f001211d459082f3162a004ca0f400d8006003421a83b50002007c02e8059023e00c43839295001d003600f800100b2047c02e80050021002e000801f003900060198005000200940068b5119d2207c0058016801b0004205800d004a092a000c02300022e948d48023000a2cfc0198cd7003e3284026871119a6004407e80cd0052055449a8c848003008c0028b3f0066335c00f81dd270632840268cd3000e00ec014804b197201240008ad30896015c071805518ca023422e40178a6a20bc2058bb6800f001c5a68a4319a633a4603802d1765001e008800f15f22d440038aea8023) (ReplayFast.packedGroup 1 0x8029000d0006000801f00b2002c000801f000600140368014800f000400f8014800b0024002800680130034002806116a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30485 : (runProg 6 (evenMask 217) (s30485,get4 s30485 0) p30485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h64 h72 h80 h88 h102 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7733,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4464,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩⟩,⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u88 Z1022 88),(R Z4756 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5526,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2604 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4008 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4938,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1866,Z5988,Z1866,Z1866⟩,⟨(R u113 Z2928 113),Z7209,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,Z4211,Z555,Z555⟩,⟨Z1406,Z5104,Z1406,Z1406⟩,⟨Z2219,(R (R Z6326 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R Z7786 u64 64),(R u65 Z27 65)⟩,⟨Z901,(R (R Z4524 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1532 93),Z5352,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6735,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨(R u29 Z1057 29),(R Z4793 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1801,(R (R Z5600 u39 39) u103 103),Z1801,Z1801⟩,⟨(R Z2678 u124 124),Z6948,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,⟨Z1316,(R (R Z4971 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u102 Z1969 102),Z6052,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2994 u124 124),Z7318,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,Z4270,Z579,Z579⟩,⟨(R u60 Z1422 60),Z5136,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2242,Z6384,Z2242,Z2242⟩,⟨Z3335,(R (R Z7476 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z4584,Z960,Z960⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5419,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2519 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,(R Z4828 u72 72),Z1120,Z1120⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨(R u102 Z2768 102),(R (R Z7074 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,⟨Z1347,Z5007,Z1347,Z1347⟩,⟨(R Z2107 u42 42),Z6212,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z611,Z4328,Z611,Z611⟩,⟨Z1444,Z5197,Z1444,Z1444⟩,⟨(R u106 Z2279 106),Z6504,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3395,Z7499,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z997,(R Z4735 u72 72),Z997,Z997⟩,⟨(R u88 Z1641 88),Z5452,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3877,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1172 u24 24),(R (R (R Z4881 u39 39) u72 72) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1846,(R (R Z5766 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u120 Z2874 120),Z7101,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z525,(R (R Z4157 u39 39) u103 103),Z525,Z525⟩,⟨Z1374,Z5061,Z1374,Z1374⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6296 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4404,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z5229,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6572,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7533,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3508,Z7741,(R u1 Z14 1)⟩,⟨Z830,(R (R Z4483 u39 39) u103 103),Z830,Z830⟩,⟨(R u29 Z1503 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6664,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z152,Z3737,Z152,Z152⟩,⟨(R u88 Z1026 88),(R Z4768 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5543 u39 39) u103 103),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2614 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,(R (R (R Z4019 u39 39) u72 72) u103 103),Z360,Z360⟩,⟨(R u29 Z1260 29),Z4946,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6000,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u60 Z2947 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z560,(R (R Z4222 u39 39) u103 103),Z560,Z560⟩,⟨Z1410,Z5110,Z1410,Z1410⟩,⟨Z2223,(R (R Z6338 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3306,(R (R Z7464 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R Z7822 u64 64),(R u65 Z31 65)⟩,⟨Z920,Z4534,Z920,Z920⟩,⟨(R u93 Z1536 93),Z5361,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z183,Z3774,Z183,Z183⟩,⟨(R u93 Z1083 93),(R Z4802 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z5612,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2694 49),Z6953,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,⟨Z1323,Z4979,Z1323,Z1323⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6112 u16 16) u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7400 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4283 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1426 60),Z5143,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),Z6408,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,(R (R Z7481 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z4628 u39 39) u103 103),Z980,Z980⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R u88 Z1132 88),(R Z4838 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R u120 Z2775 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u106 Z501 106),Z4126,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z615,Z4346,Z615,Z615⟩,⟨Z1451,Z5206,Z1451,Z1451⟩,⟨(R Z2293 u124 124),Z6524,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3413,Z7515,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1004,(R Z4739 u72 72),Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z5462,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,⟨(R u88 Z1179 88),Z4911,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1850,(R (R Z5826 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u120 Z2878 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,⟨Z1382,Z5071,Z1382,Z1382⟩,⟨Z2192,(R (R Z6305 u16 16) u80 80),Z2192,Z2192⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7446 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4428,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1484 93),Z5237,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6588,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,Z7548,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7750,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4494,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5313,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z6692,Z2467,Z2467⟩⟩,⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1030,(R Z4774 u72 72),Z1030,Z1030⟩,⟨Z1765,(R (R Z5561 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2626,(R (R Z6938 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4043 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z4955,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z1951 102),Z6008,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u60 Z2959 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1414,(R (R Z5119 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2232,(R (R Z6344 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3318,(R (R Z7468 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z4557 u39 39) u103 103),Z932,Z932⟩,⟨(R u29 Z1555 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6770,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1102,(R Z4814 u72 72),Z1102,Z1102⟩,⟨Z1819,(R (R Z5630 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2743,(R (R Z7053 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4090 u39 39) u103 103),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),Z6140,(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R u63 Z3012 63),(R (R Z7404 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z593,Z4294,Z593,Z593⟩,⟨Z1430,Z5155,Z1430,Z1430⟩,⟨(R u60 Z2261 60),Z6424,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z984,(R (R Z4642 u39 39) u103 103),Z984,Z984⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6795,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨Z1140,(R Z4849 u72 72),Z1140,Z1140⟩,⟨Z1835,Z5715,Z1835,Z1835⟩,⟨Z2787,Z7082,Z2787,Z2787⟩⟩,⟨⟨(R u106 Z505 106),Z4138,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1357,(R (R Z5034 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u106 Z2171 106),Z6260,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3066 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4362,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),Z5212,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6540,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3425,Z7519,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u24 24),(R Z4745 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5482 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3886,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1200,Z4919,Z1200,Z1200⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z544,Z4184,Z544,Z544⟩,⟨Z1390,Z5086,Z1390,Z1390⟩,⟨Z2205,(R (R Z6312 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3195,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z724,(R (R Z4439 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1488 93),Z5245,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6602,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z7582,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z7770,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5335,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6712 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z165,Z3762,Z165,Z165⟩,⟨(R u88 Z1034 88),(R Z4787 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R u60 Z2648 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨(R u102 Z1957 102),Z6024,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u106 Z2982 106),Z7310,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z569,Z4258,Z569,Z569⟩,⟨Z1418,Z5127,Z1418,Z1418⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨Z3325,(R (R Z7472 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z4567,Z941,Z941⟩,⟨(R u29 Z1565 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1114,(R Z4821 u72 72),Z1114,Z1114⟩,⟨Z1823,(R (R Z5655 u39 39) u103 103),Z1823,Z1823⟩,⟨(R (R Z2758 u38 38) u56 56),(R (R Z7069 u16 16) u80 80),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,⟨Z1342,Z4997,Z1342,Z1342⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6192,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7408 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4318,Z601,Z601⟩,⟨Z1434,Z5178,Z1434,Z1434⟩,⟨(R u106 Z2272 106),Z6444,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z4687,Z989,Z989⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5443,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1161,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1161,Z1161⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨(R u120 Z2817 120),Z7088,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z517,Z4147,Z517,Z517⟩,⟨Z1362,Z5057,Z1362,Z1362⟩,⟨(R u106 Z2178 106),Z6280,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4378,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),Z5220,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2321 109),Z6556,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,Z7524,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,(R Z4752 u72 72),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3983 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4929 u39 39) u103 103),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1860,(R (R Z5970 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z548,Z4202,Z548,Z548⟩,⟨Z1394,(R (R Z5094 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2212,(R (R Z6320 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z3209 u110 110),(R (R Z7456 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z748 u16 16),Z4448,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,Z7706,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7734,(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z4469,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z5271,Z1500,Z1500⟩,⟨Z2446,Z6640,Z2446,Z2446⟩⟩,⟨⟨Z146,Z3724,Z146,Z146⟩,⟨Z1023,(R Z4757 u72 72),Z1023,Z1023⟩,⟨(R Z1735 u38 38),Z5527,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2605 113),Z6903,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4012 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4939,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨(R u113 Z2933 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4214,Z556,Z556⟩,⟨Z1407,Z5105,Z1407,Z1407⟩,⟨Z2220,(R (R Z6328 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7797,(R u65 Z28 65)⟩,⟨Z906,Z4529,Z906,Z906⟩,⟨(R u93 Z1533 93),Z5353,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,Z3769,Z177,Z177⟩,⟨Z1065,(R Z4797 u72 72),Z1065,Z1065⟩,⟨Z1811,Z5603,Z1811,Z1811⟩,⟨(R u49 Z2682 49),Z6949,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨(R (R u102 Z1971 102) u110 110),Z6068,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2999,Z7323,Z2999,Z2999⟩⟩,⟨⟨Z580,Z4274,Z580,Z580⟩,⟨(R u60 Z1423 60),Z5138,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2247,Z6388,Z2247,Z2247⟩,⟨Z3337,(R (R Z7477 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,(R (R Z4625 u39 39) u103 103),Z962,Z962⟩,⟨(R u93 Z1580 93),Z5421,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,(R (R Z5681 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u120 Z2771 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u106 Z498 106),Z4116,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1348,Z5010,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6224,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3051 u127 127),(R (R Z7415 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4330,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,Z5198,Z1445,Z1445⟩,⟨(R u106 Z2281 106),Z6508,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3397,(R Z7500 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R Z4736 u72 72),Z998,Z998⟩,⟨(R u88 Z1643 88),Z5454,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨(R u88 Z1175 88),Z4904,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1847,Z5777,Z1847,Z1847⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z7127 u64 64),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z531,(R (R Z4158 u39 39) u103 103),Z531,Z531⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6297 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4414,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),Z5230,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6576,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,Z7742,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4490,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6668,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z158,Z3739,Z158,Z158⟩,⟨(R u88 Z1027 88),(R Z4770 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z1753 106),Z5545,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2615 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,(R (R (R Z4020 u39 39) u72 72) u103 103),Z366,Z366⟩,⟨(R u29 Z1261 29),Z4947,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6002,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u60 Z2950 60),(R (R Z7299 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z561,(R (R Z4223 u39 39) u103 103),Z561,Z561⟩,⟨Z1411,Z5113,Z1411,Z1411⟩,⟨Z2224,(R (R Z6340 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u120 Z3310 120),(R (R Z7465 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7832 u64 64),(R u65 Z32 65)⟩,⟨Z924,Z4535,Z924,Z924⟩,⟨Z1552,Z5363,Z1552,Z1552⟩,⟨(R u113 Z2507 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3793,Z187,Z187⟩,⟨Z1091,(R Z4803 u72 72),Z1091,Z1091⟩,⟨Z1815,Z5615,Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z7015 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,⟨Z1327,Z4980,Z1327,Z1327⟩,⟨(R (R u102 Z1976 102) u110 110),Z6120,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4284 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨(R u60 Z2252 60),Z6412,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3353,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,(R (R Z4630 u39 39) u103 103),Z981,Z981⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u88 Z1133 88),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1832,Z5700,Z1832,Z1832⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7079 u16 16) u80 80),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨Z1354,Z5019,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4350,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1453,Z5208,Z1453,Z1453⟩,⟨(R u45 Z2297 45),Z6528,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,Z7516,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,(R Z4740 u72 72),Z1005,Z1005⟩,⟨(R Z1655 u80 80),(R (R Z5465 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3882,Z308,Z308⟩,⟨(R u88 Z1180 88),(R (R Z4913 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1851,(R (R Z5830 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7189 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,⟨Z1383,Z5077,Z1383,Z1383⟩,⟨Z2197,(R (R Z6308 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7447 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4430,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1485 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6592,Z2382,Z2382⟩,⟨Z3463,Z7549,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7753 u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4506,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5315,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,Z6696,Z2469,Z2469⟩⟩,⟨⟨Z162,Z3759,Z162,Z162⟩,⟨Z1031,(R (R (R Z4776 u39 39) u72 72) u103 103),Z1031,Z1031⟩,⟨(R Z1786 u39 39),(R (R Z5564 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,(R (R Z6939 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4044 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z4956,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z1953 102),Z6012,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u60 Z2961 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z565,Z4246,Z565,Z565⟩,⟨Z1415,Z5121,Z1415,Z1415⟩,⟨Z2235,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2235,Z2235⟩,⟨Z3319,(R (R Z7469 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,(R (R Z4559 u39 39) u103 103),Z933,Z933⟩,⟨(R u29 Z1556 29),Z5377,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨Z1105,(R Z4816 u72 72),Z1105,Z1105⟩,⟨Z1820,Z5638,Z1820,Z1820⟩,⟨Z2752,Z7054,Z2752,Z2752⟩⟩,⟨⟨Z486,(R (R Z4091 u39 39) u103 103),Z486,Z486⟩,⟨Z1333,Z4989,Z1333,Z1333⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z6176 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u63 Z3018 63),(R (R Z7405 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z594,Z4306,Z594,Z594⟩,⟨(R u60 Z1431 60),(R (R Z5166 u39 39) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2262 60),Z6428,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3372,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R (R Z4643 u39 39) u103 103),Z985,Z985⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5435 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2529 49),Z6800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1146,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1146,Z1146⟩,⟨Z1836,(R (R Z5726 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u63 Z2802 63),Z7084,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,⟨Z1358,Z5042,Z1358,Z1358⟩,⟨(R u106 Z2172 106),Z6264,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3067 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4364,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1462 u124 124),(R (R Z5214 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z6544,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,Z7520,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1014 u24 24),(R Z4746 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6856,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3923,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4922,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1857,Z5960,Z1857,Z1857⟩,⟨(R u120 Z2883 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z545,Z4190,Z545,Z545⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨Z2209,(R (R Z6314 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3205 u110 110),(R (R Z7453 u16 16) u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4440 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5247,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6604,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3488,Z7590,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7775 u64 64),(R u65 Z24 65)⟩,⟨Z883,(R (R Z4521 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1529 93),Z5341,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z166,Z3763,Z166,Z166⟩,⟨Z1039,(R Z4788 u72 72),Z1039,Z1039⟩,⟨(R Z1791 u39 39),(R (R Z5590 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2651 u56 56),(R (R Z6944 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z4964,Z1309,Z1309⟩,⟨(R u102 Z1960 102),(R Z6028 u64 64),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u106 Z2989 106),Z7311,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z573,Z4262,Z573,Z573⟩,⟨Z1419,(R (R Z5130 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2239,Z6360,Z2239,Z2239⟩,⟨Z3327,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z957,Z4568,Z957,Z957⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5395 u39 39) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4824 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z7071 u16 16) u80 80),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨(R u106 Z492 106),Z4100,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1344,Z5000,Z1344,Z1344⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6196,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4322,Z605,Z605⟩,⟨Z1440,Z5185,Z1440,Z1440⟩,⟨Z2273,(R Z6448 u64 64),Z2273,Z2273⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,Z4688,Z991,Z991⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5446 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3874,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1164,(R Z4863 u72 72),Z1164,Z1164⟩,⟨Z1842,Z5745,Z1842,Z1842⟩,⟨(R u120 Z2820 120),Z7089,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨(R u106 Z2182 106),Z6284,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4390 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z5223,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7525,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R Z4753 u72 72),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5513 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z3989 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1238 88),Z4932,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1862,(R (R Z5972 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2895 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4203,Z550,Z550⟩,⟨Z1395,Z5097,Z1395,Z1395⟩,⟨Z2214,(R (R Z6321 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u63 Z3229 63),(R (R Z7457 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z750,Z4450,Z750,Z750⟩,⟨(R u93 Z1495 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6620,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R Z7711 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7735,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4470,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z5275,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),Z6644,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z147,Z3733,Z147,Z147⟩,⟨Z1024,(R (R (R Z4760 u39 39) u72 72) u103 103),Z1024,Z1024⟩,⟨(R Z1736 u42 42),(R (R Z5534 u39 39) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2612 113),Z6907,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,(R (R (R Z4017 u39 39) u72 72) u103 103),Z354,Z354⟩,⟨Z1254,Z4941,Z1254,Z1254⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨Z2942,(R (R Z7294 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨Z1408,(R (R Z5107 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2221,(R (R Z6332 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u120 Z3304 120),(R (R Z7462 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7807 u64 64),(R u65 Z29 65)⟩,⟨Z907,Z4531,Z907,Z907⟩,⟨(R u93 Z1534 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2500 49),Z6745,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z181,Z3771,Z181,Z181⟩,⟨(R u93 Z1070 93),(R Z4799 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R (R Z5609 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2688 49),Z6950,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,⟨Z1321,Z4974,Z1321,Z1321⟩,⟨(R (R u102 Z1972 102) u110 110),Z6096,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7397 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z581,Z4276,Z581,Z581⟩,⟨Z1424,(R (R Z5140 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u60 Z2248 60),Z6392,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3339,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R (R Z4626 u39 39) u103 103),Z967,Z967⟩,⟨(R u93 Z1581 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R (R Z6788 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R Z4833 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1829,(R (R Z5682 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7076 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z499,Z4122,Z499,Z499⟩,⟨Z1351,(R (R Z5013 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6228,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3054 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4338 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,(R (R Z5200 u39 39) u103 103),Z1447,Z1447⟩,⟨(R u106 Z2283 106),Z6512,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3399,Z7512,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,(R Z4737 u72 72),Z999,Z999⟩,⟨Z1645,(R (R Z5456 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3879,Z302,Z302⟩,⟨(R u88 Z1177 88),Z4908,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7130,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z533,(R (R Z4159 u39 39) u103 103),Z533,Z533⟩,⟨Z1378,(R (R Z5065 u39 39) u103 103),Z1378,Z1378⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6298 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z4422,Z696,Z696⟩,⟨(R u29 Z1477 29),Z5233,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,Z7546,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R Z7747 u64 64),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4491,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z159,Z3741,Z159,Z159⟩,⟨(R u88 Z1028 88),(R Z4771 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5549,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2616 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4028 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1278,Z4950,Z1278,Z1278⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6004,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2953,(R (R Z7300 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z562,(R (R Z4224 u39 39) u103 103),Z562,Z562⟩,⟨Z1412,Z5116,Z1412,Z1412⟩,⟨Z2225,(R (R Z6341 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7466 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4546,Z930,Z930⟩,⟨Z1553,(R (R Z5365 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6766,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3794,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1095,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1095,Z1095⟩,⟨(R Z1817 u103 103),(R (R Z5626 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z7038 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z480,Z4083,Z480,Z480⟩,⟨Z1328,Z4981,Z1328,Z1328⟩,⟨Z2030,Z6132,Z2030,Z2030⟩,⟨(R u60 Z3009 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4290,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1428 60),(R (R Z5149 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),Z6416,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3355,(R (R Z7484 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z4631 u39 39) u103 103),Z982,Z982⟩,⟨(R u93 Z1593 93),Z5431,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨(R u88 Z1134 88),(R Z4844 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1833,(R (R Z5709 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u102 Z2777 102),(R (R Z7080 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u106 Z503 106),Z4134,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1355,(R (R Z5030 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u106 Z2164 106),Z6252,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3061 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4352,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1456,Z5209,Z1456,Z1456⟩,⟨(R u45 Z2298 45),(R Z6532 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,Z7517,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,(R Z4741 u72 72),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6849,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3883,Z314,Z314⟩,⟨(R u88 Z1181 88),Z4915,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨(R u120 Z2880 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z542,Z4168,Z542,Z542⟩,⟨Z1388,(R (R Z5080 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2198,(R (R Z6309 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z4437 u39 39) u103 103),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1486 93),Z5241,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6596,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,Z7550,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7758 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5322,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2478,Z6704,Z2478,Z2478⟩⟩,⟨⟨Z163,Z3760,Z163,Z163⟩,⟨(R u88 Z1032 88),(R Z4782 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2637 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,⟨(R u93 Z1292 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1954 102),Z6016,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2964,Z7307,Z2964,Z2964⟩⟩,⟨⟨Z567,Z4247,Z567,Z567⟩,⟨Z1416,Z5122,Z1416,Z1416⟩,⟨Z2236,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2236,Z2236⟩,⟨Z3320,(R (R Z7470 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R Z4560 u39 39) u103 103),Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5380,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1112,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1112,Z1112⟩,⟨Z1821,Z5645,Z1821,Z1821⟩,⟨(R (R Z2755 u38 38) u56 56),Z7066,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z488,(R (R Z4092 u39 39) u103 103),Z488,Z488⟩,⟨Z1335,Z4991,Z1335,Z1335⟩,⟨(R (R Z2055 u39 39) u56 56),Z6180,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3041,(R (R Z7406 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z599,Z4308,Z599,Z599⟩,⟨(R u60 Z1432 60),(R (R Z5167 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2269 106),Z6436,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3375,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R (R Z4644 u39 39) u103 103),Z986,Z986⟩,⟨(R (R Z1628 u24 24) u64 64),Z5438,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6805 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1148,(R Z4854 u72 72),Z1148,Z1148⟩,⟨Z1837,(R (R Z5727 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u63 Z2805 63),Z7085,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨Z1359,Z5045,Z1359,Z1359⟩,⟨(R u106 Z2176 106),Z6268,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3068 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4370,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u124 124),Z5216,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2319 109),Z6548,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R Z7521 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3697,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1015 u24 24),(R Z4749 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5486 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,(R Z3974 u72 72),Z340,Z340⟩,⟨(R u88 Z1232 88),Z4923,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1858,Z5964,Z1858,Z1858⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z546,Z4194,Z546,Z546⟩,⟨Z1392,Z5090,Z1392,Z1392⟩,⟨Z2210,(R (R Z6316 u16 16) u80 80),Z2210,Z2210⟩,⟨(R Z3207 u110 110),(R (R Z7454 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z746 u16 16),Z4446,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),Z5248,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6606,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R Z7696 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z7776,(R u65 Z25 65)⟩,⟨Z894,(R (R Z4522 u39 39) u103 103),Z894,Z894⟩,⟨(R u93 Z1530 93),Z5342,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6733 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z167,Z3764,Z167,Z167⟩,⟨(R u29 Z1044 29),(R Z4789 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨(R u120 Z2660 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,Z4968,Z1310,Z1310⟩,⟨(R u102 Z1962 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u106 Z2991 106),Z7313,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z574,Z4264,Z574,Z574⟩,⟨(R u60 Z1420 60),Z5132,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,Z6366,Z2240,Z2240⟩,⟨Z3331,(R (R Z7474 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z4582,Z958,Z958⟩,⟨(R u29 Z1567 29),Z5403,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),(R Z4826 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1825,(R (R Z5664 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u120 Z2762 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4104,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1345,Z5002,Z1345,Z1345⟩,⟨(R u120 Z2073 120),Z6200,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4325,Z606,Z606⟩,⟨Z1441,Z5193,Z1441,Z1441⟩,⟨Z2275,Z6496,Z2275,Z2275⟩,⟨Z3392,Z7494,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,(R Z4733 u72 72),Z992,Z992⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5448,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3875,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1167,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1167,Z1167⟩,⟨Z1844,(R (R Z5762 u39 39) u103 103),Z1844,Z1844⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7092,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,⟨Z1369,Z5059,Z1369,Z1369⟩,⟨(R (R u106 Z2183 106) u110 110),Z6288,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4392 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1471 29),Z5224,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6564,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7529,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1020 88),(R Z4754 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4001 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4935,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1863,Z5976,Z1863,Z1863⟩,⟨(R u49 Z2908 49),Z7205,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z551,Z4206,Z551,Z551⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨Z2215,(R (R Z6322 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z768,Z4452,Z768,Z768⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6624,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z7716,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R Z7740 u64 64),(R u1 Z11 1)⟩,⟨Z776,(R (R Z4482 u39 39) u103 103),Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6648,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z148,Z3735,Z148,Z148⟩,⟨Z1025,(R Z4766 u72 72),Z1025,Z1025⟩,⟨(R (R Z1737 u38 38) u42 42),Z5537,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2613 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,(R (R (R Z4018 u39 39) u72 72) u103 103),Z357,Z357⟩,⟨(R u29 Z1255 29),Z4942,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1870,Z5998,Z1870,Z1870⟩,⟨Z2946,(R (R Z7296 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z559,Z4216,Z559,Z559⟩,⟨Z1409,Z5109,Z1409,Z1409⟩,⟨Z2222,(R (R Z6336 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u120 Z3305 120),(R (R Z7463 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7811 u64 64),(R u65 Z30 65)⟩,⟨Z908,Z4533,Z908,Z908⟩,⟨(R u93 Z1535 93),Z5358,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6747 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3773,Z182,Z182⟩,⟨(R u93 Z1082 93),(R Z4800 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),Z5611,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2693 49),Z6952,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z465,Z4078,Z465,Z465⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6110 u16 16) u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7398 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z585,(R (R Z4282 u39 39) u103 103),Z585,Z585⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨Z2249,Z6396,Z2249,Z2249⟩,⟨Z3351,(R (R Z7479 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4627 u39 39) u103 103),Z979,Z979⟩,⟨(R u93 Z1582 93),Z5425,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),(R Z4836 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1830,(R (R Z5685 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u120 (R u102 Z2774 102) 120),(R (R Z7077 u16 16) u80 80),(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4123,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1352,Z5015,Z1352,Z1352⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3055 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4340 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1450,Z5203,Z1450,Z1450⟩,⟨Z2286,Z6520,Z2286,Z2286⟩,⟨Z3412,Z7513,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3658,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,(R Z4738 u72 72),Z1003,Z1003⟩,⟨(R u88 Z1647 88),Z5459,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z303,Z3880,Z303,Z303⟩,⟨(R u88 Z1178 88),Z4910,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1849,(R (R Z5823 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u120 Z2877 120),(R Z7151 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z536,(R (R Z4160 u39 39) u103 103),Z536,Z536⟩,⟨Z1380,Z5068,Z1380,Z1380⟩,⟨Z2189,(R (R Z6300 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3158,(R (R Z7445 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z714,Z4426,Z714,Z714⟩,⟨(R (R u29 Z1483 29) u61 61),Z5236,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,Z7547,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7748,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z5305,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2466,(R Z6688 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1029,(R Z4773 u72 72),Z1029,Z1029⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5560 u39 39) u103 103),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2617 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4032 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4953,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2957 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z563,Z4230,Z563,Z563⟩,⟨Z1413,Z5117,Z1413,Z1413⟩,⟨Z2229,(R (R Z6342 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3317,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z931,Z4548,Z931,Z931⟩,⟨(R u29 Z1554 29),Z5368,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6768,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1101,(R Z4811 u72 72),Z1101,Z1101⟩,⟨Z1818,(R (R Z5627 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2734,Z7039,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u42 42),Z4084,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1329,(R (R Z4983 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2048,Z6136,Z2048,Z2048⟩,⟨(R u63 Z3011 63),(R (R Z7403 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4291,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1429 60),Z5152,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2260,Z6420,Z2260,Z2260⟩,⟨Z3357,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,(R (R Z4632 u39 39) u103 103),Z983,Z983⟩,⟨(R Z1604 u127 127),Z5432,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2527 49),Z6793,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨(R u88 Z1135 88),(R Z4847 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u102 Z2780 102),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u106 Z504 106),Z4137,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1356,(R (R Z5031 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u106 Z2165 106),Z6256,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3062 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4361,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1460,Z5211,Z1460,Z1460⟩,⟨(R u45 Z2301 45),Z6536,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z4743 u39 39) u72 72) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6850,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3885,Z317,Z317⟩,⟨(R u88 Z1184 88),Z4916,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1853,Z5874,Z1853,Z1853⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z543,Z4170,Z543,Z543⟩,⟨Z1389,Z5083,Z1389,Z1389⟩,⟨Z2199,(R (R Z6310 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z3183 u61 61),(R (R Z7451 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4438 u39 39) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1487 93),Z5242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6600 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,Z7555,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7769,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5332 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u110 110),(R Z6708 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z164,Z3761,Z164,Z164⟩,⟨(R u88 Z1033 88),(R Z4784 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2642 60),(R (R Z6942 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z4960,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z1956 102),Z6020,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u106 Z2978 106),Z7309,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z568,Z4254,Z568,Z568⟩,⟨(R u60 Z1417 60),Z5125,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2237,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2237,Z2237⟩,⟨Z3323,(R (R Z7471 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z4566,Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1113,(R Z4820 u72 72),Z1113,Z1113⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7068 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u106 Z489 106),Z4098,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1336,(R (R Z4994 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u102 Z2067 102),Z6184,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3045,(R (R Z7407 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z600,Z4314,Z600,Z600⟩,⟨(R u60 Z1433 60),(R (R Z5170 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2270 106),Z6440,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z988,Z4686,Z988,Z988⟩,⟨(R (R Z1629 u16 16) u64 64),Z5441,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6807,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1160,(R Z4857 u72 72),Z1160,Z1160⟩,⟨Z1838,(R (R Z5730 u39 39) u103 103),Z1838,Z1838⟩,⟨(R (R Z2810 u39 39) u56 56),Z7086,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z513,Z4146,Z513,Z513⟩,⟨Z1360,Z5049,Z1360,Z1360⟩,⟨(R u106 Z2177 106),Z6272,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3072 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4374,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),Z5217,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2320 109),Z6552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3437,Z7522,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1016 88),(R Z4751 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6862 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,(R Z3976 u72 72),Z343,Z343⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4927,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z547,Z4198,Z547,Z547⟩,⟨Z1393,Z5091,Z1393,Z1393⟩,⟨Z2211,(R (R Z6318 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3208 u110 110),(R (R Z7455 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z747 u16 16),Z4447,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6608,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3491,(R Z7704 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7781 u64 64),(R u65 Z26 65)⟩,⟨Z900,(R (R Z4523 u39 39) u103 103),Z900,Z900⟩,⟨(R u93 Z1531 93),Z5347,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6734,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z175,Z3765,Z175,Z175⟩,⟨(R u29 Z1056 29),(R (R (R Z4791 u39 39) u72 72) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,⟨(R u120 Z2673 120),Z6946,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,Z4969,Z1315,Z1315⟩,⟨(R u102 Z1963 102),(R (R Z6044 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u106 Z2992 106),Z7314,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z575,Z4266,Z575,Z575⟩,⟨Z1421,Z5133,Z1421,Z1421⟩,⟨Z2241,Z6368,Z2241,Z2241⟩,⟨Z3333,(R (R Z7475 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,Z4583,Z959,Z959⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5410,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R Z4827 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z496,Z4114,Z496,Z496⟩,⟨Z1346,(R (R Z5004 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u45 Z2095 45),Z6208,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3049 u124 124),(R (R Z7412 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z607,Z4326,Z607,Z607⟩,⟨Z1442,Z5196,Z1442,Z1442⟩,⟨Z2277,Z6500,Z2277,Z2277⟩,⟨Z3393,Z7495,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,(R Z4734 u72 72),Z993,Z993⟩,⟨(R u88 Z1637 88),Z5449,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2552 113),(R Z6838 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3876,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1169 u24 24),(R (R (R Z4878 u39 39) u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,(R (R Z5763 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7093,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6294 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4402,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6568 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1021 88),(R Z4755 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5524 u39 39) u103 103),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2603 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4005 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4937,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1865,Z5980,Z1865,Z1865⟩,⟨(R u113 Z2921 113),Z7208,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4210,Z554,Z554⟩,⟨Z1402,Z5103,Z1402,Z1402⟩,⟨Z2217,(R (R Z6324 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4462,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),Z5266,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6630,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3500,(R Z7722 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30485 ok30485)
