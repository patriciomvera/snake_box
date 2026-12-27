import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s30177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 1071975472529342544) (lf 57349)) (node (lf 999903581552459926) (lf 810733698323693596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 936833943771676680) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 972852292208558088) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152082650513412) (lf 86867056287774) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 810734799982854174) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 663625) (lf 1044920335634071572) (lf 663625) (lf 663625)) (node (lf 138554908639412) (lf 9002749776382260445198) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161207443) (lf 1008916274136809539) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1008923970718318632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 130852889853979) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 130854232195104) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 963853888912719896) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564855) (lf 7527172400960118521908) (lf 1564855) (lf 1564855)) (node (lf 1585320401323032608) (lf 1130533262130511942) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178821) (lf 8707908128071660404772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 89620398538776) (lf 1108016364713328728) (lf 7158066364012550996100)) (node (lf 1368227) (lf 819740899725983772) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 1130484879725854732) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 112163272884264) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 7896125284738862252062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1130531059885998102) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 1044916484389994516) (lf 7986913385) (lf 7986913385))) (node (node (lf 86321931657349) (lf 117660831105108) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 100061195714604) (lf 12416639157) (lf 12416639157)) (node (lf 119311374549144) (lf 1044926383417786406) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211543) (lf 1044949469739221024) (lf 3211543) (lf 3211543))) (node (node (lf 84628054252200188107194376) (lf 7379517368183718068248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 9298059833138968330294) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1130531064315183192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490125) (lf 1153049059096592422) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 878288799225069596) (lf 1153056760912593012) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 138004682342412) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 1153049057083326472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13758603405) (lf 138549404860460) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 98959536537640) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 108862053597216) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056435) (lf 1099009160895168532) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 702645107840745496) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 1135024762163740716) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1062950677531951160) (lf 1826971) (lf 1826971)) (node (lf 3277089) (lf 17181818912) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 1008916274136907848) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1130538761970434152) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 1108016362565845048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 1008892084880957468) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 918821190502809630) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 130852286742542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 7969930265536739541004) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026924169) (lf 900819985864613942) (lf 14026924169) (lf 14026924169)) (node (lf 31339772796967) (lf 100061195714600) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 17181138976) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636552766) (lf 1153051257046138902) (lf 25636552766) (lf 25636552766))) (node (node (lf 100615985488007) (lf 7895918115857467949080) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 109956800512046) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 1130531062973005892) (lf 8389369885) (lf 8389369885)) (node (lf 3506479) (lf 7305793448880598712356) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663780156267462668) (lf 819740897712603164) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 698136016694919176) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 140754334679156) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 1153049061109858372) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1071984268622495824) (lf 1106053)) (node (lf 53328528793629) (lf 85767544487964) (lf 53328528793629) (lf 53328528793629)) (node (lf 128107668906183) (lf 1044920334828765192) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 6789140484234552836104) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 1008895937332641822) (lf 10268778631) (lf 10268778631)) (node (lf 1360112928808026126) (lf 7379517371482252951582) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 6510223437) (lf 138004682407956) (lf 6510223437) (lf 6510223437)) (node (lf 974935) (lf 1071971070053580814) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 112155823800355) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 112155286683692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 140748495478820) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 936856480001851424) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 819738698689396760) (lf 18143619751945) (lf 18143619751945)) (node (lf 2105535) (lf 918833285667848244) (lf 2105535) (lf 2105535)) (node (lf 141302345490641) (lf 1130538759688732742) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 1108016361223667748) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 819738699561877528) (lf 1071986469256396904) (lf 2483101701)) (node (lf 29140078370853) (lf 7527172387765978988572) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 747682759690207244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 138551552344104) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 1008893184392724510) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1107970730551590934) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 8560027921910960783380) (lf 7986815033) (lf 7986815033))) (node (node (lf 6641530511650192507012) (lf 138551552344148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717040857240) (lf 918844280247222316) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 138004682555430) (lf 761931) (lf 761931)) (node (lf 3391773) (lf 140751447654432) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462601) (lf 7527172385566955733016) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 9298077847537477845046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1098997066737025112) (lf 1876163) (lf 1876163)) (node (lf 3490127) (lf 1153056755678101542) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 107212853051420) (lf 13221666949) (lf 13221666949)) (node (lf 100066766635142) (lf 86864505929758) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827885064449117683724) (lf 698139315632504846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040935654) (lf 140753461379080) (lf 16040935654) (lf 16040935654))) (node (node (lf 25840603750411) (lf 109964249595950) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 117653515911208) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 118753161642011) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585663037500) (lf 828744798566613014) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87421443301523) (lf 702645110390882328) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 918833285130780718) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138004682702904) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 6789149506826970382372) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 711654505984540700) (lf 1302683) (lf 1302683)) (node (lf 8486466154191170060422) (lf 9298167929425630068808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 138004683128940) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 7674737355146901635140) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 1134993975837818910) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5436399631) (lf 698140415546802196) (lf 5436399631) (lf 5436399631)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157))) (node (node (lf 1712269) (lf 1008913531129298998) (lf 1712269) (lf 1712269)) (node (lf 30239992635415) (lf 918844280247222312) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 828752501791981604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249050849) (lf 828752495148040224) (lf 17249050849) (lf 17249050849))) (node (node (lf 6715326495144419672198) (lf 83565971046424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548445) (lf 112155823800366) (lf 1548445) (lf 1548445)) (node (lf 16980353229) (lf 1098986071620747332) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 963856087935942684) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745221) (lf 1130485978969063432) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 5534689829625983565832) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1153051260938453072) (lf 1597573)) (node (lf 10625756950164884652056) (lf 6715425576528734748700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128107132035269) (lf 130852286693384) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 1153011673687425032) (lf 7047028777) (lf 7047028777))) (node (node (lf 13490004101) (lf 1134993975838007326) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 140754333892628) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 9003074035555431710734) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1008918477656555596) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 138546786975788) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 882796796832153638) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 1098986069003108384) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 963853888912736280) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750240579768) (lf 1135006070466052148) (lf 140750240579768) (lf 140750240579768)) (node (lf 141302345441489) (lf 1130531063778312272) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260743) (lf 8707691956389057855526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 918841536568459288) (lf 1108016365787070568) (lf 4630618117)) (node (lf 125356406513826) (lf 9298059818845317169180) (lf 125356406513826) (lf 125356406513826)) (node (lf 15772262603) (lf 936833944040112140) (lf 15772262603) (lf 15772262603)) (node (lf 7315693613) (lf 7674737322161552801800) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797112474035109892) (lf 112161125400620) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 3087368232) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 91269867290656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852466233) (lf 8560036929110215540756) (lf 7852466233) (lf 7852466233))) (node (node (lf 810733704834072708) (lf 1135024766928781398) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499739) (lf 112155823800364) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 140748629696550) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 140751984590880) (lf 3522845) (lf 3522845))) (node (node (lf 119307280490633) (lf 9298059816646293913624) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026932878649893058) (lf 8265105215404137693238) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 140754334449752) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 8707836081472738623544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 918821190502776862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 882790748645785614) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958118) (lf 9076464693983683182604) (lf 1958118) (lf 1958118))) (node (node (lf 9961448981879698046982) (lf 123158389325870) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 900818886352863272) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 129752774836256) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719085) (lf 7231862349700968775702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985504407) (lf 711652306692849688) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 1135006070465789998) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 891820488761327684) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 8707610890496253411364) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 7379409283991684235292) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 8265105227498765598796) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 140754334613612) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 9076689904751377694788) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 89620801224734) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 918821190502826014) (lf 7181033515) (lf 7181033515)) (node (lf 1504246260973486094) (lf 747682760227078164) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7852433461) (lf 6051207674188580175886) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 918844280247222339) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1135017065582231592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 891802896575283236) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 828753594659684384) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900678) (lf 1008889885857480728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091037) (lf 117653516222510) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 140750642962500) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 9002902910864219226148) (lf 3424567) (lf 3424567))) (node (node (lf 18144022421519) (lf 810733698323677212) (lf 18144022421519) (lf 18144022421519)) (node (lf 48933703852041) (lf 747682759421771784) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 675614713043927048) (lf 6912794663) (lf 6912794663)) (node (lf 3424633) (lf 8560262136579375169606) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 702645109250031640) (lf 1153049062452035672) (lf 1597575)) (node (lf 319523) (lf 8264952078723155656732) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1107970729612066824) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8707610875103090622472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 100066497314856) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 7896107270340352737310) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 747682760361295894) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 747678904554356756) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 83418980840616371656237060) (lf 1135019264605519939) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638497305) (lf 963869282075574316) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441666201) (lf 936839992360697894) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 1044943972181000224) (lf 3162383) (lf 3162383))) (node (node (lf 48932092911641) (lf 7379508360984463310872) (lf 48932092911641) (lf 48932092911641)) (node (lf 614467) (lf 7527172402059630149686) (lf 614467) (lf 614467)) (node (lf 1153045214564909264) (lf 1130537660848177232) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375437) (lf 8707745999584586399782) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 1008889885857701912) (lf 1108016366055506028) (lf 9463472261)) (node (lf 30239724216359) (lf 9298077833243826683932) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 1044920335097200652) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 8560262102494514708488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 123151745122339) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 5637505064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 107756703186971) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 9076680871163843870740) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836387863) (lf 1135030264486920288) (lf 47830836387863) (lf 47830836387863)) (node (lf 417835) (lf 117653516222508) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130517868027969592) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 130857722282016) (lf 3473695) (lf 3473695))) (node (node (lf 972861642219094152) (lf 9298077831044803428376) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026932878448541828) (lf 7896125307828606435400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 138004683096168) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 1153049060304551992) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 107212853379100) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 1134993975837786142) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 972862741193359374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 24696946768) (lf 8560036924712169029644) (lf 24696946768) (lf 24696946768))) (node (node (lf 9597722761) (lf 107214463991860) (lf 9597722761) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 1008905279020367912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 134150821412896) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345000124) (lf 8560262110191096102934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782161559) (lf 6715326495137909162008) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 963870381587218478) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 972885277557686299) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 8560118002699601379364) (lf 3506477) (lf 3506477))) (node (node (lf 33537050976269) (lf 9297870667660967264284) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 1135024762163740756) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 17181819035) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 1071971073677459524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 819741998096760862) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 1134993975837835294) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448841) (lf 936833944576983060) (lf 5436448841) (lf 5436448841)) (node (lf 138554908754148) (lf 7305649321597894688782) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570224147) (lf 963880277192015907) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 1135019264605519912) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1044925283906158628) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 140748628738080) (lf 3416479) (lf 3416479))) (node (node (lf 13745439023113) (lf 819738698689380376) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 1135024762163740718) (lf 516151) (lf 516151)) (node (lf 53332287299617) (lf 1130522267014070342) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 1071975469576552484) (lf 3506491) (lf 3506491))) (node (node (lf 10551816850933027127310) (lf 85767544471580) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 99135754527523827993837576) (lf 882790748243132424) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 747672307484590088) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 9003074066341757288518) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 9002983999846767853648) (lf 155653)) (node (lf 999903581552459918) (lf 819740897712652316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013063) (lf 1130517864806744072) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 1044909887320227848) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869319544422404) (lf 107212987596830) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 7896017198347805163550) (lf 25841409253391) (lf 25841409253391)) (node (lf 794705) (lf 1130531059751780372) (lf 794705) (lf 794705)) (node (lf 2023543) (lf 9076536752677232869390) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1135030259721961512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 130852890828836) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 1098979471933243424) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233367) (lf 1008889885857513496) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564831) (lf 900818887158333492) (lf 1564831) (lf 1564831)) (node (lf 1585320401054597152) (lf 130855172530246) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 1071984265669705764) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 83567380365336) (lf 140753462034520) (lf 1089541)) (node (lf 1400995) (lf 7896026204447548293148) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 85221546655756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1071957875511197704) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 123156241842216) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1062934734277804054) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 130851816079380) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516339658901) (lf 123151745450051) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 963870381587218476) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1130531060959739942) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277079) (lf 1062963868517138464) (lf 3277079) (lf 3277079))) (node (node (lf 84122774184073) (lf 7527091320773662916632) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 918834385179476022) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1062968269717995608) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 1071986464827211814) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 89620666974236) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 9298122869240100470812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817676) (lf 1071986462813945864) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 112710479093893) (lf 138546787147820) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573477) (lf 100059182383144) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 138001997414432) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1108016360149925908) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 6641530511643681980440) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548443) (lf 1135030259721961516) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 1108019656671526944) (lf 3178789) (lf 3178789))) (node (node (lf 237595) (lf 9298122867041077215256) (lf 237595) (lf 237595)) (node (lf 1035945575462789314) (lf 1135017065582329928) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 140754334580840) (lf 7852597349) (lf 7852597349)) (node (lf 3391835) (lf 140753461772344) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 86867056099358) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 138004682358798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 8560226075896518934540) (lf 16443662547) (lf 16443662547))) (node (node (lf 1712271) (lf 100061195821110) (lf 1712271) (lf 1712271)) (node (lf 31339772698647) (lf 963870381587218472) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 17181925408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25636552766) (lf 140753461493782) (lf 25636552766) (lf 25636552766))) (node (node (lf 118208171532423) (lf 8264852997332330070040) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 963880277192015918) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1062957274601717828) (lf 15101305037) (lf 15101305037)) (node (lf 3522863) (lf 7969876235535350530084) (lf 3522863) (lf 3522863))) (node (node (lf 121506572181645) (lf 900805692213231644) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852101) (lf 698139315229851656) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 140753998102555) (lf 16443547813) (lf 16443547813)) (node (lf 3375473) (lf 9003074065242245660740) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1153049061915164752) (lf 1138821)) (node (lf 53328528793625) (lf 963856087935991836) (lf 53328528793625) (lf 53328528793625)) (node (lf 119310502125705) (lf 1130531058946473992) (lf 119310502125705) (lf 119310502125705)) (node (lf 860263) (lf 7969732104954111623176) (lf 860263) (lf 860263))) (node (node (lf 13490004103) (lf 1008893184392585246) (lf 13490004103) (lf 13490004103)) (node (lf 1360121175480811534) (lf 7527091324072197799966) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 6510223433) (lf 1130537656821645332) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 8560262105793049591822) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 112155823800387) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 5637521452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 140754334023716) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 972885277557686304) (lf 3260681) (lf 3260681))) (node (node (lf 31338296188949) (lf 900803493190025240) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548473) (lf 7896125296833490157620) (lf 1548473) (lf 1548473)) (node (lf 123709890961617) (lf 140754334302278) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 140753461608484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 900803493190197272) (lf 9003074085033454960744) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 900805693018800156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 1130504670935449612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 7969876220142187741192) (lf 8389501035) (lf 8389501035))) (node (node (lf 42334217674763) (lf 100066497314860) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412517) (lf 1134993975838146590) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 140747891458070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 1071946881200062484) (lf 7986683961) (lf 7986683961))) (node (node (lf 702645114753925252) (lf 1008923970718318659) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516157) (lf 109956800512044) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1098969578946330662) (lf 761883) (lf 761883)) (node (lf 3440925) (lf 1044953867785797664) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507017) (lf 900803493995544600) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926681115941660810297348) (lf 963870381587464246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130537661385048152) (lf 1876131) (lf 1876131)) (node (lf 3539279) (lf 1071965575313932344) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221798021) (lf 85766403637276) (lf 13221798021) (lf 13221798021)) (node (lf 126456052375714) (lf 810734797835272222) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947084) (lf 738668406630473742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935654) (lf 1153056753664835592) (lf 16040935654) (lf 16040935654))) (node (node (lf 3154239499) (lf 5637693486) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025317) (lf 123151745138728) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713690646) (lf 118757658394656) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585662906428) (lf 882787994900365334) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615582834835) (lf 7895909108658213191704) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 98961684070446) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1130537659237564472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 7305658340891777351716) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 711654506118758428) (lf 1269907) (lf 1269907)) (node (lf 1035945575395639430) (lf 963882476215369804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605)) (node (lf 3539291) (lf 7969885260326791331908) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134610055) (lf 89620801191966) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 810734797835321374) (lf 1400875) (lf 1400875)) (node (lf 5033746447) (lf 85222083526676) (lf 5033746447) (lf 5033746447)) (node (lf 8389566579) (lf 1071984264059093004) (lf 8389566579) (lf 8389566579))) (node (node (lf 1712265) (lf 1135007172595253302) (lf 1712265) (lf 1712265)) (node (lf 65424633258023) (lf 109956800512040) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042656) (lf 891802890870751264) (lf 17249042656) (lf 17249042656))) (node (node (lf 7895918115861830975622) (lf 900803493189976088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2072765) (lf 963882476215304238) (lf 2072765) (lf 2072765)) (node (lf 14832738461) (lf 1130537660042870852) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 8560181053094384680996) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651873420) (lf 1008892084880736284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166948361) (lf 85221278220296) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 666607513789169672) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 8707800060372300988486) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1108016364176457808) (lf 1138823)) (node (lf 1297089471455674392) (lf 7379508363183486566428) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 114912455598217) (lf 138004682309640) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 6789149491433807593480) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370117) (lf 10939105320) (lf 110511187370117) (lf 110511187370117)) (node (lf 3557187603) (lf 9297978755151535980574) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 85222217744406) (lf 15101206729) (lf 15101206729)) (node (lf 135805995245751) (lf 140753461428238) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 83417800140907063963435012) (lf 1008918473160097859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 900818886352863276) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 1130511269750145062) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 140750642249760) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846101) (lf 1008889885857529880) (lf 48932092846101) (lf 48932092846101)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 1062963871671484496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293511) (lf 1071957877524463654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 83568521404440) (lf 140753462165608) (lf 2483200005)) (node (lf 125355399856260) (lf 918820091528314908) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980235) (lf 1130517865075179532) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 7969885227341442498568) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270128132100) (lf 112163272884268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 98959536521256) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 137999849668640) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7047159865) (lf 9076545763175022510100) (lf 7047159865) (lf 7047159865))) (node (node (lf 810733705035423876) (lf 1135030259721961507) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516147) (lf 963882476215304236) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 140754334040102) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 130857453813792) (lf 3359007) (lf 3359007))) (node (node (lf 119309428007061) (lf 918817892505059352) (lf 119309428007061) (lf 119309428007061)) (node (lf 918844288368394372) (lf 9298122883533751631926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 1062977065811017832) (lf 1892515) (lf 1892515)) (node (lf 3473749) (lf 1071975470918729784) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617319431) (lf 918820090991370268) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 86867056066590) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 1130511268139532302) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 130851279208460) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671480971) (lf 138546787147822) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 918833285130780712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 138004547862560) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719069) (lf 7305649325995941199894) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118208171548823) (lf 711652306961285144) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 900819985864507438) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130512371275055172) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 1153012775078117412) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521685) (lf 711654508668895260) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259987013) (lf 9298122895628379537484) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 138005085798516) (lf 15906709733) (lf 15906709733)) (node (lf 3440993) (lf 7969930296323065118788) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 86865915248670) (lf 13355901063) (lf 13355901063)) (node (lf 128654337392778) (lf 86867056115742) (lf 128654337392778) (lf 128654337392778)) (node (lf 183623811153934) (lf 1130504671472320532) (lf 183623811153934) (lf 183623811153934)) (node (lf 68727329169461) (lf 738668406630514702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 112155823800360) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 1130512369127571492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 936839987327189024) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 1134990677302902808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 123151745450030) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 9076689887159191650340) (lf 3359035) (lf 3359035))) (node (node (lf 34636831121431) (lf 819740897712635932) (lf 34636831121431) (lf 34636831121431)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 6789077433839769534472) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 1071975471858253894) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 878287699444989976) (lf 1071986468182655064) (lf 1204363)) (node (lf 352291) (lf 9297969746852769595420) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 1130538755527983112) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 1153012773199069192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2885787659) (lf 109962102112296) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 8265042151815214858270) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 972862741730230294) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 828743699054985236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657363) (lf 1135019269370642508) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 1008905279020367916) (lf 3825639465) (lf 3825639465)) (node (lf 123709622395033) (lf 1130517866820010022) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178773) (lf 130855171833888) (lf 3178773) (lf 3178773))) (node (node (lf 48932092846089) (lf 7527082313574408159256) (lf 48932092846089) (lf 48932092846089)) (node (lf 680003) (lf 900819986669961270) (lf 680003) (lf 680003)) (node (lf 1153045214430691536) (lf 1130538760359821392) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391821) (lf 8707800042780114944038) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 140753462198380) (lf 10000343173)) (node (lf 25841275035655) (lf 963856087936303132) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132727140421) (lf 1130531059214909452) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127639757) (lf 1153040260990173192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093899) (lf 123156241842220) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593222676) (lf 117653515894824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 107762541953056) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1071984264595963924) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47832447000599) (lf 5829873772398985314328) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 123151745450028) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 1099008059235991584) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850667668) (lf 963853888913047576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1099005862830047336) (lf 1990851) (lf 1990851)) (node (lf 3424599) (lf 1071986466035171384) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 963856087935901724) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 86864505962526) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 1044920335231418382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696914000) (lf 8560117989505461846028) (lf 24696914000) (lf 24696914000))) (node (node (lf 1171597) (lf 963877534721294388) (lf 1171597) (lf 1171597)) (node (lf 9002857884217955877012) (lf 1135006070465789992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 138005084799008) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 1071975468637028374) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488019) (lf 7379409281792660979736) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1008906378532012078) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 972885282054144068) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 8707691955289546227748) (lf 3359023) (lf 3359023))) (node (node (lf 51129237020685) (lf 85764860084252) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 1135030259721961556) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 17181925614) (lf 16443613413) (lf 16443613413)) (node (lf 3162467) (lf 1153035866970128452) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40134926082057) (lf 900806791725080606) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 6715425577628246376478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223437) (lf 1130517865612050452) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980596) (lf 7969732108252646506510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 963880277192015939) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 117653516222504) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 1130531060825522212) (lf 6510288983) (lf 6510288983)) (node (lf 3449251) (lf 936849882931986464) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301653) (lf 900803493190008856) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 1135030259721961518) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 1044943975603830854) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522875) (lf 9002983975657512042532) (lf 3522875) (lf 3522875))) (node (node (lf 10551816850382935736334) (lf 963856087935975452) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912455614661) (lf 1130511267736879112) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 828737101985218568) (lf 16577847527) (lf 16577847527)) (node (lf 3375485) (lf 1108016363505369158) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 9076770976141740277840) (lf 155659)) (node (lf 8191210140077751713934) (lf 900805692213280796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 972862740790706184) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 130851010773000) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152083657170950) (lf 963857187447529502) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 8264952079822667284510) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395977) (lf 1062934734143586324) (lf 53331750395977) (lf 53331750395977)) (node (lf 974963) (lf 1153011674090078222) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 1135017065582231619) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 98959536537644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1130537657895387172) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 140749836845088) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301641) (lf 1134990677302935576) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179345) (lf 138004682817606) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227973) (lf 1153049058962374692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 107212584615960) (lf 1153055659521900632) (lf 872488965)) (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 137998104789004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1153022668803866632) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 123158389325864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 130852286808086) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 140747420729364) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190661) (lf 123158389325908) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1008906378532012076) (lf 12416639129) (lf 12416639129)) (node (lf 123159866572952) (lf 1062940781927301158) (lf 123159866572952) (lf 123159866572952)) (node (lf 3424537) (lf 130855843004448) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462613) (lf 7896026202248525037592) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 1108016361357885478) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 107212853018652) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 9298167905236374257692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 1107970729880502284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 9003074032256896827400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918820095354028164) (lf 138551552344108) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 109955994992680) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788998) (lf 114359611818016) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 1153055654958497812) (lf 2072701) (lf 2072701))) (node (node (lf 84023517438318590189256710) (lf 7379400274593406222360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056381) (lf 819754091852234798) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 130854232195099) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 140753863868448) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 9298167903037351002136) (lf 253979) (lf 253979)) (node (lf 963880284776317062) (lf 8265105225299742343240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 130857722282011) (lf 7047258181) (lf 7047258181)) (node (lf 3440987) (lf 1153055657374416952) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 963857187447603230) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436432455) (lf 1098963530759962638) (lf 5436432455) (lf 5436432455)) (node (lf 16443662515) (lf 1071971069919363084) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155209) (lf 963877534855512118) (lf 1155209) (lf 1155209)) (node (lf 65424767508519) (lf 1008906378532012072) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 747687708499165220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3129406) (lf 1153056754604359702) (lf 3129406) (lf 3129406))) (node (node (lf 118209782210711) (lf 9297870665461944008728) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 1008916274136809518) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130533261996294212) (lf 16980386013) (lf 16980386013)) (node (lf 3375413) (lf 8560172045895129923620) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 918820090991149084) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 1153056757691367492) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1071986467645784144) (lf 1204357)) (node (lf 53328528777241) (lf 1008892084880785436) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147913) (lf 1062934733338279944) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 8560027915313891016712) (lf 860233) (lf 860233))) (node (node (lf 110511187370119) (lf 1008913529518686238) (lf 110511187370119) (lf 110511187370119)) (node (lf 1360121175480778766) (lf 819741999237611550) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 123709085556937) (lf 1107970730417373204) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 1071984264193310734) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 112163272949836) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 117653515911212) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 828753601303609382) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 1044942872669356064) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 918817891967942680) (lf 48930482233365) (lf 48930482233365)) (node (lf 2105533) (lf 8265060178308352278580) (lf 2105533) (lf 2105533)) (node (lf 141302345474265) (lf 1130522267685158992) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162439) (lf 7969822193439333613606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 900827138058944536) (lf 1153051262549065832) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 7896107269240841109532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 882790748511567884) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 8560172030501967134728) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957888517) (lf 109964249595948) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339638464533) (lf 9298122870339612098590) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 140754333909014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 6789149498030877360148) (lf 7852597337) (lf 7852597337))) (node (node (lf 810733705035423890) (lf 1008923977362178134) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 499763) (lf 1008916274136809516) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 3473693) (lf 130856379940896) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007063) (lf 7896107267041817853976) (lf 119309428007063) (lf 119309428007063)) (node (lf 112713432342661) (lf 1008906378532257846) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 8707800052675719594040) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 107212853067804) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 819741997224230942) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 738675560569667598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040935654) (lf 6051171644292049518604) (lf 16040935654) (lf 16040935654))) (node (node (lf 3154239495) (lf 117653516083246) (lf 3154239495) (lf 3154239495)) (node (lf 134702591025301) (lf 138546786975784) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 127553751547936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585126035516) (lf 936831191234117654) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118207768879251) (lf 8264843990133075312664) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 963869282075574318) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130538758749208632) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 7969741127546529169444) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 6641539521041959993372) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 1008918473160163404) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 86865915215902) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 819741997224280094) (lf 3154485291) (lf 3154485291)) (node (lf 183623811153990) (lf 738675560972320788) (lf 183623811153990) (lf 183623811153990)) (node (lf 8389566549) (lf 1153051256375050252) (lf 8389566549) (lf 8389566549))) (node (node (lf 114358739894408) (lf 1135007169977540662) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424633159703) (lf 963880277192015912) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 882795697320525860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1044925280483049504) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900690) (lf 918817891967893528) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 1008918473160097838) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1107993270875504708) (lf 16980353181) (lf 16980353181)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031))) (node (node (lf 8117414155484147122316) (lf 1134992876326158364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 738675560167014408) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 6789068426640514777096) (lf 7986798663) (lf 7986798663)) (node (lf 3375481) (lf 1071971073811677254) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 140753461968976) (lf 1204359)) (node (lf 1297089471455658008) (lf 810733700471226396) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 128107668906181) (lf 1098963530357309448) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 7969741112153366380552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490135177) (lf 13086588968) (lf 13490135177) (lf 13490135177)) (node (lf 7717953587) (lf 7527172388865490616350) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734856) (lf 137998775877654) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805928259798) (lf 675621310113693716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 83418980732527781374738436) (lf 1008918479804039244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 918833285130780716) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509769) (lf 891803996086911014) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 936857579513495584) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188937) (lf 1134990677302951960) (lf 31338296188937) (lf 31338296188937)) (node (lf 565315) (lf 9298122882434240004148) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 1130533262801600592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375433) (lf 9076626837863919976486) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630683653) (lf 107212584943640) (lf 1153055660595642472) (lf 4630683653)) (node (lf 1026919682161262724) (lf 7896125283639350624284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 972862741059141644) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 8560181037701221892104) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121271134789636) (lf 5637693484) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93089501971846011145191444) (lf 109955994976296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 101165472088096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825560) (lf 7969822183543728963604) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 1008918473160097836) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 1099005860212703264) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007049) (lf 7896125281440327368728) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412634141899923931268) (lf 9298167919530025418806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891)) (node (lf 3539285) (lf 8707908139066776682552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 963857187447570462) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 891797947900542990) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317388120144) (lf 7305649320498383061004) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10671480967) (lf 900818886352986164) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 98961684070440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 15973179424) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131228) (lf 8560027923010472411158) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615582834823) (lf 711652307095502872) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 918834384642424878) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 936856485035114564) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 7305739405685070168100) (lf 3440941) (lf 3440941))) (node (node (lf 33537319477261) (lf 7895918118056491204636) (lf 33537319477261) (lf 33537319477261)) (node (lf 40136939708425) (lf 9298167931624653324364) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 135255903092763) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 86865915265054) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 963857187447619614) (lf 24741897609229) (lf 24741897609229)) (node (lf 183623408467982) (lf 882790749048438804) (lf 183623408467982) (lf 183623408467982)) (node (lf 139104664576181) (lf 6789140487533087719438) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570207763) (lf 109956800512067) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 963882476215304232) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 972867689868099620) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 1044926379994693664) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 83565971079192) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 138546787287086) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1071971071529975844) (lf 3391803) (lf 3391803))) (node (node (lf 34636696838159) (lf 900805692213264412) (lf 34636696838159) (lf 34636696838159)) (node (lf 57730333745161) (lf 828747552714588168) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1071939183813246984) (lf 16577798375) (lf 16577798375)) (node (lf 3539321) (lf 1071984267951407174) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597579) (lf 711652308504789016) (lf 9003074076237361938520) (lf 1597579)) (node (lf 417827) (lf 7379517370382741323804) (lf 417827) (lf 417827)) (node (lf 119311039013001) (lf 140747891343368) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638249672) (lf 7969822176946659196936) (lf 15638249672) (lf 15638249672))) (node (node (lf 2885804043) (lf 109964249595944) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 1130522263792844822) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805122822326) (lf 936830091722489876) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99516071190675) (lf 117653516222499) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 1135006070465789996) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687688) (lf 972868789379727398) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195157) (lf 140750776483872) (lf 3195157) (lf 3195157))) (node (node (lf 84628054252200188107210772) (lf 7896017195049270280216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 140754334384208) (lf 827427) (lf 827427)) (node (lf 3440973) (lf 1153040263003439142) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 1134990677303123992) (lf 1153055660864077932) (lf 11074084997)) (node (lf 56628003282983) (lf 1008892084881096732) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162629) (lf 1062934733606715404) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 8707908112678497615880) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537246853) (lf 123151745310764) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740181) (lf 123151745122344) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 138001863180320) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 1153049057888632852) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30238650327059) (lf 702645107438092312) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564861) (lf 138546787287084) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1044936279022436408) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 140753326932000) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850667656) (lf 1008889885857841176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5839069255) (lf 9298077857433082495048) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819)) (node (lf 3473751) (lf 9003074058645175894072) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617434119) (lf 963856087936163868) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 810734797835304990) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 1130531059349127182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317388120144) (lf 1071957875779633164) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 14026924173) (lf 1008905279020490804) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424645268) (lf 900819985864507432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 135250333057056) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 9076770944255903072278) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 7526983234382605828120) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 1135007169977434158) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1130522266879852612) (lf 8389369933) (lf 8389369933)) (node (lf 3408175) (lf 1071957877390245924) (lf 3408175) (lf 3408175))) (node (node (lf 85837127663781805736280084) (lf 85764994301980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 698134917183275016) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933)) (node (lf 3195235) (lf 8560262135479863541828) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740061028098481635332) (lf 900827138461597726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532857727317475340) (lf 7379508364282998194206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 663629) (lf 972862741596012564) (lf 663629) (lf 663629)) (node (lf 138554908754100) (lf 8560027918612425900046) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12013707411) (lf 963880284506996808) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 123151745450024) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 1062939682415673380) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 972878680487821344) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 918817891967926296) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 7527091336166825705524) (lf 516143) (lf 516143)) (node (lf 12986944727638820388896) (lf 1130531063107223622) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3350935) (lf 9076770951952484466724) (lf 3350935) (lf 3350935))) (node (node (lf 855771350710796430) (lf 1008892084880769052) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502125765) (lf 891797947497889800) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 882780298318970888) (lf 16040911047) (lf 16040911047)) (node (lf 3391869) (lf 8560262142076933308496) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 918820090991198236) (lf 18144022470681) (lf 18144022470681)) (node (lf 114912455614601) (lf 1130522262853320712) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205152083657170948) (lf 963857187447791646) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1360121175480811558) (lf 9297969747952281223198) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 5436448841) (lf 1130533258775068692) (lf 5436448841) (lf 5436448841)) (node (lf 7986896951) (lf 1071957875913850894) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801122323) (lf 1135017070347386952) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 100059182383148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1107975678689460260) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 891820483057057824) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 810731499300438040) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564857) (lf 9298059832039456702516) (lf 1564857) (lf 1564857)) (node (lf 141302345490649) (lf 1130537660177088582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260741) (lf 1153051257985663012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 107212584632344) (lf 1153056759033544792) (lf 1409359877)) (node (lf 1351717) (lf 9297978754052024352796) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 738675560435449868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 7305793433487435923464) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 138549404860456) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 963857187447930910) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 138004682424342) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986815065) (lf 7305649324896429572116) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339626117) (lf 138546787287107) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 1135007169977434156) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1130533259983028262) (lf 761939) (lf 761939)) (node (lf 3375389) (lf 1098992666072973344) (lf 3375389) (lf 3375389))) (node (node (lf 119307280507029) (lf 8264961083723387158552) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 138004682965080) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 140753461624870) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 89620667007004) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 86864371712030) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 140754333827084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554371768524) (lf 1108016359344619528) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1171471) (lf 98960543219758) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 112155286683688) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617969311018801217558) (lf 138002668584992) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1711436585663037532) (lf 1153056754470141972) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84023517546404981246148614) (lf 7526974227183351070744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 900818886352863278) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 130854233006136) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 140753998102560) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 711654505716105244) (lf 1286299) (lf 1286299)) (node (lf 1035937878814244998) (lf 9298122893429356281928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 130857722667116) (lf 7047258149) (lf 7047258149)) (node (lf 3473755) (lf 1153056756886061112) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208302727) (lf 1134992876326379548) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 1008893184392396830) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436432399) (lf 140754333843470) (lf 5436432399) (lf 5436432399)) (node (lf 16577880275) (lf 1153035863212032012) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026907785) (lf 1008906378532118582) (lf 14026907785) (lf 14026907785)) (node (lf 65424767508503) (lf 1135007169977434152) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25636552766) (lf 747687700647411744) (lf 25636552766) (lf 25636552766))) (node (node (lf 118209782145159) (lf 83565836828696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548469) (lf 1135017065582231598) (lf 1548469) (lf 1548469)) (node (lf 15101304989) (lf 138004682801220) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 9076680879959936892964) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 85767544438812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 698140414741495816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1071934785766670344) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7969930297422576746566) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 9003074071839315427408) (lf 1335429)) (node (lf 1297054836638056472) (lf 1134992876326207516) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 119311039013061) (lf 1130533257969762312) (lf 119311039013061) (lf 119311039013061)) (node (lf 860201) (lf 8707601867903835865096) (lf 860201) (lf 860201))) (node (node (lf 10268778629) (lf 1134996726899245086) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 140747891441684) (lf 14027432137) (lf 14027432137)) (node (lf 7986896951) (lf 1071986463216599054) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465157) (lf 963882476215304259) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813353) (lf 123151745138732) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 1130504672680280102) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 130855037599776) (lf 3326217) (lf 3326217))) (node (node (lf 31337759285257) (lf 83568521232408) (lf 31337759285257) (lf 31337759285257)) (node (lf 2105529) (lf 9298077846437966217268) (lf 2105529) (lf 2105529)) (node (lf 141302345474257) (lf 1044949473161969744) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211591) (lf 8560118003799113007142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 918817891968114712) (lf 1099009166532313192) (lf 2483134469)) (node (lf 98967120789636) (lf 8265042150715703230492) (lf 98967120789636) (lf 98967120789636)) (node (lf 630859) (lf 1130511268005314572) (lf 630859) (lf 630859)) (node (lf 68726792478765) (lf 1153029265873731592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 112155286667299) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 9298167906335885885470) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 90170355646496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 7969741118750436147220) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 1135024762163740739) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499755) (lf 1135017065582231596) (lf 499755) (lf 499755)) (node (lf 1558296054108602394) (lf 1107976778201088038) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3490077) (lf 1098997064119549984) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 8265042148516679974936) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311429) (lf 1135007169977679926) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 140751985139800) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 1071971072872153144) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006706695) (lf 900805692213452828) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 900806791724859422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 747682759824424974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958122) (lf 8559955859918876213260) (lf 1958122) (lf 1958122))) (node (node (lf 3154370575) (lf 123151745310766) (lf 3154370575) (lf 3154370575)) (node (lf 103915996881045) (lf 819754091852234792) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 138004279394336) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088509751603462204) (lf 130851950297110) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 87421443301511) (lf 9297861658262689251352) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 1008905279020367918) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 140754334187576) (lf 6510321749) (lf 6510321749)) (node (lf 3375401) (lf 8560036937906308562980) (lf 3375401) (lf 3375401))) (node (node (lf 1286173) (lf 6715326497336932417564) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 1135019264605585484) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 9002902928456405270596) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 107212987236382) (lf 13355835527) (lf 13355835527)) (node (lf 3154468875) (lf 900806791724908574) (lf 3154468875) (lf 3154468875)) (node (lf 1504246260973486094) (lf 1130493676355878932) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 8389566517) (lf 6051198666989325418510) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 918844280247222307) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1008916274136809512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 891802890870751259) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 140748494503968) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 963853888912687128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 1135019264605519918) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130538759554515012) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 1071965573971755044) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 85764994334748) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 1130493675550572552) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 7969660047360073564168) (lf 7986798631) (lf 7986798631)) (node (lf 3408249) (lf 1153035867104346182) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 13086916643) (lf 1071984269159366744) (lf 1335431)) (node (lf 303139) (lf 7896017197248293535772) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 1130537656016338952) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638249700) (lf 8560036922513145774088) (lf 15638249700) (lf 15638249700))) (node (node (lf 900803497552822404) (lf 13086605352) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282405043) (lf 900806792530427934) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259766) (lf 6789077440436839301140) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 83418980840614172431630340) (lf 1135019267223158860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 98961684070444) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 1130512369261789222) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260685) (lf 972886377069330464) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 6715425574329711493144) (lf 48930482233353) (lf 48930482233353)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 138004682899536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 1153022670817132582) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 963853888912908312) (lf 1153056760107286632) (lf 4630814725)) (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1130522263121756172) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 8560226073697495678984) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537246859) (lf 117653515894819) (lf 10537246859) (lf 10537246859)) (node (lf 93091568025198314593337380) (lf 112155286667304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 138001057775648) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 8560117993903508357140) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650343447) (lf 1135030259721961539) (lf 30238650343447) (lf 30238650343447)) (node (lf 516123) (lf 1135019264605519916) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 140753058463776) (lf 3440927) (lf 3440927))) (node (node (lf 828746454143238280) (lf 8265060162915189489688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026930679425286276) (lf 918844280784126024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 130857454231656) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 1071984267011883064) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 85767544659996) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 1008893184392364062) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 936833944174329870) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696946792) (lf 8560027917512914272268) (lf 24696946792) (lf 24696946792))) (node (node (lf 86871016292486) (lf 98961684193332) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 963869282075574312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 16846274592) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345131196) (lf 1071957876450721814) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118207768879239) (lf 6641539518842936737816) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 100061195714606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130517868833275972) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 7969822192339821985828) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521677) (lf 8264852999531353325596) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933703852103) (lf 1008923970718318676) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 138005220016246) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 8707800059272789360708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7305658333200028598407) (lf 810734798842003486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1008893184392413214) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 891797948303196180) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 7231862345302922264590) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 109964249694280) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 1008918473160097832) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 1130522264732368932) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 130853024088096) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 810731499300421656) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309023) (lf 1008923970718318638) (lf 4228309023) (lf 4228309023)) (node (lf 53332555800609) (lf 972886381565771846) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473723) (lf 8560262117887677497380) (lf 3473723) (lf 3473723))) (node (node (lf 10551816850933027127318) (lf 918820090991181852) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 99135754527527676485877828) (lf 1130504670667014152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 738665108095631368) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 1071986466974695494) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1153051261475323992) (lf 1597587)) (node (lf 1351843) (lf 7527091322972686172188) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 140754333794312) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638233288) (lf 8560117987306438590472) (lf 15638233288) (lf 15638233288))) (node (node (lf 9597722763) (lf 112155286634531) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 918821191039942686) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 1044920335768289302) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 972858889278324756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 117653516222531) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 918834384642424876) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 1130522264866586662) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277077) (lf 972891874627551264) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252196339615170568) (lf 8264952076524132401176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 8265042165009354391606) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1044953871208480856) (lf 843843) (lf 843843)) (node (lf 3457357) (lf 1071984265803923494) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 711654507528044572) (lf 140753999085686) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1134992876326518812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1130533258238197772) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371817700) (lf 1071984263790657544) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13758472325) (lf 123158389325868) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025331) (lf 138546786959400) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 108856349032475) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 1153051256911921172) (lf 2072827) (lf 2072827))) (node (node (lf 47832446984211) (lf 702645107706527768) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 1008923970718318636) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 3244321) (lf 135255903092768) (lf 3244321) (lf 3244321))) (node (node (lf 972878684850651272) (lf 1134990677303263256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 98531217821732469624815622) (lf 963880277192114248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1108013062084804712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 1153051259327840312) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764917767) (lf 963877533110681628) (lf 4764917767) (lf 4764917767)) (node (lf 31338833158153) (lf 900806791724892190) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679251) (lf 9076689873965052117004) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171593) (lf 1008913530995081268) (lf 1171593) (lf 1171593)) (node (lf 1499191) (lf 918834384642424872) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 138005219033120) (lf 135804250415255) (lf 135804250415255)) (node (lf 3129462) (lf 1071984264730181654) (lf 3129462) (lf 3129462))) (node (node (lf 118209782145171) (lf 711652309645639704) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 918844280247222318) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 1044942876092203076) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 1153022670682914852) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280076) (lf 810733698323644444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 140753864188020) (lf 15906676901) (lf 15906676901)) (node (lf 3309923) (lf 1071984267817189444) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205143286557491204) (lf 918821190502998046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068532865973856059404) (lf 7527082316872943042590) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223433) (lf 1130522263658627092) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615604) (lf 1071946880797409294) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 1008916274136809507) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 138546787287080) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1130533259848810532) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 1044936275599491104) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 83568521216024) (lf 18143619768329) (lf 18143619768329)) (node (lf 516127) (lf 8264961099116549947444) (lf 516127) (lf 516127)) (node (lf 1585320401323098144) (lf 1062958374113345606) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3547567) (lf 1153040262869221412) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 1134992876326191132) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 1130512367248523272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 891787497707929608) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 8707836094666878156880) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p30177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc1ff9152a3031e0c03f517f882a187289cc2cd0cfd17be2e98616810f17bc89c40858c421902000c0850002021a127c2f7049d43661ca802b075506960d290d8a2db0e748b6517d8bea185a29dc53b0c79449e2e991729eeb193c7ba4783a24e1e0a8bdc02b09d545e62ea9172a2ef422c30b51758cc21a528b6c04922d945ce2fc8616a2e308642f88242a2df17e4873516d882a0eda2f6c5f521bd12e61cb85ed09720efa3a4c00900321d228b5d0ab0f1d45a6166812e89b31f343a644d389b2134c2a5453b8b6a19e2275c3950b9a12841d544e989d214ec27550bf80ea42fa8b3c4a307551e461ca805f07a6130c8b08791028d45962f0911ca2c70e743a44145872e0efc0a2879185ba1e428b0c5ed09860efa8afc0830e1b1f34386515d8356456e03280968613180403483c8860f0c1c1a383088067085c01951598cf20a6c323515789ba0f22391c00d001205a21e1c39f07850b763f0872285b30b7419f82d8a2ab15bc2c950a980ea42a28a9c5d70c293bf60b88e9b03223bf20b8c18f03363a7a0b6c171002a05b2340c68122a63bb412f8efea2a7098c1328ee88d03380c6fd82611bed19f610f8043045d191e34085a70cf9190e32385a50c8545462b18462a29f200c3abc7e90ead4536136828a8ffb0a2c3fe87ff0eb909461c28250a29718d4828514981f605aa83ac79b0ffe1e923a9d0750ea508ae10b802f04ee08aa34ec0fb025d1a6634c85af0d3941d63ff880c8b37072483a854a8b33166c2988598902b20543bdc33b0efe1dea8a3c2f1228b203c3b8c7f30ee1450e34b869505fe13928a0c2f909c907ae0e381eaa27f15c42c9513d982a1a8c602513b8be6192289cc2e50485005e00b85bea26f17fc32651358bfa1922899c39700c20efa898c29706ad44be024812aa25b08842ff85bea2570404269849aa25302043a2c745224f1fe438348099012202c3d6512587e60f645ff51239a960ab464551218cda322a88fc4ab10021ec63f987b0a23b0e7420b803f076d199e2df86c10cce152a88dc4150c2944662f98616a22f120c4f547f190021ae437dc6fb0fe144562a986c687530e541d451138e861e363fb878ca22314e42a4845aa21f0b9456e510d842e08aa74bc18902fe065474b510b999a32040c481771812019464f4c6998d22f9c0bb8be298d306240bf8c688cc71b0433151098bb61b4431f5107857e0d5a882ccdd19961a9c6665103872a17141f283a88cc7198c2a54033855a171c019822ca20303ec09550ff885e15442235061870a418287ec1c506ee04dc0fb50fb838a0dec06781f8a1f31a2436f444f86c618e4366420183920802224c4490a52113a87bc54f0a0615ea87ac55d0c664142879c4c921421cda36dc5690db504ce2419014825b1afc36c86db0cc2176c2df4005825a00340994003800a000c21f80b0a1e3087c01e85e3059608d2379c04907651bc600386f30de10f2e03983caa1df1604876c6e521d7411c3e747258fe61c921e5c39f09c218041e550e98bae0ec2873c22105ea093a872c5c70455433e1cf90cea1c7136c1e450e1844217e412650df8baa185a14fc29f06ad437614b8302a1b7012409750d981f605ba86bc39d043e012c010471d8ff21c72630cc6318c2152a86ac5e500960ed23c4c7cd0f11434e3fc87448d37198434d50d1880a17dc1e350cf89ba100c1e450cd81fa0d5a863c4db0d3502960e680a4878b0e7c1e243c7873e0f1a85fc39f218d1cce85f8732a0b71bf439c47a7a0b61e9a865c6210c9143263d187faa18f18141e350c58c06093a861c22104a143062468592a17f202c3e750bd8b6a19ea85dc60121730e7c1e550b7a146160285ac39f0c0a0f2a84fc1c7213d42ce314827a8e2b1fac38a509d838e42723d1c80b0f4542c63c3871f8fc21c7a857c6610cf11dae2b1845a8e031c043b550ad8d7e1b6a855c7f90f0542a6302824e8f6f202c3db50a78e521f4237ec6fd0f4d42963ff8752a147413c3e847bf8fb21efa850c6fb0f7542660e39098a13f15ac84ec36903d5426e2b48460a13315b41b881eaa12f19bc1af86caa12b421432c50938bf61922848c80910161d92847c5f50c293cd62d186968c3f187c35686af1df9187e77f86b11e55187630e85a30c3d3c0e7818f2f0d663cd2846c5b50c91422e2d185a50c91422637f88048df31ff431a86f90fca1972843c6df0cb64216404880b0fc5420e82f87fa8e071c0c40486e48fcf1bf43f3506986c241a2840c6e320ff411c3fd507d901a413c83bc35d20ed41ee111822506ad41e6307865a8edb1c0c3b682f0a0ef158433786ca8e531ffc3945075820208023b3c7ff0ecd41ce1d083a30a9541c614882b8a0df13d424b84aea0db125c264506b8c6a09fa834c5610c6a1b32833c1c30ac20772832c36d024607a2831c5610d9541860e4815104011d262f083b68ca31fdc3a4464f8c9e16b432847638e021d8a82fc70310121f6a82ec68b0dc11f6e34586de8ddf1bbc3ed85a0a0b71fa440850598dca415e145905590221d7e3f4875e8eb7202c3ad505381f60082101c1c90405414632c86cd0fca413e3ff87fca09b202c399504b838a0dfc37281f92093204c39dc7d90e75411e40588088e5f14a423946ff8dfe1cba822c4830b01410e2da85a506e215b40f486dd024619fa0f4c1c703d1) (ReplayFast.packedGroup 6 0x395e7b485791dd533ce03483c48fff01a43fb42dd88d23dba003c007007e050e2eb83b6800f03d47ba814300d2019c8eb80071dd9050e7ba81431cfa47340da91651cea1abc740414381ea3dd41e28eed000e41ac0a183d91edd050e2348f6a80b733c4679854a800f1ffc0da91d9036205d487f839707b2016c76a8e571e9e3aa417180f103e20264016821902860b7400350ff8ffe3dac8ec91650d5e3dc2291c43f075103d68ee91df00ca43fc006816f02d60e148e580f50fee00ec7ba82030ae2148c8b084691ce547768ef90ff001a472c07a803b1eea01940b7816b070a1fdc1018eeb0ae2148c8b051cb80ca03d43fb90ff007e00347ba8f03035605ac0b783850a46080a0ecce79079e39da07ad0ff007e00340328f75239647748ef816b02de0e1407a90c505ea07640edce7920d643920ecc4691ed63dcc3548f5481eb07bc01d8039007e008c7ba80f31c9a39dc737843f040639cc298853d03a2079c22d8a2881e711a42338f6b19de39547b08ea71e9602641ca91cf043201643c087850dda1c6438a80f501e6000c06881db03b20a0c1428778a3c31bb43c051df811e43fa8e5c0652395477603283c4a3970f148e58f6b07ca3d828edc3ef07c63d9287fc065078a43fc7ba8097035239d42348f54a3b33d641ec8f54a3af39f41ec8e78a3ab3dc43508f72a3a739f41f28e76a39b39ec1f78e7c89b313642e550ff9eea43fc8e651d18ba618528e6c065078a47328e7c43f2205473673984691dd5472e1ec83cf1ec93db621a843f08823d847b691438bba0ed2776ceed07b23baa87fc065078a457404b81a321fe039430e9142a393422c3eb5043861a0b647538e5520863dc28b0d16121ca11a43eb8e7b1cde175c2bc8e7709462f028b0cf691d4e15e47b787d70baa2f042528f70a2870f147ba916120d643948a151619eea45847a58f6b1ed23a9c72a825b0af20744577910913c543fe7ba87ff1e06175c3eb90fea37b02dc010518d8ae2080a8b4c3b70bc23a028b0c4691cf61acc73e51439ed21acc7b551098ace079a87fcf6f21cb11a473f508d9eea14843ffc7ff1ed20f647bb506b8bfe46a2821c1d10562284a781cf031ed20f3c7b14f0387c60f5c7b0480b8e3e001a3ffc3ef07ae3daa3fcc60507911fde2fb83c8820341cc08047f38c06450a0a2c05f02891fae2fd908c8fd3188488447e18d86410a3efc36320d5187e30f8f0288a70e7422947d9836645a23ebc5f30c311f361cb91608f9701848c647c9842e43920b8c19502e11f1e23d90fe83bb070c0ee41f9838a07e2116c2170459077e0e181de83c3070c0f041fb838a07ea0fbc1c503ed091610c8244847f086411f43bf872e0efa120c21904811dfe1f491bc8e7b1dfc39e47318efe1cc23bbc7d90eed1ea63ec87d68f431f643d4477d8fb21e82387c77d0e1d1bde3e686f68f3f1fa43cf47978fd21e5a3b4c7f30ed11dd63ff87748deb1ffc37a479b8ffe1e6a3e0c80b0f811d063f087408e7f1fac39f47138ff21c4a376c7f70dd916863ef85a08a5f1f2c29747c58f8a14ba3e1c7c70a5d1f063e0852e8eef1f2429747758f8614ba19dc77706751bd63ba833a800f1bd400346ed8dda001a37bc6f7000d471e2da863ea2e3159c89f45cb80c245c2184c39f061112e61ef84b884a30884128422b8b9608aa895c3a322551b6e35f86da8067098401946f3873a1bca874c39d21d1433e03990ce8207072c0814273844609ca125c221049507960e381e483cf071c0f341ed838e07b211ac21f046908c610f82308467087c1194249844209221d9c39d07650ee61ce83b88db31afc36c46d78d7e1b5a36ac6bf0da90f261cf83c885430894150449b8746126a117c21f045d07fe0e481fe840b072410241fd839207f236ec6bf0db9418e1b29062876b0e741da43b1873a0ec2270c60109c145be038916ea307088c8c151c580da438286ac39d21a9114e22983b4849b00842d8824ca387052401051c18c0a102c1e351bf80d242e23bcc52f06761de43e4516787d2459a8dec03522cd46ee03491b98bfa0f1a8dbc40b073e136c18442c78bba0b1a291c5710a451de63ec8778a36b019c127518784b6461a8d9c5fb0d2946c601f841722b946be30191a8a35b1bc43c751ab8c0a46a28d2c221234946a6110824c849f0884127519f8fa21ebe3ff87aea2cf0e542e291668d370e5c8cf46638c060bdc34d41018cc6152c080849aa11b423434a43ab872a0eaa8d3c22100ea181412642438432090a8c3c2190bd6461a8c1c6252305469617b86030495468e1b78356a18b01c411082ff218942a611090a8a343009c0c88082a33f12ec1df47bb8a5e1eec3f987c4a1530bd4854519d80de42e2127c603049d466e3018694a3331e0c0415197879a18728abc07322ad13861cf807309c20f2238cc7f70e31465600d80d6a32706c401d8096a2db175c8b6477390161dcc19d411781e205f42518035022d46462d68616a31f174c042518d85c645c28c5c221215146260d18096a2ef17cc8bb43b7873a0eda8c3c2e304850b1e1ce8045230d0af616382bd06ad021e10c8086a2af17dc1cf840922ad1e4e2d885b30041136626c8792a30f115c1da518589be05ba871c39f0bea10248715183814609ca25cc05509710bf6332835685f70bec17e83568fbb1fe43ee85a0a2a7)) (q (ReplayFast.packedGroup 6 0x468a846c7c120871eb4259503981fa0a827bdc06b232a05ca16ec5c700521c1c38290d30ca21f2411682dd06b609b47bd4f7d8ae608027bdc5eb00a60b741218f7985220dd47bbc6f50eba0a2a7b9c06f23713dc6015819b233213aa013c02723421e0c8b34115895204527b7c06d20d53dae2da867e9ed3171c01485eb009e1c1c38290d30ca21f2411682dd04860a441ad8283050a1dcc3a8827e9ecf009c1f587789ecb179402582329ec7010c1194e75808e39d27b0c5730405199633282a09eab01c48734f4b808e178c16882349dd71ee42624ed5808a0eca769c3fd076d3b4613983569d53193c81c4ea78b6a169433f4e85804a0202741c025009e0202740c2cb046913562f2804b076d133e26a84cf0a9539f602491629cf701142294e7987560ea42ab8497089639de3cf87c29ceb1764739c2c90469173e15785ce9cdf17441d445cf8b9e08b2291c5d10a45395e2fb86189cab0a5c1824e4d85c62b72679c41b0c3933be2fb84090c351c46033809681671bb438880b2977300d4156822c9017137467947d98f621f123c2c5a3078d1dee0a681028ef3128c1d5476f89760f5c1df4715902a1b8234dc5e5046513060788099005a0e5c8d6805e88cf00f41174463806a0e54078880b022d1176091836d061315ac0f442dd8bd6097412042a98e0e1c148698651045a4434120824306b60aa413683750dea1dbc17840f380a609748d040ef88ba14d4231405f80be1a6a001c0f301de39e40018f751e064392153c625014109162bf87750fa1084614b82d283b7189c050c0a104e503ce00180671eea41ac16e80ef8006019c85a40078be617ba001c003000e3dd40778e7b0842102c73e8e7921ca03cc35486af1c9a3a0a077c00301dd03d61c7859881df03bc079ce75071e3a12077c6b30d621aac73e8e810bda3a0a001c007000610347ba917705b9000e7ba84690005016621e9102800703bc10880071eea0c2407980f508163dac6778eeb1da6119c00180e51ca9000e0f88059000503d67b480691cdd03be10880071eea039423480ef01e73d2c2058f4c81df0c241ca83a5054e019438a840b1ed639542608099006203d40ed824501de096c079816f1eaa00ec17c87d923a91c567378f6886130c242058e5686133da42008f62854f06ac0d48f7717723d5a108c00709de0a9c18483a5084601a410890b90d4e18042fe8f88861313bc003830908463d9403486a721763d9a184c0071eea10047b586a70d5a3dcc7b8830905b9000e04c877b01ea1e043c280f901ee1c6438a80d100060a1414181d503ae1de207ac39500b2086407a424580b208640f780cf02d605b407782df0dee1d341224341868207aa179c2f302dd39c602e91869cdf42e42fe8f789caf105c7b04e4d86123a02625c56308b12ee63548f7d0d5e3dec33091b31ef1076e10c846903b60e547b041db8132016426084691ec200c40ed4211a17217f47c141db8ef61e0432886ed048603bc16f816e81eb02640188210800f001c7ba80f500ce1fe40ed400781ea019c87080f500ce1fe40038f75012e008c01f8039007611a47b58f611caa1dec21f80990f0a1c547b780b08ef700c48e743098cc246ca07ac61d01e904562e683aa81eb1dec73e80f51ce20c24003860f02291dee0038cf3061203d47ba84691da63d2c77581f1022a1dec0c185211ed11dee4ad898b03fa08e41c289a0822b1dec08a896b15da04e4527477b92d62bb409d8adc8e2f00fc2eb83b486131874184459d8a7a165a260c5eb0be23daa184ccf3211a001e0728006854f11a47ba41f386d207a20ecc38303f904561c281fc816b0a64081409b8bea45d2003c17501ea3dd40038309036206d40ec8cf30b3a312c7268e771ce239bc7398e751cf2026c30e8e7c8137017c0e880f1087e00c48b091cf09821e143c387150e7e1c7c05880b5022a044c232809b06b6129c153852f0ef607cc107459d9eea33cc2ce84691ca916767ba80f5000e0c240d8817503b233cc38b83951daa015c04c8031087e11a47538f6f01e202c438887150dda1e142ce83a88e2f11a47b04211a3c2473a0ecc21123a61ffc0ec421199e62ee42348f611caa3bac7b78031087e02640f880b10e2e1d0423f821097733b4c1e78ed08613001c07a8f751d52395c7268e771ce239ec1848e7900be12ec8b08e7d1eea3aa473b8e4d087e2ee473d8e73208615e42e991511789458601885e9239e1fde8b583be861301a43fb83091cf9395e7ba8e570ffe472416e51098a7a164a781c06720d5395e6798f75000e05d407a8ed508d23d847b58e551dd6395c01891cf03e21e1439f82129dab11a47694ea99e0601a43fb91db1ec60f947bb4007807e001c7548e4d1daa06c40da91651cde39cc73a8e8105b207441588a1303ce15ac1d94ed59d5239ec76a8e7d0bae410e3ff8e791eea1f5c8724ed5807e3b527b6c73d0a5d3b56356916886130c243538e829d531874003803f1eea33cc75481b1036a459423482d91caa3bac7aa8ea71ee23db482182b103ce15ac5c04ea999e6001c07a8f751d5206bc76a910921fe11a47698eeb1ede07c44e850ff8ae207fa7b7ce551dd607447534ed59eea001c01f84691caa395c76a8f6d03ce15ac5dd4eed81321bc276ace551dd6395c75381d1145d3aa67ba8cf308d23dac7b486b31ea9) (ReplayFast.packedGroup 6 0x18d41b191f315d6497e3078656a4a713843fc8302968f497c40042a587160e3430e836706d60da41ac82a50c1e3ee418d8a13170e2d1c31a906906f64a4a152c1c513c62bc45688ac50c6a41a4337837b04da1fec40187730eae09ec152926e8fc31f841b492bb06d20d9c93f836b06b249ec5e48635258619bc40088030ed21d5c9298aeea4f708245188635258619bc40088030ed21d5c4f1925386364a623f0c7e1165a4aec9428b2b1652155c24492530faa1f9c83c8ab48fc349ec31b86350c52071496081c7250a2d7c5de837b04da1afc2b690990fc207a405b827302462e04372835b2402203437a8b99051e0e041ab52c1a5824ab61bd92aca55f033c145527ba4f64abc96792c106f61b9440887e70cae183c4f152cfa50a2d7c1bd86e510221f9c32b860f15d14abe0e7820906c24b04136837b0dca203440890a50ebe1f9c13d82870cae095c577527ba4f64b0495792c986c202bc96452afa5820dec9518a2ea4ff284c1048b84a4f710d493d927f0ada07a409192af168d49fe93f80a7259e2f242448b6706f64252967c3630aba113c40188050eae1ea493e8b6524a62d8293fc1e503d6048c2a68b8717062e141b191f30912141490b527b86b649fc84c81e5020a4b3c5e1866f24f620043b492c515d54b3e1518647086a190c968527f854610d4053927f020a07a42b686430c8e4b3c968c67125954b3e151864717864b3633792cb8dd640f293fc35b24fe4b2693e8751208e4b1e1bd86e4a58b0d6c114831b057549fe5b28b610912154428286710af61f443cd87af089614b493f52c38c6a1b348348553145d4b065b2820914094afe09181e4a57b177c11952b18ac218d495852bb965a08244fa52b1a5261b32957c37b170a2e04951c4892129499606791c9851647242395223820a488a4bdd283255e25ec10583692562159c8b492650c524a149518b290c662cbc95cc6e921594a8e2b383690c6a18dc95186e917794ade2ae92b5a4921b32932d283255e25ec10592b10ace45a494292650dd20dfc372880d1022413c3f386570c1e2bc45748ab506c64ace2ae86cca4cb03a493252b1965a4a145dd863706fe1b9440887e70cae183c57752018d164802957d283255e25ee4bd837f255a262a957c37f040e27d450292ad8dca09b40679056a5571a2426452a9815e47ba953d04903f54a963b9875104f54a7694e828aa54718a431a8637215a03045de52a180e209223aac35b05220c3c11482b50eaa0a0294fc5df04614a7639d8760a5370d9c8725299845209ec19c82b6a52f0da408281e4a52b1a2c8ff86e0a523041427781bea507293c9418a9d14be18d41b18a6f23fe4a4c366906913a20da4948529384da1fec401875b0eae1f9c143827b04ae195a948c54d0aba07ac0608a94a5074a0c3748a9b9536293c30791ff0dca20443f3928f8906196a946c54f0a0a15ea945cf59251308c4943c5e30bbe1b72942c0c1213d4a0e527861d0c1e4a063279032a4a71414929527f8a0a12ba93ec26d04fd49ce939827ea4f718e42ae86cea4f30dc485652778aba113a3aac7690ea949d608284aca4e709b45375271892e13d4264526f8c8e3f12936c52124d715bc2cb52698b6a1902933c5db010949962cb85990ade1482931d047245d498638187fa8feb1c043fa525f8f6212ba92ec1350991496e40391eca4b30c0418181590fd5495e3df84c8a4ab1a2c35c46cb8ce60d7c2ab85050d9620143d49253891215ea928c49709ea1a2425788090dc5493e823924d86fe48ba925c4910ac6164a924c7fb248f411c922c37f0dc9490e23e837f212948c63419230a48317741db523f8e021ed2183c135060d46ce2ac86b923661b2a91ec5650db148ee8d68444a28b1a4417891450dc548e62178444a4570d7c91552378ee21cda91ac68b0dc6478c35b52338e061f8a918c15909cd48be34486e2a45b033c0fd522b85721da4914c8010d95489e307865ca44b0d942b086290d99488e33482d685df08e4177522185221a2c11c82ef0ee2203c3ed4b9d8d121a2c5ce521f8a2e165290ec42f08e54426884845ea437183c35b52198cda19bc5c15217900a48563d4857aa4271a2c8f287daa4230c5c34587db0cda14348f2520f946248362ac9096a12b4254372520b8ae24182904c63520d2481e8a7827a86770a4411c833b240b1d7c14352038d2248061488714a3ff0df41bf8a6ea3fb0dfc371904903f147ee3d3846ca3f310bc8fa50818d1242028fbc10903b947d637287a708e547ce2ac866d0d9547c6401879f23df10bc22551ed8cda418a8f5c38301c646328f4c68b207d479e83f86caa3cb1ae48f1c6fb101d47863be8812a3bf1ddc40951db8aca1ba41b591daa3bb1ec425551db8db242b47b5c5db1ed619028ecc3bd0d2213cc24b84c4a3af159c0f951d58d221b8a73bce770889474e1ad8557015e473e08881e0a39b0de43459081212d472e2fc824aa3931d8c3d551b38df620023dfc7bf102546b63be8804a347178c1184ed990021bec35e4e8b9d163cac0f88ed8a28701248a15195808e08ba8c3c1350d060c128b5c5d9046145a62b3909ca2cf08c411785a3001246a28a8c56703d5439e03983c4a1cb0e041928390a1c3176485dc03d04651ffe20687fe83c7010409881c703c6152a829c06b20a542d633f8679052e))) (q (q (ReplayFast.packedGroup 6 0xfb41f580a9815236ca09ec09d01d6364a058c13f187a04f46d9809d1b26072c0e681c901d6038c6068cd118be30b41528099009e0f841f683f51afe358c6d190d719fa171c1319361009232140c481d100fa1c1c38990d3016208b421a82b31b9609062f09342827f02740748d92827b02746c980eb181a43446bf81c919a20a941ef80a999e6368a04ec24118be167c04e80a9187a011409e840100d24d8209ec0a9187a0274022839d0482317c09e8cfd03823034014804f027e0ffc2048d2507e202047b491531b650fc604e80a9187a011409f8c0d07e60fc46d98da30bae3b4a09fc241027d10260e581cd044201d4010409d8482317c2cf813d19fa358c2e88037072a11dc29c854908b2090462f8217015230f40e081c7039a039460683e7009e0ffc04082dd0e0e42ac86980c51cde0eac1168041087610dc1ad8c85093e041c378809d04fe1f043a843ff827a33f412a826304be34946d984091a810b762e8803722524432120c0a901b630f209ec0a9187a11dc09e413f8b3e317a09ec0430a92071c29c81cd018a1a6c22c40a98482317c09e80a926b6349209ec2dd2172303423b85490a72029c22f83cd07ce43546b140a9a172303411b82dd01524d7c2ec813c81530b7410f90b9181a090462f84770a9214e4053845f0396071c0e680a921ae358c21f88a113ca0084023871919a102a6012805301021c143c686510e0e08642a48539014e117c0e381c900de01ac6bf8ca3072e17c42e583bf028204fc52889c701521bc216ed0b9181a009412081c119fa0ffc6d983f304c61dbc692805305ba02023b7c24126b6317a1ffc24118be0ffc8e28d2487ff33f48dc8d630ede42e4606825507fd1dbe23b85490a72029c22f83cd21d10ffe85c8c0d00a600941208c5f0392020438286510f1a4c940e483ff082a35fc6d185f10b961dbc1df82df194612dc7bd51b9a1723034012824118be0f9c291878b238a1c3c692805304aa020285cc24101be317a410c1cb039a46e2120c1cb039a090460690b91a4a11a46e38d7f073e17f403483c7081a36cc0488021043e33f49b18257104233429b3c2b309522e2285cc241181a3c0c6e3471983a23212204d16f0bf215042a28075049e0f1c85c840909cd167e2348d7e848301e4063823f814e11dc076413da232371a068c2190e321944120823f01a2167c09e86eca6cb146c28b83c2a6c7023c04a93618f260f1a9afcd2504ba36ca9aec00901ad35560e48beb18123554152535b839a072403680d6a6b3095c7ba53578ac20d94366535587da0fd46ad4c5598b60f6462a4c619b0631829a9cc5b07ca31426c1c4691b05340e68182631b6d31862a485410a721514630534f8fb6412487e4d77a6a64d3c1e983e91aed4d4e6a88d5f07ba356a9a7d34f1af54d462d485ab00410ed62ee803f08260ed29a7c3d11b3d20860e381c910d620841038842a69b072c0e6839d007e00829a5c3cf1abd223641d8863040e22328dcc21f007a0082616c1cb039a46e486b8c2ca693063c1568998a68f423c27353458396071c02382c9036604a29a1c40f076130b6012802b18594d06822933fa48e1f3a99ec11522f631f28dcc029004a309a5fec3cd07aa46e46bd4bf997fa0f4c5fc4d55a67a0fb41f98d54a67b30041f28bf8a67701541df533985a204c299bc39d073e10a299ac2f70d2d4cce0f8893aa663072c0e484dd02d54cbe2ee840f076b11441da419b80aa097c0cd532d84b2066e0cd80828f27072c0e68792a657174c20d8614a6530b9456747458e8a01f2993c1c9264b0a94668532383a23332990d321009600fc5f6532197f200f4676531f85ea1c8a98ec4db06094c6e1658230a63302bc0ef53178aaa47da98ad09900824b920b1c15d02c60082989c1c30aaa1dd2988c39d07421162987c55123dd4c363ed90eb0afd4c2e1c2857302ca0802984c5af0b4619fa983c42b084a17dc85c5305870a05440fe53038ae6054c0ff446f8d120ef4262846f0dfa1ef2980c57302a6080282cc37d20b14bfe1c2816103f94bf6853857e8e6707e4140c7330afd09f6140832f04f938de7ea8e3707aa3fa27f0c3e707ca3902717cfdb1c5e0fcc7f052fb8cde40f297cc3710db14bde24b84f7095d4a9e1bf92a6a4f315b493c52e58ada4b9285ec5db217a18fa974c56d25d14afe1b692be889f154490b844ea5eb07c426452f382ae06f2978c68924e14bbe3dc92eda09e47b2975c56720c94ba609192e4a5cf030484c52e586e207a222ac3712132115436d46c98cde0d8c31a86c91002200c3b4875725314b8e06081e6a39b15848e651478fb61a2c8a352e18ade145c2c952df8cde19c45e152b98aca4ae282bd0570dcd4b76301824aa5b7154c84b52d984520c6c307838f1eb14b5e28292d5a3e62014969c7a92507120c2bd527f86d61ba4872497b86d642b23f0c60f15e10a964bd92830fc20a9493f52d186ce0c9c1c8527fa4fe2cbc922880d1022413c3f38ab50c1e195c3198b29250a27d48f68b2aa4ff1ba4327861d25822ad2937c06d04910a96152926f21ca4b4493f837706f62d4a968c75f10224912967c26d0c6e4b0e057827ea583183c819527f8c9e49fa95dc26d04720a1a93fc61d2066183c93d8ac4a4df1f8492288110ebe1ba41bf926f16ce49ee13692aea4df20443f3880d209e) (ReplayFast.packedGroup 6 0x16dc2dc802081ef03dc055810708d2027468a410798b6095c62740f78a82152429c85451eea016c2348c4c81e701a403380df257a03ac2a485410a7215140e4808b0c3a03cc7ba805b195e33e41ec82a481e7072405580b1054a315406e84691af5037612b83d91a2903466cf82571a3902c66588257199902ae68c82571b1d02a60e89332813b35ec12b8cf080c733b412b8d5e80bf320412b8c6c804f018c04e8d93015630342038d7f083e36cc2f4841d1b460f340e581c9004e1e043c6805f0d4e328c6e786b300ca350417c81a902d1009e031809d1b2602ac606841f1b6610746d180a91ac6009c67e85d1006e0f340e581c70ef2321401d812b035e02c2055c0a91ac6009c67e85d1006e085c1ca8063079a02746c981c101a235fc02a80dd0e0e1c1485590d30f1a0eac1d4855701e613bc20d8db30bd2098c1df82dd045a10bc24b86710f8239e43d680ab095e041c37840f38152358c03183cd01ba1c1c85587050f1a03446bf80791b4610a48bd84b91b9617b46e740dd81a235fc02a80a91ac6009c67e803700c60f3404e8d93010201fc1318db319e603cc6d140d18152358c0138cfd006e018c1e6809d1b26100c2028da31b66098c06e80d1010603ce0cb8cd081a30344642802719fa02746c98063080a36cc13184031b4602a46b185d1006e0f341aa8549039615042a287072156434c1d583a9045a1f2435382a31b9e078c61e80af01c6317c031809d1b26100c6d181c70392124c1e58cd1194607c428289d681bb02746c9804f027903460138cfd013a364c03184051b66098c2018da30152358c2e88037079a06443bc878b0e1e0002013c0a91ac6018c1e6809d1b26009c004803d008e303464280d11afe100c2028da31b661dfc3c5870f01e646ac69240d1804e011c642803d181a010c61e80230152358c03183cd013a364c0e083430a7201540688da3083636cc2e285e901ee04541d583a91b96155c24f84390bc604fc38387050e3a1e3499d84b70f821f3c06e814301e21f346e786610cfe19e415182cb215a044c6a08591015e09942bd8abc828707040138047190a02a46b18063013a364c0688da3083636cc2e28023079a03dc1d5849f0752155c0218c3d087200f460685e9027e1c143c6933b0eea1ee425b80090396072465184c902d606b43548d4081bb009c0238c85007a303400481cb0392037209fc063013a364c0688da3083636cc013803d181a01540238c8500460f340e4808100fe4d7c132817502f2350498f8ca281ef018c04e8d9301a2368c20d8db30bd2009c01e8c0d00aa011c642802300120f340e581c90f021e2c3c6870f267612dc03f80dd82ea05e40b58ca281a3009c01e8c0d00aa011c642802300c60f340c8807f004e018c01e83bb015213bc21485d9181a0374382402780c6009c6d9809d1b26106c6d180f70bb208d41658d410d56034207bc09d1b26018c0138db3083e30342028d7f0152358c20d8da30bb20f346e5917b0f0203763c684b901a345f46e74027813a364c0318027181a10746d180f700c602746c98027181a10746d190f10161009e0548d630c12087c03183cd013a364c0e581c7039a00ac06e8d7f073e100c20480211b464d7c0268073004e328c642818701061c1c855917b01a1037605480790c12018c1dd842901ba4d7c1328d41268a32146e380a91ac641ac2ff80710496469465182df1d5203c40bc879081bb17a40548d630056171403183cd0382037409f8e830e0e1c1423590ab0f1a0eac1d4933b0aae125c3e087e3013a196209fc09d1b2604f60718c5e81bb02746c98c3d027a037462f413d8152358c03183cd013a070402a802b01021c1c382846b21561e3473c933a815302746c980a901d230f2054c09d1b26018c1fd8d7f0826303402a84111b6617a42078da3079a072c2a08545039a02a467e90d70096179409e8c85027e4d7c132806d00e2350462f8ca309ca3a0425d84c11b96129448e413f813a364c0318413181a103c6d1813d190a06440548cfd0bca012c0e681cb21ae00941fd8d7f00aa10446d985e9079a072404187050ca21e3499d805f0d5a12dc6518dcb00e234942e582df1d0206fc0b6413d815233f4025809d1b26018c2078da3082236cc0e581c70d5a034699c8dca815302746c980630826303401280a9190a012404e8d9300c6104c6068025082236cc2078da301a203de3568dca81a302a4642809d1b26018c2088db3081e368c0e581c702620b34058c6b31a8102a604e8d9300c6104c60684111b66098c2e383fb1afe01542f4840f1b460f340e091a10e0a1ab435986a70f1a372c6a08dcf2676017c25b82a90cc63492031c0b1001204fc6b193270152317c03780631afe30341f081431b6502a699380b1013a364c0688ca300ca01cc6068d7f07c20f7c05440d1827e358c0588009013a364c068813d181a00a40128cfd187a179422940d1813a364c06880eb181903461f881350162031c03c8077027e358c068915326bd03461f88d25043204fc6b180b1009a02746c981c10686071c29c81c901d2334461e817f03e2026403e886d138e1c1c38281d503a2075c37880d1190a03dc14282831cfa1dcc36e87fb0d9a29621f8d327027e358c058807500ce35fc60683e107be36cc6d185d70bf2446a09fc1c9264a02746c9813d181a)) (q (ReplayFast.packedGroup 6 0x30145f18bdd17ce2f8460c8395022e128c078809900ae12f438d891d0dd9034600180ab02d2051204ec1cb0a8215140e48071218a0bd485484e302e5018e001809d0073018c01c80dc80c72fd40318c08813b000c95e809d001241ac0d740858006152429c808501a2050c2ef92bd0086012c22d813f0352027604e8c0917e2096c5fa41a982864af400480d1000641ac0d481af83aa30420d4c5df22e5050e0688003020e050c5fa8063224e30220a1c00301a2041c0a1912701b9050e00180d1020e449c01c4107820e2fb45f8825317e903460688009257a021400181a9015601d403681431a06318460041a981a2002495e80030ba6185c2fc838f183a044e68482551a6103de2e9813e81a302140e583430a72073406880f7257a435c98d811303c6190a09fd191027d03de068808501ee187430b84150b5a1e4c0898640827b035c07640f7810a000c05591a9234e1e4c00180ab26b603b407b8045084d03de00182c701ed034600185a30ba6177c8d480ab81a202ac60441138a9214e405f845a81ef355409e80f6810b044c0d481af0836021406882850b4646a2142c1a9035e106c089808501a2123c32085ad235102160d7848f0836044c1a185390bbe021432181d52636078e1c786d883ab351c1328db6835f06a408981af0bbe33cc0ea8ccd04ba09946588cb5049e4c6c66e86a119b107560e482a50c22072415281cd0396435c6af8bfd1b6d06be0d4811319e603448358d02827b0724152813d04c60fb4676413d83920a940688d5f217e0f5409e41a98226002495e932f035233cc0e480d101ee01d4152813d07aa0f846af41a98226002495e841b02d303440a18d02827b35ec1318cf08227000c6798c090226123c09e8bed04ae2fc40a2c0031822050e2ff90ca827b000c2ef80851821044e0018cf318122fac0e480b18c260a9204ec09d0161041e083825f04b23392083cd0d04aa33a207bccaf04c6333206ecd3d04c633a201cc265007103460688d2104aa33e2068c25d04c63392058cd3d04ba3432055cbf104ae2fb2054cd7b07aa357a04ec26504b23482031c26104ca2fb201ccc0904be33e2001c003013a00e40e482a500be3c0c3098db680bf17e48e84003813a018c079800300b6187402f409d80c603cc001809d00b6017c20f84190a9214e4072808b0225018e00180631e06351a04ec06701221e4c8d44063800603cc02d8d3d1a8e039407585d30fae463c20c9110807300e403191271961018e0018cb504a604f202fccf904a6348202dc05b04c2096c672405b99d2095c6864039800632d466682610279000e2a08545039200e40da81a901ba000c110824f269a139c89380950ff235dc1529104800700e40d481b50a821514001805b0ba610349a387fe80b70374001839f104200e40da80b100be018c02d81c9012a03ac15283e307d2363a031c0dd007206a40da85410a7207241da934d0802164c15280df0392184c2878c9f18b607c4444405f81a233d202dc0631a21000e06f80dd0072000c2e9861d01261e4c30b400381ba00e40d481b5035e05d40588003079a024c05483b5257a15242a085390a8a017c64b8c4d19f2016c6368cf519ca03c40f884bb0bd6051202fc5450a82139408380d100be348464c8d1518e217a407881f10976051202fc1c9013a017c12b8063193e128c0f884bb154d02a60e581cd0846435c07b4003807202c40d485410a8a06d427280dd039607340e480a9054a35dc1da90d70006027406883d7015502c6058813d81e632ba06ec089007102a60e48cb11a42345468e83dd054900e601c81cb039203cc06e8c9700ca05ac0b482f905ea03946838ce5184e02a467c80eb1eea04f499886a719e904f625b85490a8214e42a2805b09c60f6403091b122c233b206ec0dd0072019c0328c9904ae327c0038ca481bb04f401c85490a8214e42a280e5015207540f1828505f20bd415484e32362037420e811388b6024408981430c8103760e482a501d602ac06e934b1af50aa601c813d015207540f1828505ea0be407280f303924cc406882a905ba025c15280eb007e02ac1f1806285bb095c61c80d10a92071c2a085390392101c200845b0b2602ac031843f0af228dc5518207136d0aa669086a71a5d0a162a08545193e095c64c824f09da470427341e3839615042a281c902d2327c12b8c99049e462c27641d5839607240b58c9f04ae32647818ca48153072c0e485d322fa02a40b5838f195504f6079803903960724649806502d605a417c82f5195e02a405840f3807a4af2054c61d0a821514206842109c500e6079813d0b5a16940f180eb001200e401d803f0392075404882a50c32037c05483c71aed078e0798039007600f401f80eb0a9214e422d864306860d3c6118caf197631ac662843f19c21b4416d936719b104f60798549007e14e401c80eb08b60e3c09e41d58a8214e41c78596827f174c32040a98a9214e422d81c9054a04fc0bb80a90c3a0752054c177038e072461880a918ad07560e4935303e2258c242895c830f174c72b413f98ea31e41e783e518ee32042e98cee81e703ac95e80df01e6025c0728793022604fa0a1c1cb039a4d4209fc1350a8215141c791a90bde04f488884170802139400190cb0156360c083413d868614e432186410bb61b62089c1cb039a) (ReplayFast.packedGroup 6 0x328c3954d5186ea480a6a3c3031a8308dc1434c0986f245120e6d30502a230240e6428d86362c6a144c28d066a0a2269ed08120ed34c631480ee9a43348483b4d2f86ba156c08881dc9a570a44406880f0ece1dc437d82b905e205f435c452386ee148a692c14105e248dc0fb4d21900a1bfc2064d1d8d162ec268cc6891a2b411c36f4d11871e30f2686c5c7045934261b78c790db9341e8808cb49a070dfc0fb4cfd8c1e118a0fcc37f03f133d6307831508c533c6345908699df068c676ccb5007a0b4a289cced0a2614345e04ced937a14244d74cdd8c1e33748f94ce9889246b493b4ce58c863cf266ec50d0cda3b62668c527099133362ed863e99971f9c32b4cb585a632341194cb18bbe18fa657c5ad0c7d05860b0815b004130f661e83f097af14345eb46618cc23cd433c4cab8f7e1312654c4990a95329611b83008e6f1cdc651c7250339244648889150041327e348840109ee125c09d92569937071c839856b122932666468f6305a51fe61bf87f8992f1fec8f947f9a09a411c3fc4c8d85a6178c16b4c8580e605ba367c36304fe453c367453b852e14ea640c26d0dd931f62ae86330d9d31e616a85df0e2531de1b191f298eb1b241ab4c7190261cec0fa4c6d8e4e3196823843898c309b413c4c5f8ab6317a145c37d0515317e085850d09691c0e381872698b70e0c1014c5982162ff262bc57302ca081262ac6010d2d31469309062989f1a3424b84f502821322626c6030d2d302660483049893384c70382611c2d311660891af06092fb65f68dfb1de2097477f4c3d859a4b9261cc55b02160772602c227180930de8238c3586ea4172618c10b25ed30b62d885b70c9130a61c18390984f0c5418f89a69847004c1244c1d86ca419a3ffc37f0ffe491260ccef905ca3c125d8c689176130561e98e3098230a5c18047e986ca15843f4406b840201ac101428385c20a0a444c8891c3530366a78dc304c2342a604c60300da46a2602c10505a530062fa869697fb0d94833873124b52fe6306865a97eb0dfc20081410ffd2fc65f8825f04b23b9a5f8cdf904a637da5f6cbed04b609647014bed9dea09946fc4be786fa48ba38ac6af1e650b06160835685070dd417282830e2909ae135828a97c73e5c70d825f1ea52f86032816e97bb18a422f4bb9826e0bc248ec009049122de96e918b049201c427448899c22095c7204885853203ec169486d8c9e3d0242dc1ad040120860ab83c109d11ffe82481f68ff30a148c381f68de3089437847e98d9a42240d747cd8a9a41923e4c14f23851e4e31a826d04f51dfe2b083650efe07723c8c51903791e1e336850d23651dfe84490628ef31d5c396476f941a08e44f5471f823e049c010471d82c6080238dd04d21f51c6608e80208e2f08042cd816e8e270b5416b804704651c1631a8b348de30a6401046eda1f60dec94e46c9886210cc139469ba6b23e6a332c0450771198e00d816e8bff10ac8df84228b3f019c124454586720a1a051c0a304e514ee1c283568a4705040fb44c18c664aca25ec36d03d112ee1be909488d70d94904446386f248d20c8c3d30321114e029932c83370f7c0cd443b87b2458221cc37d0dc910de23d930e8827083498b441186361b22089c11317f110361ae91f6805f00bc2914409806a1de2179c0ff05e510161b082dc88030de48ea41af86ca06ba1ffc3eb22f5045601a8114858b0e0c8c64143858a050a09fc5e1027d0fee1b592b887e315b497c43cb88321c5a1e3c0750ff10ed61c1930086631544244858085bb157c98c42a98aaa0d74288820d0afe429c98b428586fe1b8a128c3650ac21ca482781dd2446418a127c5550afd087661b8c350a95086e87981f683eb04e40fb41e38afe43ac37141d589e241b20e6c151070a0c020e0c203054906be2b081de835315ac0f54191805617142f4819101061c1c38290ab0f1a0eac27a933a832317a401585c50a1a14043fb83aa82d30944100414586621f0a0a1c0fd0cc904fe02483b88233176c29d41178b221baa089c3e107da3542083c2a30c8d03760838c09004e037460885fb1832307435087e91829041e01380071821037601390cb1821034665d8ccb07a2330200bc019002d027604c818f22be1d1a04cc5d11771013e85b86cc8047010c95e4003804e000c011804f224e0264083838f022502662e992bd0096010c2f785ad0c824444247861c80c7011c95e404b80964af2027c04f0006174c30b85af0cf21b4460e404f800602142e9917d227a3062011c027010a000c03180d10bbe4af402380432636008c02582310546013c04c8c09180a1ab460a4099813202746408c391b76357c0c884a30b9a3d9c3c3871f2646046204ec25d26aa30a46388d2b1a2245ec0c884a30f0e1c7c08c81d1196102666cf825d1a39013e01380d10bbe08c415180632636021495e804b008e008c0048043044e000c2a08545013a4d6c12784e701ba02640278c5b18b231246328c5126aa045c8bd4099993e326c3538ca8809f013c04c8d9f1ab631f46d4935502f2460499e4099813212f46df8d6d191a17147b38117a162045a04cc1c1038e072404c821b043a22dc42d888506c207d49524099827e323404c8c44827f04fc3538c80827f02643538c388133013c04c84631abe1ab46b440dd8a82151427380232642)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc1a8931d0602431c6e086a5253236f2863c6c10c02431a98ed18b263a0f1a9acccdb0d5e32da9aad133199d4cbe9978d4b0d5a34ea9a9c6531a7d457e36186c1073e457a9a8c6ab1b414d36360934698ab1b0462a534b98060fbc60353478c02136c34a53459ad61ab46ae53439b0e3a063568d7885971b0435f82cb1d014cf636086950d2e12dc16f84d8a67317ec6dc531b879a4c6a999c6891bc94cc634484d989b239826adc6c30d820e7c6ad51998d86151c1aa853f0a6e35bc6a9839f0ccd43668cc90d8a65f1acc3578daaa65b1b0435f8678a64f1afc35085af1a95499e35f811724cd4c9622183a8a6471b0c35f8cb0a61f1b0c89a469f879a1352273c053073e1b0c360821f24a616fc2f19323261e1a7c26d86c10a7e150c34b84e6a6474c8c3608ca11b8235846de81850d3e00ac04184db0e0e368485583fea6471b049918dc11ac21a7c1f584db1b414c8e36083f507da35bc8638d5ca6430f841f68d52a637135490453198d122d6298bcd7307aa307a472c68911c94be63608c00a4474be46ae83e51b1935369118d4d261f1abc6ee52238d52488a97cc3e907de355a97bcd9b25bb1aa469c52b98d5234d2959cd4f0d523792915c4dd21cd48869159220a5634ac41ec83e51aa54ac66ba83d31aad48869108d3aa53b1acc6bc52998bc619e2933c6a90d4e34ea405c40b1015496e2d18694a4a71b0c360821f073a17942df52378d52375a91ac6af1b9948ae35986a71a99488e3508d4aa4431aa46d652099afa35841ea8c0aa37f0dac8df520382564b44098404f891218cc027520186d20792651c10b194630e28fbc50523ab153c2bf4c81819e32028c4c3630c6a013a899c20105493e462b8838304013846032803b23112f8e5f1825904a638427a8c2ad055e3b12012c02500fd39862f89132845703ac0728f751ffe08ac7304ef19dd23bc412a8dfa9c333d447078e2104a638627a8cf9104be09647a84f919eb609547c851cf80ce46a28e1c637157d470628885828e3b0e0c38e4281826e0ddc14051bf8dd21b628dcc56703d946ce2b0857b2146418a698c7d10e52413c0d79357014e34c26b6c2911ad946b632c87e70fa920561368815087146ae27d857e8ddb033c3764b47a41a19cc5a351a586ba0772265c689099546861be81e2832301540c8419b8052066a8c8c3691851104e1ae841286770dd419d518f86f248028c3c35b2531013e2a9804ea30301cc92940a386ae16b4051481fa3022104106881ea3030824105881aa2fb45f44a8820d138d43b6876857e879313741e4495992b208344e7517d8412082c49e517b85aa39f4169516186c2077a27cc4f911fa13c447b44f989f2140c490424d8442093214cc11d053121a642c866d10d142268449276a29301c48a443c980e60f228afc6050b7d45165ba84f116f1199622b8664a27b15442a78af2a25344a457584f115d944a628184f915f538ce86b8e2b1c6638e288dc36f0db9444609181bea20b15b436e50c580da431229dc1c90a75138e1d185bb0b621a5c27150f38e3e07a286bd0d71fba0f547f850e9a1ae38ac719c3d31c65435e1f083ed1f9543462a8854f16d10a6624c8298a18b49bc8d78e54a173056460850b78baa176416a4edd8d1a3b72858c5550aa2153c51950ad8d16288a854c4fb0a0a2a9a7c7c56908b13d3e8f186bc82d3180c86281688ef702fc010429985321dea7a4c5530aaa154451c4e1f8aa615542a78a3e8e33010438c4e0d8e521012704c5dd076119962ee8664937714444dd4281850207da4ddc4fb0a0a26ea624ce0d1c3e382412b82631891387e706826504b63122704ce0904ba3d22706ce0d1c3e094c12f8c489c3f3e3c12a8e1e9c1b3d647a782591c1942462f086788b5f16bc2d18678a1031444282895e835303040d4506d8aa615442a78bcea0cf144435d46638026198a82ec015001204c282ac5bb0b5219fa75bd27d0ea610e216ec0af0c6e0b7272dce5b03a23ada7cdcee922d63bfa668ccd1212d3dee66588109ed30fc493392789b970de41ad8dca9ecf09b41434db3959636cc5724f3586c24ac26b1c5391ac6000a77aca67040e260a773ce231f2609747db4ed3887241fc2604db3838a0a441bc8db304da203439a875d0dce07dc17682869d070a446d9467d8cfa46540f24e818bc619ea04ec02b013939e68d1929f0da939be307831b1eb1395e85282789a4b0a441bb8d248a8b0d742ad91ce85df08e418a854505dd39060e181c513ad371e2b581211b8d38c661a8e1ba3c61aea70bd055051135461368d509c2741f421c4e078d12421a6fcc30f06fa488238ec5730e3937de8d1929f0dad373e05390989b9709b419d4dc78186079a333c6010ccd36fe34490269b77043497b4bb98ee22ee26d9c26d06b61bd25dcc68b05220c445dc4c7186fe31c49174da9a5ca4c5409742aba14a1bd4155827a8e0b1c145ea863716851c1631987049b47178433f4d9f8bbe18f2305c60b0cb5364e34684f50d710bc618882f0856b041415a42b785220ada6c7d3010d31360e3398559021a48aa6bfd091056935ee1af84c09aef34bc844920c9a8f0ce41478d469adb04ec6044d218ac234826b4c6290cad358e314897a9abf044433882b89ab717dc2df4c57892e12b23bcc38518ad0b7693e877905b9355639a90fa9947) (ReplayFast.packedGroup 6 0x17148ca82c926c117162e286b10f12110c6cc86bf18f612a45988909179e18bc33585a08f171b0c6cb91371a36097412d8c0321e234e2387c3a9022e365c361913a8753193c1d4468f88d2317226cc5e508350ea608b82f7032217941d48db90bb2106c6e485c906a63d8c62080310d621e2c38790e11826015403f846918c6471469482591a9239d4644818919ad0ea608b85e50836194c6e442f785ee3584361913b1acd0bde08b8d57032211a46b38c531ede344c12e80df17f5064608b81910bca1b0c35f82f71b3e359217bc1170bca0d4c35f8c8b03220bdc1a981171aae0eec21383a90b46178c26c8d6f0d1e4cf4689468f9ad635848da86af26a513660c882f70fad0ea617b81911ac20ea49af8d6e8753064436186c1043e0ea42df85fb1acd0ea608b81911aae179445084411ec630ba17bc191022e179436186c10d7e087c2ec82f71ade17d42df88a90c66228217bc353032217648b9868b0d1213646894191822e17941cb83530d861b0435f821f032200d417b85c90d1e1764610843d15f2228444f83a90b7e1e042f385f30bea18ac6eb86850ddd308634785d905ee064408b85e5265a1afc615468f85ee064408b85e50d7e1a3c2f18c210ca630ae6cc84a915fe18cc5794c219b2236f421e84a915e51a3e17b85c9032200d408b85e5072e0d4c36186c10d7e087c6108d91087a2be4450889f075218ac2df87810bce19446dc86ef225a17ec6918dc10d1e172a610c2f70ca617a417b85c9022e17941cb83530d861b0435f821f1ec630cc22186b11b2e2be4450889f0f0218ac2df86ef0bf61a146cd42f7822e179436186bf05ee367c6ca42f7822e1794911819105ee10fc57984a92646373217bc191022e179491182f7095211f45794aeb81ca30ea17bcdcd0046310a0c8c1911e96045c2f283bb06a61afc17b8d99185632346198c21084e2baa610cf4b1b321afc6968c211b2934b62ec86c30d7e18f2646c117004632346ca4aeb95d619b45784c8d822e17941dd83530d7e3d8c2ec842719172bc45748639156930ae17b8117185603946194c2b85ee045c2f28191083636547a58d990d7e30862218af90cda2bca358c0312649106e36186bf1b3d0bde0c882f7087a10fc20d80470bb23d8c95e8c3e883710fc21e8f4b2282106c7a580231a8648d46da441b9856310c3578c3a85ef064408b85e515e6450408b85e50d7e2be43368191022e179435f8f4b0d860bdc6de86531b3e373217bcd4b11421b0c360834d06a2087c2ec85bf0bf217d41818d2d1bba0b9456f4191822e179463d82f703222bcc35f8af90596448217bc43d087e321c0118c208323045c2f28c7b03221b0435f8679022e0eec1a986c30d820d1435f8351043e322c16b931b046a004401e85bf084e17cc6444191868a1afc1a885df0bc632346438c8b087a2bcc57c867315a5045e9119321022e13bc9a2811709de4c8417b841b07760d4c0c886b1094239ca275c6ad09d54c8617b811709de106c1dd83531ac2488c6de84a10d632bac075842885ef106c9908d61022e13bc1dd80eb08520d4c35f92231b7a4b7c35884a10d462e0c69f8dc105920bda990c0eb022e13bc1dd86c10a7e150c35686a72446305c6ee825d0fe634b2933c0e703d513ae3598d4a822f13ac933811726421abc69d5321822e499c27591930d5e353a94cc0eb1815499e93386c10d7e4a648c98de09ce703ac60b44eb9ce613ac99091931bc9180e360860326694c8636193270c964c82993c5fb264339cc8c98dda85ef358464181150f021e3499c86c10d2a1a5c25b82f71cc2348a8a0c2c9232939ce27583bb06a61b0429f85431aba36b41658dab264231fc73985a30d2a450434b532187761b042a1853f0fe6347c08a87810f1a398425b87eb1b4d4c6e5788aeb0ce62b42933cdab2447178c99647d7a6be3582275c117244613ac35091930fad13ae2758116a4a700f420e915ca447106c6e18683083e0b2c9594e73808e39ca3ebc2cb1b55045e20d81171b4113ae3419267256512e68c98dd0883f370c3508de088371f5c20d841f0bb24c8c88c86170bea0d4c6b38da71b92375c01585c909721e3c85584eb0812374c7a58c888faf038c2ec87d706a614fc1a691978382335a20fd197083e18728cbc5d9232e305c30e8617083617d460386a31835465e2ec932c86a7465c1a951938b22449635f86ea8bcb151c29b845b004611621a9d1250bca0d4c98d51258bca0d4c1e684d521ab4c845ff83d317f51a7e8928c0307c235d22f2c353079a03ac2f28f650d3e17643eb8d67079e365a34fd2b10d3d17960758353217617642f292b11af91e166be869f9ac20f3c6c84353879a0d4c2a3853706a2150c10f839f0f0a494c34f803d00d24c9c07980eb01ca037c22f80a521aa0084911915d2326040a993cd5b264d494e3c28d5b24a64c9e7b28d60822f1afc08b8dc2a4a71e141f983f50d7e4d1c92993630d521a8499382cb1b3236ac08b8de0a6c714fc1cf821f0a6e1b0c2a383550bca199c35f8dad1b36045c6f253478d8235749af93471add4d7e35486a11a6a0b2c6b5469f8f0a1a7c5fd4785a6be0fb410f878521761b04361839f0b7e17f46094785a6be0fb41e68784a6c31abc69c47858f0a01a49878c12a6bf4d7c6adc21f0bb2356a9afd30f1b714d6e69f86c1069a)) (q (ReplayFast.packedGroup 6 0xe4c0e7801f0022013c1cf839d0926109404a812b08a6129400c84a3106a164c89f8e9d0ade05f40b58ecc8727073c00f8011009e0e7c1ce8493084a0254095842308a612941c984a3106a16c41cf8e9d1e2a064c0be8efb1d9a17bc8b78f231de6172403085f10a021fdc20443939e3e163c79843558b6216a41ce86170bfd0d4e25285610b02114c25287d10faa1ca482783530fce06bc831935706aa17343c0862b102e0e4c335860b0ddd114e25285df0d8a1bac22945df8bbe114c1ce85890b1e32f465d90728bbf0e7478444b98b6216ec34a44a5809e129425c85df073a178c4928cbd1e2632ec2f2c58d0b0e41ca2f1c6c50b5216ec33c839d0cda3c4225cc47b0bbe158425c87d10bc912e623b839d0e5206bc053904f26ae18a407791ed1219129602785df097211dc2f184a5124a15842f287d1209e4d5c1ce8729035e029c31480ef12191796277857e894b11dc252890c8bc712e402783530fa21fbc2f285df09de158462c85e30a3215fc41d45e38cda177c27784770ac20e7c1ce857f0bc624b421386090d121ad22f2c5df08ee146c2528c591061178e62c80951075177e23b839d073e108c2e2c5b10b52185a252c563094913ae27d892089cf144441a44b9887e10f43f443538e52413c60e84a920c5013e47b866d009e23dc36285a90b760e7483188050dfe307433c83531e5d013e02788f7096e1b142d885a90b7619e434a866d0d123d0a027c4ef097223cc1b288fd09ce013c48144e78a2e20b462c88f689b3164467085c48973136423b84b909d6171427389028b8b16442c2858b19c641ca275c47709ce240c2c88ce089cf15842bf91b30fa21ca460e84a911ed12e625c84d98ac20e742528563120634c42bf44b98972240c2c88452897311dc8d9866d11ed12961d0839d2622116c31480a70fd1128e25084a30efd114e1ce8f128857168c2d68640883b0144014818504be020a20dc5710b29102e332813f03d9100e1b186350aa61b321d5c20d23810ea69058d8e86ab172435842f785ee3cac78f83d91e2d0d4e25284a31e210bde17b8f2107ba3c5217bc3ef07ae3c62165c4510bb60ec2164c60f0c1a2bba121c037075508be2b291be83231f4482241179a9e1acc6e141158d5e13ac6d540e19b4a1acc6a140818aea1baa034cf65007b045c6ad821f007a36e41cf86c30d8217f484585be807b0ea408b8d5b073e00f407083530d861b0410f819100d235946da802b087e30fc0218dc90bfa16fc2f18dcd0486349c12e8053045e020438390ab022a1abc64382c91a85090e03481171b9201d4835419181c211dc2f28191083635920c8c1171ab6038423b85e5083a00f40158079022e356c0708477032210ac88187810ca201a41658117007a0bdc69385eb00a6090c16f868b218e3aa217bc117043e457c2f185c48597045c01e80e108ee1794132841b1a860b2c2e24191822e356c01e80e108ee17941a98ae9083636d412e90bf1a4d045e07084770bca045c0c8841b1b01064608b8d53032235f40708477007a01e421385e506a61b0c21e8ae904ba345c89b8d848323045c201403d807a045c6ad86c3097100f60708117007a35f403486531b0100f607084770bca0644229803d0836303a034c0e108ee136201ec117043e0bdc01e80e108ee179491180690d5a106c6e64069873e1b0c2a383550a7e14dc10f8da51b56177c35086671b5900f601e80e108ee17941a9853f069a0d4420591b700d2139c8ae9133231610fc64a8b9919660bb466f44e7807a0d4c29f834d081645748998cd300463092229c19101c211dc2f2841d883636d20c8c39f01c211dc2f283530d861b0410f8191075235846dc843d0bfa16fc2f18dbd083a36842508da108ee14fc29b8ccf0b2615e45e6441d8a7e0d342058f73080f0704667406980d2102c8db809722ba06d418243a98ca603820c8c39f0d861b0410f8c0b182617f42df85e3182e1a843568c1b269a301a070c117032203841d492991ab603ac5ff43a981c2045c1d48d7d0807176430b85f31b090ea60708d5b0752100c69f8259234e348a201cd5b01c2101a1d4c0e11ab635840c883a90806101e1c78dc2880700ac2e48d5b06a634fc8d38d2300a6100c6d084531ee21c1c6de90ab0bc63d2c35884091ec6393a201cd5b06a60d341a8840326b613742708aed230237043488adc81c306442738117080e03845ff8d37083a4a72070c6c301c1101e361870f01c3038489a8c1281c30d4c29f834d080e46ec07091968e1f0b2c08b8bff1b0e3a0420ec3530a7e0d34929841d2266330a273c191022e139c6c281170d86362c3878d370d52424c6c4470f822e0b2c8c9934289cf064427382cb261e374c6ed91930d5a369a273c1910f164c3c201860906a60d341a88d4904ca1c3c867931d0602329c6948add05ce139a3c5d30f1b4e1acc6a4470f8c0248da1d4c11707524c8c6c044b9a27636121d4cd5b07524c8c6da43a9a64612e41d445c59b9a1a849a68ea889734c8c25c43a99b4a1ab49118dcc85ef35942ef935f2331064608b8d751ab636440c881171aea356c6c8839f0d86151c1aa853f0a6e087c2f1866705964bda0c8cd990d421ab46cd934d1b19045e08b83a9032230cc02182332116365a0c8c1170bca064417b83a90e1e36443c58d99083636542f4839706a6) (ReplayFast.packedGroup 6 0x218c2d885b70d6213bc08289250222237c19388d10c96085428c8095125a06dc21c84970d1204d492b42158b5216c41ce89030c2a0e9c3068fde81a3034449c803510c6070c08288bf06c2085433588de842b22fc1b58011064e01fc468837d04da085431486d105b20b5c113828f254908561d0839d1f1e03a484d40d1806a218c0828365124a044446f832711a2249436285a90b7619e48f982d91006089c3ab8793117d01fe1b3832725a20d1c65a40358b5216c42db810500320e741b49201124a4b940f480a7127215342b5863d09ae00d487288e9117e229486188d104da08e436784a91f3100d608292e506d207a42b584d70a6214dc64d89392402029c492803512060e9c24384490f3e200c93b88be806b0414972836903d215ac26b85b70b5218f449c8925039e16ec0ba839f073a0f3433c80d10cda3fe47f18035012a391402a821500fe1d0438546b1834a240c2d885a9073e0e7404a8617085119ae08889248ccf02540df46499fb6110c73344eb852e0c8416b44e7852e0c841c0830089c711ec22744a18c1e419a1a7c925021620ea1a1c90d021620c217bc37d21d9090e121907306860bdc1a78ce08747206c42f813910810d3e1ce8d71038e072400f80110256323c254888310b2081c41a434386861b641ce8d71038e072407a8daf0942220c4948859124a082402742f7848641cc1a1834b05ee0d3c0d98390869f0d0c1a7832705ad0bde121907306861b641ce8d7105ee323c25489290cde236217bc1c7003e0044098424386a20d1403484e304860e8c27380691a160e746b982f71921139e0348d0b073e362c1a6839d0362069c0d993171a9e338c15791330a3219221d1c2db03660b52121c6bf0b6216ec12183a30d2a3794336868912610e8e12184e309ce0d140348351003e00441ce8d730952324409782d50b6216ec33683a306421a5a1d1c6bf068a01a41a882d51a160e7c1d184ed1bca107c8b784211a66307c12a88a889cf007c008839d1ae612a4648812b0d7e13ac336890684870e746b985cd00d20d141a8801f0022139c46c82db05aa04ac33384eb096e0e746b980691a160e7c6c585b10746090c3c0878d1cc234cc3018f5509d9199e2d885bb12421a5499946498b6216ec34a933311b513ae1cf8d8b073a35cc1a283cf262e499c6ce44e780d2342c00f801105460acc0978c9089c70e746b980f51b62128449284e71b6203d4492839f0746138c275462b87420e8c6ef8de10a95182e5f88ef089cb1f44827920c89c713940ac84e28bff43ac2bd45f1819e3a4a01ec03d12621a2479f40f58b8a03d22efc5650d7e0e841d185de8837106c15245eba01a3fdc2348e8e8bcb11f480645df8392179207ac0f50b32124c2cc81a50bbd03d60d2839f073a1ba407a8563092244fc21185ea81eb1ba407a81a50b6e16a41cf85bb073a18f42f88423120e23cc319867911ee19b47de902b0d6640722f8c6e923d617c22f9c6330c6a22ca2f8c1a5092617ae48382a5007903d607a81a50926177e07182c5119222b443e82a5190112961c18f60834b177c0d283cd094a128c2f541a5894a0f8c1f483d1034a0f341cf84a301d63fa22f5c39f073a17ac7e683ef1f9117ae1ee83d71fa917962b8854a8bc7207c44645df81d60692252c1a5073e0e7425285df1f963fc407583e51fcd177e07585df1fa60f4c7fe45df87b20f3c7ee458fa33e12b20d2c39d073e06942528581a1ae0f7c1fa83eb1f9913661e883dd1c59135e48a83558c6624e20d2c39d073e0f342d885a9034a43a430a8e3885ef12a415988d8834b16a42d883cd073e0bdc1e881a485ef16a42d883cd073a38ac1cf8e2707ba185471642ed87d238d20d2c3e90c2a38d2068c03d0d8a1baa01ec04f0d8a16dc2d48581007a158c2b3863d10aa18cc23e8f22807b013c36282f70b02136406885b10b52007c00c80110b760e741aa85e50a3614541a88345007a19e434a8cdb19be21a40f4812f05aa0c8486181a511ca32cc1768c9486ab1604362804f05ee03442c9856f06a9034606885b70b6221442b3858f09ae1924792458f8b6e16c41cf86491e35135e06883a10746163c26b854a8b1f15c42c744d98b6e16c426c458f90fa11a482545898ac64c422c0c6c5009e0bdc2db85b109ae160426cc6491e81135e2db85b10c92335a17bc1c70b5216ec434867919b103461cf839d09ae136417b80d119820f3c1c944d9873e330c1e984a5199d0bde26c83a10746160417b85870b1a152a17bc39f094a0bda2c0c3a1074616242c7854a89b3135c1cf8f1d09b20f441c98f3089af177c1cf839d197a3c4c7838cbb07ae1794785404f89ae0e741cf8f07009e16042528f0d07c237f40758f0889af013c2c084a509ae0f4c1ea8e0301d63c8226bc04f0b0212941cf8f151e320fb40758dfe8973135c25c4581809e16042e4c39f073a172478383d91e1917261e783e51e311606252804e89b30e7c1ce8f13079e3c72252c3cd094716c42d4861488a70fb460a4409a11210121a9c323217105f62b0923b26ad013e1a9817d124a114c25286c5009e2ff449285a90b7612a433c8f26809f0d4c0be892508a6013c1b285610386007c00c8011003a123c488842f09821fec40286ff183a127c3e0417d894a05f41c9c4d9198a331c2f28f2882fb129402784931e3e))) (q (q (ReplayFast.packedGroup 6 0x3ac2d4823308ee16dc2d8863f0486312470c8619091e17ca054c019003e004400e824d009e03ac2d4823308ee03d42d886170152225444b824309760dac31486370db62282054c01f0b7631240558325064e0a840544243912a22a444b86350975037601e8494809f037402783930b6216a41cf839d01ca185c2134215842a083421c884c842b10e441340d986c24bf40ef404f81ba0e4c06c88ad042a029c01e803507420e7494288510aaa0d8402781df120e1cb47c787570c5249f44644215842a036406e803d006a30b4152848320024a14428820d105a0ed427c421581b222b406e839309de029c01e8035250a21442aa8361042a077c39487d1007a15fc01a4215807a00d461685b10b760a94106882d076a120c34a88fd0d12404a06cc0d9094608543eb40d981ba0e4c06c9285034a16c42d480110c32457410a824287270e841ce845b103603ba121c5c9007a00d461681d9108a18448044215807a11fc01a4113841a30e206ec03d006a044c45281130b6216a430d85b70b52190406e8113200e0e7c7f5839d1fae0f4c2d4801f0032004400e824d04661a6c44e40dd8746044c31485f3072600442d482331eea090c06e8389007a00d400c8011034a1f5c2e4809722ba037c10a81fd0c2221121d1c1130945090e08982430fae0e4e456863711e5090e1ce8fd504863dd425c88b308860e8a121c5a9002208ca089c5a90022044c12182331ee9090e2db85a90c82044c12180dd0b8a044c6168393201112e613b83a381ca398a1c9c393073e0e742e28427022630b41c78faf04c2225413b80e51cc90e4e1ce85b70b52190408985c5200e0e7c0138243084603d41c9900f0da641cc1c78fad0d5212e47544243822600f4375824287271abc1c78fac81bb00441ce801d24f24044062864901ba399a121c5b70b521904437416b8c6e12ea089c03d090600d207ac6bf007a1bac6168dda81bb09dc459403d985a16dc2d480f5007a1ba42c685870b2218fc2c485f3004e3724839403d807a15942d48c2d0ac616dc32285f3207502a61c3838b102d00f6054856f007a217c2d885bb0d2a210201ec03d045e0dac1c0839106424152054c597007a0fec31485df0d7e03d423b858520e60e4c07a849319e60a94075839f073a037408980a8807b03d401e85850bc6090a01ecc2d1076236446885b70b6216a400f8019002216ec00e85970ade15c434a803d02d6236c31e80c50be639b475f8ee103a20e8a46dc5b70b5218fc2c4483b985a03d42d885a90b76145c28d86950cf2185412185850ae200f441d82a491b3234407a85b70b6216a400f80110b7618fc46c85170d2a480c1a5834d070241cc42f85851d5216242f948d991a2007c008812a91a345a42db85a9250a19041fd85f301d2036c616839f0bd5231623e84ba908330b481f462ba0fe49da121c2430c5520ee1ce8841107606d444148bf91ee141c41648a588f611fc479489f86f243ba446c3632569220e441888d206e1a947dc488d8d421abc7e348839f8a41043549034903716dc2d4881b0c8121f631b885490df40442f9c5f3118a18dc48d4869912a228422788a8908b2114104886e90c746b42c1485f8d16239242cc37f21d921061cf839d1fb63fbc1e9900a90773f84717481fa1aa482216ec36105b9127624e8774903715a431f47418aaa1d022e4c5c9073e0e747848f1507a63c8240bc5b7003a3b423fbc5550a9e21623ebc39f073a1f5c71b83d30fd30f8471447d7873e0e747e484531fd11e2e3cf87d48d630f3435847819c1a1f423a0c20d0afa429c209470f86420e420cec109033908561b4856d25d2415410a86dc8bc716a42dd867889af11f48f84035806a1bac26b403589ae00d4431909901ca0e3c18488a489af00d443185e3006a218c1b485b70b5206a431e84d70b6216a445286170c1e40b2385c1a90e151bbe2ad86cf8ce241ba358c5250349178e93c82158b6e16a49428640825311f48f740358bc60e3c1c588d1042a237c1ae81cf038600d42db85b10b52007c00881288cd7183c7db45e38b52085446f8011117e08d42d485b1114a185c1aac2291cdd04a632688a5046a22fc114826d1d560cec09490e511d10d3e63287fa842b229449281cf006a16c400f801900220d3c41d812b0a1a0d5419088e92186234411c8eaf0a3e16c400c90c3006a3a642f183830ae6080433582151d650d561a7883b063e00d42d8801906aa23a486186ef1d590d561b38011052e32d21a7c3670b62006419391a9069e0a5c1c08c1119de0c221a7c0190b6246a446883270b7623a411c8697062a1a2c7ca43098b6216a400c80112352185c1198c48806b00d41a7803510761b3c08286b1097a14dc2988c9b25ca24e4492866d0ad616ec2d48679006a20ec0c485b706aa19141848e448d6316a42dd86b10a6214dc2b6856b193624e449286790cda16dc2d483550c8a3cea184c105006a20ec492810d11be0db418489150b6e16a497281e501ce03643228355127224942d4839f0b7619e43368e91201e11a47fc46b1820a00d441d8925021a1ac2385c64124f107b61b881ec8ddf08e4468434f869e218a367c8df021a2492358c4bd11bd13ae1b384ea8cd7007c00c82f9230911262b592e285b3130431988030f3e112210ac68b11d10346344907d050900d60688915006a) (ReplayFast.packedGroup 6 0x744575419b869a333c29f91330402328403e80eb1b2201a467d8d3f068a14dc1a882171ac2091c6d08593037615e473e82d51b7a0abc0cd8a84848f01f40758ccf0a7e0d341009133042e36440348cfb1a7e0d141a881b105a6320c15682471afa037c347424789de328403c8d3f069a0d441dd91b707f23704182879505ce411c9228a7a842f32846c8806919f634fc1a2834d06a20e941f180751b4246dc0d88dc1060a0b4c64182e7055a29ec0cdc1f101be31720c3c6351525045e23f8ef513f9041e36086bf2121026e9a583f307ea363203ec38f002d01d6958878480bf1a7c6c88c0b07b635f2026c1070459005e2c48ddb00ea362c00b8db10d8214fc2a1805f1a661fcc00b804d1b61017e02680691a16095c1ee83d6802f01d46c58117183e005c1ec805e802f005c04d86031a6601f403a843c822f005c04d86031a6601f403a8d8b07c20fba04dc07d00ea362c29f85431bca026c60f83e1022e32b427684c315d9045e03a8d8b0136307c1f08de500fa045c699818705be4cc20c3c0751b160f840348d0b005217a42e3818726621a340cd933b222644320cdc609083e0f840348d0b005217a42e38397042e1afc346868726761e3c86987dd045a18bc15190bd1ba1061e35f868b1741045e03a8d8b002e0bd41f0868b15b9026e03a8d8b01be03ac2c3407d80ea362c00b80691a1614fc1a6825704c634cc60f80df00ce06d407580971b3a338c101931f07b244ca03ad30f1bb5017e0758d9c809b1a9c6f24017802e353c02692f91bca1a942208de0809b353c35f8dc30d5e4acc3308de0802f013403a8d8b078e005c6e181172566136c6d84017809a088403a8d8b22be181400b8d4f00d2342c02f8c1f04be00a41a683510baa175c6f08d730b9e1d1c3c483ff1b62438c1e4830480eb004402682210d861b0403a8dc30bf211642df40759a9e01a4685805f183e097c01483e10b8e01d4656841d0e0e434c0c3822c80eb013417f92b2809b0b7c6a780691a16017c60f825f00520d341a88d3306060c042708d8b0b961d2c3a690d30e1a173c0cd8de11b62061c26f822d0136171c6e140179a9e01a4685805f183e097c014834d06a2013416f807d002e34cc180816700e6362c2e5874b21a6173c6f0809b030e34346e14017809a353c0348d0b00be307c12f86c30d8214fc1a6806d00ea01c412382051b16005c22c8dc307c2070456283a3149d11666a780691a16017c60f825f068a0d442ea85d7216e378498b82af15a101f61a68351060601c4182404d9a9e01a4685805f183e097c29f8543009a01d40388d8b195a01f46f284ed05ce130c571407d8d823132026c04d1bca1b0c8498dda809b34cc0268d4f00d2342c02f8c1f04be00a4043874b21a6173c6f0807d00e6362c22c83ca80fb353c0348d0b00be307c12f80291a660134043874d0e1a32b40c2807c88b31d2498b44418d821afc2ea8678830f01a468586bf05460abc3238de080bf03ac6a78069030e017c6068dc3256611042c68d32888311043598db0888346dc21ecd8b07df376c1ebc5fb2679017e00881871a9e01a468586c30d820d1435f835100be34cc129889b079637942fa85bf0baa42dc98d8de087970d341a886830606443a02fc0e500be11020c3cd9d1a9e01a46858547069a14dc1a8858d1a66094c1f783cb1ae60f8c1e78db11b16455c8db8187195a0c146f28dd108b20b9c21e8ade879736742c683ef1a9e01a46858d3304a6151c29b83cb0b5236c41eb8d8b030e039422f45a98bae353c0348d0b068a0d341a8916d22ca46c484782d31ea232b41828de505ce2b3a1f7cdc307b20fbc6c58db1236e4aca2c6cf031bb5162630e8dc28b0f36742348c66888337446ce80691a16151c29b845f188e110413b8b288afb4b7c90c8b8684fb08a413e44f9802202e43bd44b9802202f48de417782ee3b246fd81791d3505de74b8ded02ee37ca251c6651b461b7223fc47f139208344a9447f8412082c49f43a38872412487d43a18d12120c126439da4ea4b921a1c7b10f390af62788689049b153c10ac57b1a2a1f3a0d2c66d0ab24942097c48b01eb17fc21c40dd8a6e14fc2cb40c590b630a2054c38101b9013e19090dc807b0df487740358bfe1f6a00cc10503b90046054803d006a006400880c51092013c23b884d042a12ec408887d0fce123c32d860d10a1031600880a9007a00d42aa820d104a013c23b80c50fa21e6c358882d091e20c431b92a8818b02a401e8035041a20d40278477251900762bd90eb21f1004601e80a9009e004424780c5003a1ac447b40c5807a02a4358882c803b00f401a80190fee013c23b80110152123c00e857d0fa21ca43588851115a007e1b08c38803b13bc0d288be80230064008801d018a16dc2d48641015203d400f8011025630b41ce8e531e1e3a8c221834310a903d66168f3881bb0c8472a4019809e00640749098803300f401a81c70152013c23b80f50b6e16c42d4801f0032004400e928501d603a406e82330c2e09cc1269201266e04bc277886918920e1c15e439f86fe07d21c9c88904aa098c7d042f385e60d5a184d0eb25190a861b0824386fa2052055d09709f6485a054c04f08ee0e841ce80eb01d202a41c780ab0612225444b84bb0c5218dc84d88a0815702a41c78019003e004400e824d009e)) (q (ReplayFast.packedGroup 6 0x6ee2b8805901aa07fa0d1c0cf0e65066e30b8c4882d331943e7411586d2159c8a8811503d1058e33884ae82c313f4127412d88ca1dd440686de822b3e4404e82c4820f15c48c680110401038639b81f68167124c2cc409381260234010409d813e0104008409b8406026619e81ea810f158c248859680fb011433283b90bc21b72008c01120a501d6008871c80db0044879406780221bc2030c0110e31017e008871e80bb00440b0405980221f22026c01102c500fe008812c805f00442df402180220082016c4691fe500a601680f10165005e00b807d005e00a402c804d232600fc915803f069a0d4418090c700ba041c02f8d9b07ca35ba02fc05f07ca4b7202fc1072571017601f834d06a20c048638d4c807f0d4434f860900ea459401f834d22ba0c046a686c10d2e168c88e404d80c2017c03e802f00b2013429f834d06a232cc65b820300ce293c409837f0e7607dc09a805c80cf01f40178059009a018402f853f069a32cc65b820307960a14527406180be01f40178059009a00a427786bf15e2018457785530afe1f3c8238cb3196e0f2c36f406180fa00bc02c804d018e017c014853f069a32cc65b83cb23fa337c52783a90402137c290405f80fa00bc02c804d0052005c892834d0a7e44cc1528069068a1afc1a8805f034e0ea416986471a99017e29f834d038225ac06f864f182606546a4405980b2005c03e802f005201a436083450a7e0d3435f835100be0b548c985af0cf2176c033806d03820182033c53f21860184152906126161482030ccc70ca6334a02fc07d005e016435f86470a7e0d349ac82a500d605a46a64059802e01f40178029217e182402c91930d3d01661a6835100ce00cc8d880eb00e9014e24b80378ab22d1a019d1af060a0922014c029005e01f401986c10a7e150c3f99220806742fc014c02f00fa01a41a28351009a00cc01b809b00a60164014806117de301c60b83e917f6178473e82cb1cf60b4c5f28c0f00be2f7a030c0690a8e0d1429f853706a2150c1fa83ed19ee36ac6ae85e11cfa0b2c73d82d318fe369410e805f855a09dc55940599a760fd45fb405397e60fd468f402980d20d441a2866905aa01341a6802917de301c15783dd00c22ffc270830117d20b8c567402980d20d441a2866905aa01341fa83e119ee35e401480870b9e017c3a184e10ca239c464e4037802e1afc375802f00fa01a4019804d006e1afc57886c3068a14fc29b83510b261244574863301c218f48a185db05aa04540294037805e01f40348037009b01a4026809919d50136034826104b6339a01bc34506a20b4c56881bb009900ce017807d00d20d1435f8351013a00cc70882d30c8d00ce0cd809900d21b0c35f81a31a76347c64e8e710e9642ac869803318fe39f46ae8037199a369402c822a83471acc0d1806906a20d1416981bb8d7e191a0d1c53f069a39f469a83e9226632da0cdc06919d61acc67b409d80fa4cbc017409984c2095c68740879a760abc6d5405f86a20d341818d3b1a3e017c6d64083810618d43198b1481072e3c31b8b1c80c3306c0348bef17ee0d341a88bf30606017e1299328805f187401740538d7e352c98d8d3b1a6a0fac5fb404d80d201346758d05056231ba026d123055e0acc639403b8ba618fa017c01100d233ec03e8d3f002e1b0c360834d06a200ec605825f005200bc6918053009a017c0308dc106060b9404388990e96434c2e78dbd010616fc2fe8db881071afc573806919f600a42e085db221a18d46da40618d820d341a884e10c020c0434b405d86023932026c07d1a7e005c01d802f1a4601a467d8c0b04be0f2c6e086c3212636e2017c53f069a00bc9aa8c0b005e017c0268d6107ce0fac0308d90809b08848af8d3f19420614028806919f600a412f85e11b7a1d142e7402f9a7e00bc27083c709ba4d446e0402f80e208840348cfb181600a469f825f0d7e35f402a805f005e05d4041870721a6173c6de805d1ac21744026405d80d21b041a286bf06a239f42f082d30cf500be69f805f18160174017405f9afa302c1ef805f00c3464c6d0405d80d20d141a8806100ba39f416a90da80bb01a467d8d3f068a0d44169805c80c301a467d8d3f068a221407d805da692320a017c011181635f402a806919f6097c29f834d1ac2207c04e8c8301f600bc61d80410042333c04f81c0805f01a467d825f00ba00bc0718d90805f00bc3c18e8480bb14fc1a68406807701f429f834d0336017401d80df0e2203ac85f803f00ea101a01dc06919f634fc691825322b6003401d803f1906358404c87430ca21e340d18be10376370404380610d5635f44058da0837712dc27084df1afa36841e88e60834734fc0348cfb1a46094c1a6835105be0c0c2e584e11af901760cd806919f601f469f8345069a0d4465081a305460b541698e7d0076358438885d1006e0c04691825300ba08b43a18651010e1f2c6e08c551af9068e650819b00d233ec03e8d3f0a8e14fc1a6853706a2068c15782ad1b7a320c73e803b1ac21c441808d2305c603ac06f80e51b2231741028ccf1876116c0f8843f1515068e0cd807d03463c0c6dc41a3994234fc1a683510602348c17189970302333a0cdc07d01d636440348cfb1a7e0d1429f853706a2333c0cd81a303560b4c64181e91b42164c15685791432) (ReplayFast.packedGroup 6 0x16fa2fdc39507360e642ae87c10f3218cc22645f9838a0e6c1cc88530aba16e227cc49309f207141cd83990b2615342b387c10eea17cc3fd880d09820d9421c884a8be7242c429836507360e642ac85e98f82325a2f1c5632181175e35182848b7f030448545b78b6e15bc49785bf019e234a2dfd24d10221bf41cb839908e907de7b681f68a7314e42df892f0ade16de27c89270b6e175a2efc4f90165175e0e2839b073216e22e8d1df0dc916fe29c85be8b9f15842ae88528b7f16f424981c507360e642df84e10a9a158c2b387771216215c40285cb8c664d5a2dfc1c5097116f60e284b9123d05f6319817c8b731ddc40992448b6f15342ab90c1123116ae2d584188b6707141e8c39b072e0e643ba83d089f313bc28a851b09f214e441b44b98ab212e229cc39b072e1a242d584c489f3145429c87af09f213bc25a85aba142203c92644f989de0e541cd891f09f224bc2c3c66d0ab212aa27cc4f90aae156c2a1c90f25ce217229cc51509de1ee429c84b5123e155c2ad890f250a217229cc5150f7213bc0e2839b073212d448f84b9125e1f6427cc4ef072a0e6c256810502164b9442e44b9872a0e6c1cc866d23ba1f1225ac39b072e04e426343d18f720f42258c367226111462588527096910761cc839b0ee9106629383d18d1213121dbc65b210a49121a0c21f068202921c5c11b043d0bfe2b8805d04010bf62288e0885cb391c7e082591f490a061408e1d04aa3d5a140c25304b2382a12bcf4d04be3e32110d2e7085649e204ec09d0442251408889aa844304240868a2a813b284c4cc810b1705000e001809c8377000c0dd40938006024a083c003020d04560018114843f000c25c41e7800613e2008c003002101d6001807480db000c03640618006018202fc00300bd0176001805c80b3000c02c404d8006013201fc003007d00be001802e8043000c01041a984160a020cdc2fd0db1065e0f281e7067a14c4100405b8d1a1362013c0c720b1003e1b681a8800716e42d9864d004e000c2df80270b7216cc32685ab1126016c31f8543114d000e01385b90b6619342d5805b0c7e40ec0018587114d000e2d585b900b618fc07280eb004e16cc11085bd05fe003c22f853d0b2e000c1c3838107060b940cb869707a1000e075800f004e016c17f80e50b5616e431f845f0a7a165c2a3800301be088410f907b04060e2c0cb8f051dde094c77c400f8b5616e402d863f01ca03ac17f80ef01be009c00785310ac60edc20c825718b6065a001c5ab0b7218fc29c8002804f16e42d9864d0b560e3c1c6838900b616dc31f8027033603ac072841d000641ea20ec5ab0b7218fc11085470b961072013c8a7112618d40138dc920f5066e2d585b30442087c0cd40038a92000c2e5c45f05fd172631a84830aa64142173c0cf051709b414542e397c63e5c7af82551c49095e110821f1dde3cdc12b8ef8832f065c17188c110e218cc10488b1250a211a171c19705ce18d44478209250a0b8a2e3c2531f4117167dc8f9704ae3d7a2e0cf9d1efe095471d45bf8442087c7d38f8b04aa39222ddc36324ee18e49034393872622247a9825d1f0916de29b853920f516c634584d88b5f154c90b920c8b53479c926458d8626484a2c4c3632295107620e8d2704a6350a2c3c6351125150e31a903a89db15a436e44e18a2a455226dc689245e140470d44d98c9e3cfa08cc6d10231130e31c8ce8891b154c33787f1212d11be1b8910488cb0c9434c409983fe07f42988098805700ac86c400187ce000222cc00d001205ba0b0c413214e0582229c095037911061be8f3482c308340b0443f82221bba21ec3df09b10f961f28452883f0c446b6404f8702013a20ec06919fd0aae1ad82aa880f0c4c695437580d61c5a177c37505dd0cce1998d4687f313fc23743f586b63542036c36d00d90bce1ba92ba85e30d8c3c942cb86fa415a112c71b0f9d088e249851b227d0636249851b0b31016e17883890b660bc42d5818d0c2e0dac35f85b90442088c112821f06ae0e3c325805b1b6d06361b586bf0b7216cc1118225031a0b2c1ab864b19a90b2e1c482f0831b0bc43748389031a0b2c17942f1831a0dac35f85b90b56088c11283f507f20d5c29c854119c2358c4bd864110d6210c04382f087f30fe42dc85b30c9616ac30b92c087ff08e47d343f98b7216cc32583810b7a0fcc44c43f58b7216ac38543f38d2e47a20c6c1c90d7e06321f7cf391e4a194c79943ed819e11f474443e984aa39fa1f1c60f07bb3dec92243d984da1ff483443d781d61662157c491055d0f4660c8f4685cb0b9445543cb8a2a16621e4c2911b050f1e288930c86a304d4263434da09e4b6a1a2c50d19450c1628391d483db15b40f643038522090a17fc2e7118218cc45840d984120362179c84310d60bc610488a285cf18d431b891685cb18d44754197926a18d445d418d87060dac83d418b831637a20b8c171031a065c0cc8dec82e305c470e818b1bdd05c60b881891d690abe2b19108855b3bbc78282ad055d0b8e4328635108d0abe157877e85af12342cc42cb838e1afc1b8907a85670a4417842b188fa4872127c4d91c4d091e1c1857100d63e4416281c90d7e0dac1fd86e90722460c17941bb802600240dd422d852e0c8c16b422b8ab21dd210ec4470a5a12b210bc571010d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c36f41d78b0e070c2598397120a224427f85ab07a1074e10381f4834f161c3448343038605147c8813503ee13342b090a1101e0fe40d3824717ce234a0d3c56107063e441ca83a909b2075c0e981a7124e242c7288eb908ae0fea1fcc54d058a031c2b884b307360e6489f868708ee0fe44824587828a247a23cc491227d0d0e0a281c30abe247c259839b07320f440fb877509fe04d44068f9105b3493443d41f787360e643dd84cc82fb1864466414589660e541cb817d028a0b6421a81f71f224c2c26e84df0686238c45a868b015e3f4476a8e5e868705f40a282d90abe11e20fbc14502fa145c27781f70ba20d0c08585868ba3051416c855f038605f428b839b073220cc44082070f821c9c20288b483ef051416c855f038605f428b839b073217444198881040e0dfc3e081f70e4e04dc8d28c1d03ba238c46b892706b20e0419086e9072117460a282d90abe05f42778395073612b42e887ac8b0f181441e43438b0e0b642b78565068611dc2cb45d1828a0b642af85cf83860fde1cd83f685b305140e1817d0a2e13bc2b7839507360e6416c8087121620bc2ad810b0c950fde1cc87c085b312cc2c388f507ee0b6444043f782fa161c25988f509de0b1406383f68b0f05140be86e90c0211e60e184ef07360e6430287d90b0d0516259814508f213e6240884e88f311e40a2847702fa13bc2b78567022a4a142cb887f12161ba40e284b9123111e60a2847702fa13bc2b784b308f2159c8b481f30b2e029c08286e909f2121c47a44f9872a0e6c1cc8557095a1ecc3cf844d0c6617f223cc145096611e4427414582fa13bc25985cf028a215c427834309f21ecc3cb85d0828b45a405384b3086a0da40be867b072a175c2c886e90c863f5c0a285fa8baf45a42b3856f01d2165a2e8c395072e18ba2e7c17d09de12cc1ca83970b9e1ecc3cb85d1250a18bc47845d18b9e1ecc3cb817d09de12cc1ca83970c5e213a2e7c17d09de15bc2e7885310ae13e437480868b9f173c942890a8b9f159c0f9810502fa13bc1ca839b095a11442ac8669045e164e942891889f313e443343438aae05f4277839507360e641fd822f0c5219a41a145878ab605f428b84ef072a0e6c25684ab021619a4117883c89f30e541cd858685b30e5c1cc84810bad07061ca839b07321574308417d82fa159c08a856f0b261a1c23b84f90bf2177a0bec64909f210d42b7839507360e642e7817d038218cc22287990ba21f020e0c1c10ade1a1c30682d90a12249a0bec56f0d0e192427c84b3109e05f4482464988fa13e201fc36b0c7600fa27cc56f2496070425988f10c1a0b6425988f10a12242a16cc395072e19220e0c56f09f207042b3859303e60454343810505b2246443f81c50a72242a16cd169014e11dc34b814587320e542ae84470f3e0e6c0a282d88d2f04542fc88908d1f142430241c18ade13e40e046878aca1ba42ca46118c6639da0e0c5cf0ba212cc0e045cf8a9a173c2ca45d183860cdc308885283830e5c1cc841d0ba21e941b9847508da031c24081c08b9f1ba42e788670abe246227cc56f249511c61cd839709f10fde1cb839909020fdc23887a30f290fde1ca83970c1a12041fb467b8de63b548dc467989fe17ca30cc39b07321862328c39507364834339911e8c9b107477542df8f461eb202dc2df00b517861d88e090bc21b52325c7d9095919267858f2b22a63c5a322c6290cd211ba1a1c445068612aa317c60d07ed18461cb839908fa47ec37245fd896624142438395073211142fdc637118517461cd83990ba105f61ca839902f9016e34c805a8be70e6c1cb8689195648ba2dbc7750b6d12ce2fe84b30bf60b1406385710c2213bc2f1862f06ca17ca317c3990c8918462598571058a031c7c881350bf617f41cc86110a2a178c317864591a6246431fc37d0c7b11f48fa462f8bfa12cc2fd8f91026a18442fe8365096615c428a85e30bf617ce30081cf03860e6c1cc87c10be61fec26046118c02070c1cd83990c22181430c88ca8c230e6c1cb83990c2118062b0855b124d13e620e87b9098d12ce2fe84f90c0222442b083950736220433691ed0c0a2004277850d0f6220742598095020a04440df832710ed180627c84930bfa0e541cd83970aca1ba411784e10b3219a4443868909de146c2628881103a1ee43d78c5e8bfb13e4300862f112220fc97281050dd213e4249839507360e5c2cc83cb07e213bc443866911021a242fe84508c5f04542fd88668c0313e41ca83990c0220fc2b3909d250a21cc053887f0aba180e93b863910061e7c2264601872a0e6c08a884b0c061564300866d0956186e63287ac8c33477c21c4611925e1eec26546058ac20e541cd91ed0cda447a301c11510ad180627a850d10ba0ed440c45fd898a1edc3d645fb8dd20dac2b283831f2215c41c88595035a145412345df872a0e5c1cc88910aba18cc222907508d913e627c86e90bbd13361cd83970d1213322fcc397073211f42ebd1fb248912d60e2839b073213dc11584b48b7f0e6c1cb8691099907de0e2839b073207da2dbc80d245d12d63dc84b48a730e541cd83990ab219b484644f98a7216dc27c81c507360e6494285b90ac2156442b44f989f214c42b781c507360e642df85f90ac21f043ba87fb101a175c83145bfa13a029c2fd890f09ea) (ReplayFast.packedGroup 6 0x111c259809e800707dc2288155073a0fdc0aa8451000612640e98245103a22042a78395073647dc98684f70fa221e4082810d0f5e21dc255866909d50916942849903a6106c12241d3872a0e6c1cc9099014e074c0e2820b250a20bc2a884f883a74264053839507324a1443f85510912074a001c3f702aa11441cc883d0006082c44884a526164a1406388ed123201161bc847b23e9000e2288155000622442c983f7107a05542a8845680070e541cb8573070601142528201020a249c00182d9213e32e466483fd197d0fde0aa845103ee0e541cd84c707ee24bc9729099020a029c48f854f095a1ecc3cf87c70a850fde2798523020a0e541cd8399038a0b64493928521320fdc48580a709f1148e1ca839b07324b941da81f3240222442a6856b014e071448c84f98f821e643e344c783ee11440aa84f9098e153c27b8245020a4b941da8890898f11440fb815509f2249c26384991101131e2288155098e091227bc395073613da27cc395073624bc9728105123e13de2a7858f23a90e764978543123e11ec1ce44f3872a113444892e525ce0414440807d10fe0b646ac839d090a1464152444d82a64c049818347067a11340cb81e983d202f4299810306a11136090811b06a1111622288ce82ab051422881f702aa24aa16fd2c7119d05560a284f7126e22f40aa888b0ae612941c180c7040205740a28923070601ac1cb8399043e4804082847505be027a0aac145072a0e6c1cc81c5250a244c0aa86390f821e6422680a7252e13ca27bd2e5020a051424c888b038a4a14279c145072a0e6c1cc89230836192a263d285083512d61cd83990ab21f6404fc3950736156425640458ae60e541cb84a50706480404f820100ea011478584dd1e0d12ce0539296848b0e6c1cc81c504890ff61fe86f2893315cc252838321324b94238c0030401115e1cd8399038a082c1224455872e0e6423640b58932057408f80b4873b15441ca8399073a373c223439d872a0e6c3ce87b1073911460a2886108a2153c42b445183ee21741cd839908a220fc0e285b888a30e5c1cc85730706080c063884b088b10e43d3847482ab05142a9855d1225052e0a58155043d106e0a283f71246155c489409986a2026220cc39507320fe6439860310fd0fde2a7855112150f460e283f68773235c6bd890a827f07ac19e835103fa026c0a7813f00b10d4606a835087534c140eb835181a600821a1c5590ca10b661ca839b0732153c32541d781aa4bfa0e9c57b0f16111a0e0c68905b104fe29e834080fb0dc42b6807d03da012409f83b90bba11ba0d3c54f072a0e6c9008105095a467c2bd4145834e0e541cd81450382070c2ad83f70f5a074c0eb84f308e20d0c25684ab026a1a4408281110cd23e4443c84eb10ed075e20e87b9034e12cc43d8f91026a11c42df84f711c2482c41541d3828a069c0e0855b0386107439a83f70e4e0ea425981ef06fe074c0eb82a51056148c69788e1253623520ebc1c1028a069c2ad81c309e60f420e0c1450752069c25983f90382075c42784f30b66085c41f41d7a50a07061fc81450752075c0d384b30832106c0e088f110a613cc2b3811508ae21fc25a882e83830fe40a281a709660e541cd81c1038a11143cc879d0f6e1ec41a88567022a07cc43d810509e612b21a8c1a709660e6c1cb884f107e13cc1a88f90888b075c1ca83990c6611120e0c1d70381106e1ca83991232219c8b48115014e224422381c507ee1e6220cc1450752075c0d384b3072a0e6c1cc856507f618a4704841909de13cc20d88f1197239da20cc22f0cd20fec31481a7072a0e6c1cb839909561eb43d987b707ee1e7c26381c5088a04d47c8887e87f3051420c81d7072e0e641fc87bd0dfa11b220cc1a70ab2155c1d484b309de13cc2cc8905109e115447843f9828a0e5c20c4145834e05141fc885d08a2155c2ac890f25ce24ba228c145022a221c0e29169014e075c1ca839b07321f0c3cf84470182243a1fcc1d7034e0e5c1cc81c30ab610743d2846c8753069c0a284b30dd20ea422883f911f511461d486e9034e12cc228884f10ce13cc2ac858688a3069c2ad85aa8753045422883a9034e051425988fb110e14242de4451834e0ea42ac85aa87531ba40a284b3075224ba0ebc1a7028a12cc0eb855b0ab211443748867125e04541d44451834e075c2ac855b0aae11444338919099b03048b4445183ae069c2ad84b309f208bc334847703ae15342cc84ef034e155c0a28395072e07cc08284510f5a1edc9738419121d075e26686e9034e051425985d111f624bc284868f0b7a075a2e8c1a70b5713d42c3c3d1066e17ca266c477028a12cc2cc84ef090223ec26685970ae216cc43d44cd8966166427781a70aca159c4828605109d115e0d3839507360e5c0f98369020a439425687ad0f6e0fdc26281c50d2221e21fcc85d0d1e24ba1a1c39b072e19320d3c145123e069c25988f5068622021d4c90511220d0e1bf8678834f069c0a28f91022a04d442e84cd2142203c5f3884a85b30c7435c41d790ba045444341a78966161c0d382d90686075a16cc1c307360e642b083d10eea13fc40682d88687069c2c38689028a12cc1cd8397045e19a41a1927f0d32136415284ff098a1edc3f6860d0d690d0e0fb84ff0a0220aa0fbc68907360e5c26281f5a142)) (q (ReplayFast.packedGroup 6 0x11f41e0415386fa054a0c9c379228d00fe2b4803e82e305c40c9404186ba0102140c31f050101a616780688b7f13c48ea44b1870212c217fc38505fd016e25b805a849b13c412645bd820a32d22dcc3a3131916ce28882f6893b144487643d3a472127488a43499282172c4ca412786de19dc36b40b58982026e86482b081330924624404d8ae602d404c80bd016e0d4402681fe813315cc05a8127013201341a8809a824f0db409381e482af144401a409b84060d240ab809a846b3fb480483d31fb1010e11a8047008607b2022d26f008916ae1c0870e8b43001475245258aa21492022c779184601122c9c3ad084d150e6788ac2853f0e0414f40458ef224740224281862e0c7456742578a860a0412b425b8b8a164c12d82611ea5164e2e38f848b1f06146f541939dfa37ac6fd81931c01072e0e590cc8b0f154c2a889b88a870a0470a4539890600f2292c4890079089611290448a471c8c88045098fb62eba27cd30b140513de2928f1e89d313a469744f3a1464112274c7290fa247da263c1cb195104c602481308973189c89b41679d4e11ba0afc16702be0082160c66d095d01a603482c087cb38dc1f287e91f91055e29a80a4829b055c0a644b58a9e154454f44b38a322082251c68b05dd11c624590f688af183c9474455890616ba228c50508a105360a6802088a312242a8866d0c66485c88a4449a67e4a32223c6710b190efe1bd80cf02a5024e28c802101264bca15cc2b90f1e0efa222c47b06130c2421c43c986220f22214c439083b12242ff441b9c2e10e20a1c143207211bc2d3926881fb006c07e8ed088331fe43e7440d93762f5c4e043fd8a1219c435e43f98a0a2ce21fbc54f0aa22f2a1e8c5550aa228d21e0c6370cb10ee62d391c6873b41a459c439b8a36178a1ccc3ad01dd091e8a787de8007091c00143978d162c8a1caca0b144608e44f443438d164c6216fc36300ad0b66319863516650a7e360829e8007000c2d042b980061f72123c0030ded091621c8b0c845719a496241199ffe046480142058ac210320fcc3630b9107de827922483d308a4777838f1dd10516190814483bf14343368ed923d906be063813503b1064614b81cc80e349bc124807103b105f606782ca82ab02a48a4804e804f009c982415388f647e20a3c0cf21f6416c15840c989162fe2062c57107060dac3748247018a1a1a02bd1f3214647da014c05701921ca4827800306ca158460e81df098200a20a2c367052e094404640f19a0603c40fc413f8f020cc2087c555268103c6001866f00ae348483b877f100a03c408786ff028e06bc7768720811b1cd440682851a061a0c09a80a8800702340018555027e0e6c1cc9313032104fe09f8383027e000c0468555038605140a9930102f9054e0a2808d07360e640019313101a1f6c09f820d10524c2c41b4145800602342aa84fb0b0d04fe001808d04120e6c1cc9313101a10e443a408d828a023449140c384da08a472b880c8177029c5ee408d8006051404688390216156c1ca839b01761eb428684ac8177173c001408d828a000c2ad81c307360e642d5892b076a222c3bb881305bd0106084831d20e1000e0a28041027e222c0f4893710c2000c491850d09ea20e449592e525d20234082811b11ba030c338841b02a5023602081450006248c284890109ea24ac2868839027e222c1bf81e9126e2184277909925ca4ba4082811b11ba19c40a9841b0176023445e83c1037a0d6c274830d0d061b8c406876702aa0ae4349829111cd05560a280411246237433880030a12240443083710ada13bc1ca8397094610a47e781550cfd054e1ca839b07a2410a09fc041028a000c491850d09ea20e449581530ae604fa0f4c041028a000c0f488390a1a248a0f4c041028a218400184ef07360e6449184f512560ed444581c50a7208ac082880d03e61f6c14285330a6248c447341d3870615cc23884a4827f07fc0a283970732031c22240458ae6013410240418082000c2828856808301140018041124e153c28384f1107a24bc2268891038a10743d2859308f61152020c00309de15b4020813f213a07cc282850f250a0e2c47a807d0112069e0ab83c1085213a42fa81550c2d030e0ab80c2811b0234061d099017702ec0618020832f087c84c41558baa174c23740418a220102022c003008a04fe27d815481831124060856b1b8e046c09f41558a0a247a022c0030a0a01142a9800309de0e6c1cc850f11ea0ed444081c50f821fec04a909711ae0c9c888404580061444022409f818e01ae1369058808b000c020c5051065000e0fb845102aa000c0e98045008201ac4118041089201ac271882e80d701ac04f855307320e6c0e287c10f9e15ec224847b0972242a04fc4490aa6027c0f280a70831027e1b6887706862202035c15326024c0c0cb8347067a07a2020c1050aa60e6c1cc9285008207143e084b50ff620cc09183b8808b074c2a984570083154c1ca8399250a010490080a7017a01aa020d2850aa60e541cc8045014e0104035c0b700ea0fe2022c105250a4274298804510fe242c1c184a5013e01ac069805e808b4274022888108f6069a022c531020a0e649858383094a01ac06380d300be027c02288e2813f0d0c04f861b118d074e942890f123e154c1ca839908f615ec3e8879b0f5e) (ReplayFast.packedGroup 6 0x10bc6e285e88b6f270c4b289bf085e07141bf85b68443193c8eb822f1e9645a41fd82a70bb61ba411091db0bbe30f4125861701d2036c0728c4912d20fb44a8470b86fe4934385880d127e413c2e546d38aba0dfc926870b101a25fc3d786d28cab11dc24986550c1a26a226bd2770aba135a160c497058117a624b85e88e1718ac91747078d16269237bc985255a2592378c7af087d1a3e91788090d1d1bbe65282868dbb492493b46d5815e04a2369c66d20dd16de2ab85b68d870df4359c42f08fa1aca07ec6bf038e4b946d48ea701f91ace06791f4894720443af880f0ee2128a358c55f06c202bc93e87590efa04a2354c983132626dc352c637118917ee23e85fa8d3f4c2c062469d8d12260234dc689132112f6344894a86db0db425e811f043e07aa2dbc4970b6d1a4e98589888d1b429485943d187a21a344db86930d3612640b389c100b6269a34dc94d0cb2260a34bc35d231d196631b86588d271a344b189b7130618dc921468f89ea315a32cc55f0cb11a3633c83d08cf70e1c88383288cf31ba4436424f9c661604127463f86fa4a4a1e8c63f07a21baa32cc0af080a1cb43cf81288c7f0f444db89c50c6633921e8c3d10c7e25f431a83630cb2251c8b480a71d6e263232cc98d088225b231fc3d10c6618fc8b48115014e19441b192770ff6200c823875724fa49144aa46518c6615744a98975258e203482786c70cda25fa31fc63f127e49dc3fd90470872250231fc5cb08121fec823843912e918f64bc823912cd18e61b28ed28c5f10bc31e452992aa0b1406382b087a326e41e88643130a13dc4ca82dd1e72253c84591691ec60e3c88c80e50d0225ca250c42f0c7d0f464dc864309ee3cf21cfd24520fe172a13ec6350806453c13e43338d060cca09dc03d06620e7c1e884fd007a43e440790a10c5e149c2a792ab02762e8a1fbc6490dbd0f462418ba507ee055a1cfc39f07a213f41c1868909061b7c10a880f102214a429390a10dfa13242398135018e07f21e8c39f0c7200f419883d1041a28d40b3c56d2132075c05b85df054e0284036816687a30cc401e839f0aea0f440eb851109410f461e885110afe1f3c823843916d50e7e328803d073e082c528831f0c1e136c214c37d14e10e7e01e8659101e204c37d873b073e294418f84288cb310e46388a708ca300f41988aa10a220fdc10588588c9b19242004639807a0cc431c8bd309fa41b45b7864b890603d231cc03d0c7213f42a9864b08722c241b1863509064142325c5530c934b4c409463986620b645b58483097518be27e861b8906007210dc3770d1a086a19cc40102760ce230cc0db2131180e30c8b0c8bfb2f9c52443398d22495a122c5fd0fa907b61ad8319045209f413d80a7067207b201ec551091200f427e8602807b0cc4122803c8c3349dc5bc42458912193c2a88575081a147c2bd90230f9e1bac8239099048a029c15a44bf88f60af2250c51f1e621bac84c92e50bbe02dc13982a700be059a214c689094100f601e84fd066f154430c413f885e1b7c372846d097e0cdc3ba403d866200f41988428807b1544244803d141604fc586461988f6180e2bd87cf208e1e8c36f86e5085e180a20ec41d17cd180620086008c2310045f38a02885308342a88a0b0a2210a2302d3150d3a4b92301c46d066e12fc3e0460197ce29b221bc689234103c683b87fb209a03c215ac6370912154421b87990f36411c3e887e50dbe15ec353865483db0ad40f645fd8fce489a2fcc767214a0aac8c3444f8f521d821e9c361015e0f2631b84890be61d6493e433186620f4c227898d041a082c5038a71093201349858b6f16922d541e48b68889f0f4c22784a5018e17e421c88110ebe0a2c4be45f98662083422784a5018e4c2c1be83d30bf2126450f848323ea14a40ab45f986620834227930b07a615d42fc804d0dd60ca48c845f99e92287c2418156889f113c1e9895d255a25f22e7c0cf20b1113e1e983310416110e241843910221f9c83c8a5087a7173c24483d326161294063844f08862622227c4a5018e4c2c244855105621bf440887d50fb615ec2838b5688870de48fc43d38662173c2218955041225041e99099014e25d431b924523c210da1e9c4430b9e26544aa898f0c6607142448551085e4914406879b209e0f4a221c3310b9e12242a8820d0416272c2279099014e296c31b84370f361f44221857a889f173c198820b091229e452d844f0a0e29ca2e7c5cf0bf117ee136837b085e49922fcc551091210e440987a90af60efc84045f38aa248522efd2e50d7e0da40e383810962072c6d445dd891205aa2ebc209129d038609b831701c117561be8e828ba7429c00f416582ca02a2198c3310ba6263424191c10f9e411c92287db14e24c2c5aa45d38a7215542a984390746204c3d484830b0614444dc895d0932251a2e8c5110a0a25fa2e7c4a5018e054a2e3c5110b8d13de319863713091256319863714d10cc61988551092a122401e85110a1e262a24ac3310aea125423d857509ed067618e819c888714444aa433188f60cc2207c37d12a90cc62e785d10662144432780e91e5a218c729840f08863c3a2e8c5c50b9d0cc62a885d10f9e0cc22e8d04708724d044aa45cf8c9e3c922e4c5110a1e14144d545c78a0a263a2e2c0e309490f062458a94859f))) (q (q (ReplayFast.packedGroup 6 0x7a41c1821104ce17a42528573008a031c100864f026a08cc77b82e90ede1f6c40688110e521d7c00f828b16e50ba65128ae5175a0d8418f8344846701ac4c9421183d204c41c1836f0d7e14ec98582970642059c0eb8391047a193c28f82110ad21b24119817102b631120b8c1e708be1184075912f02e108ce28f89c1137a13d479642118c9e1aa4359831f1e0104c60f48211076a0e0c2f4930502a24184192861901c6037c06d81b70a6214f438381cd08b60a740984211846615a40f4864f042217a425280d5018e0dac06f832925120924305806b159508469858211133e0ace5a78b9315b20df413fc31f04d3183c26d421184223d041c7870312e108ce35481e9070608cc13383710bd21a2c1bc85730dc2080440781350ee20acc32f4267893217a2119c6a903d2059c32f864f04230c74780838f1e8107a6134823304ce07a453b92e913ae0b745518a5707de0c9c53b837d04da4ba44eb83611c820dbc1c0829721ca0ccc554823d0e4e156c0ee8211020a0564328423384ce07a4193823325d20fac2b4837f1c8219541b0827f1a1219a431c8cf515960ba4572427f851e0a6c1218b5b1596183c18a868b1dfe300426c4233864e0dbc9748381052e439411e827f09da19a433b808d0ff21ca43f6840502b20d4c32a917300660d8400480890dde08cc3404405880a08442ad840e84230d8414b81dd22c20414053821119da06fc7b2851d091e03ba202c9eb147a2904307868909ea1ad213fc297064e09fc04683610e5210145e6855b0ffe077409a81050ca333b40db45e98d32347426c426783d217a453b8a8514ae183c114831b0e060c94548823904ce30dc3a745e98e1a0dac2f48569250a1c2c186838f0db2194431c866919f91c2e1bf870b06c21c3c5bf82e9169d1c3e3818db28bd307a42f4838f07e20faa386c1e9064a17a2377c1c515960dfc13692c704861ffc408828f026a1d7c377470b94321c0c4f545e98bd21c0c32847078cbe1acc381c2290636183c7cd427f8da61aca0f4c1e904d3299c1d18b0e83d307a453b837d12c609a413f89d68667411c3ad877306661b821f7c271152109fe3818aa884d307a41348a7707de2a4461a84a314ad09a60f4896314ee2a1418e8269154615a494289d7150a0dac52b9289045209fc322c64f1f1509fe1c7864484d30d6c136863705ba275c84c80a704fe42943f282690cad07a60f48707269e18e2383c37f01ce269c4c99285129a0d84174c26d038a30d43ff824310220ba490247038e06007a1b8c371174d1b5618e8b7e83d307a41f786d5011a1ca432a801f081d1b561bf899304da1ffc37281351022139c3af8d408da710bc51b43ef86420a5c35f81c70ada12c484c8d0903b60a9c07480a10cee16b430b83ee83d30dac369856903d21b648d185e90c9e194426bc2291f1507a60f484d70bd20e3c328865506321912369c1e907d5197e5c68b4f05ba28620f4d2850d52010c6408b4f15960c740f4432d865a1db21f5c3eb0cbd1ace56589eb05ba2bda322c1090452191474d45e98bd22a1232fcaa319022db232cc095091e03b22cbc43f247e165a134c60f14ad01e603c82688cab3204506465199022b2a322d1951dd1103e6408b7283db07b4114840e8c7332045ad45e999022d3a26bcc811325103e32282ba87d7103c26b437187d62892021c3710ada4a1c02145cd812a1e42243c68923ca2f9a185d1a9061508ae24381b6815b1d9c97292e908de04141158b8c800718c431680ad000516a60a581b6885f18dc1f1426f94ae09bc56c42b1941a2894138c4a3186909be1c28190847b1b4463c40f9818e18ba018c47d085e18cc2ae81c506f60ac48e487a50f560cbc13782710f36413c3ba873d0ec604a491c8c7d03f60a2401885cd0cbe03e411d8003847a000a2cbc35d1abd157e98490de8a5303a47ba44f78112008226bca0d0bf627f2261c0cf0561121e08e812500410fc62b6906524f23dac1f8440f8cb2051c58743eb964a0b745ad41f783ee20321e8c37f081d0d26337835f0b510b9e34492ef24e108862b286e90b2d039e11086a901ce045416285e9018e157c16280c70bd207bc17340e784421aa4073895d12fa0d244dc9245101a413c31a83630d9a15644d943498ade15941fd86e9131a18a42cb92c7210a1952073c6a904420f4431c84f70c86193c29484d7069245a42438651014e039c23b84930b22130c72182a507d6406a31cc56f0aca0fec37486870c9e10ac2cb851526560a943069032890f159c8b484e11daa0a942438fd7074e12ec4c745e98ade159437485c50b2d14a64c289650bf62652173c2e70a520cac317452989823b4c3fd87a30a510d261a48965127618e44aa434986fe4914406904f0d660d222dbc6890e0d135e27b903a84431aa41108115058a031406384d70abf25f44a3898d07b226e226bc2e709ae26044c8894b07b30df41ec44d7a1f2204437e82b085cf12844ca42218d5208844be895d248a20443af82e71319088611085b709ee157c4a98965127602bc26b455f89ee157c4c089c306c64ada2afc4f7249a1c2c406894f130a1e6c2af86d48b6f0fec11786e90856176c32085b50d2a193c81f86890d3a1a6c2fd89608443475c08282210c8616dc2ae84f70bd2260444689608bd3157434486d31d52254c4af87eb06c6) (ReplayFast.packedGroup 6 0x3e0c67c9259097212c201cc29707020c9c11380f924b244dc7818627007212c207ccfb72052097c13b8e3f01ca39aa056c37d05462af41378afd04da4b1c82c880f102207c4850875f25e20a1c580823706a501e60518079064a049c1b58079071e37dc0568b4f159608a432240ad86d601e41c78df701460c9432780ad076a03e413a869904da0d6c1148d011f120cec5d840f98d322b645728b010d16378c1fa40ad815a09d4136835b0452340419d80f8815b0df405640f995220dec136828d019e1b6c8a6868d0eb902b61368a5715b2047c0e280cf06b63dda03cc079024e02b45a78acb01f2183c11480fc815b01e4093826d06fa193c051836b015a0e0c1da86991a3a10e482c8dd51f822044063875f03b2080c143814f029214c40cb928906e23e241b0825305062b92056c079024e09b40568e4106e20d849568a8515220cec52b40ad80f2049c05680a2824f2c3c1658abc823f2b641488ae480f3028c1b5864f00f22c6c5878abd0636183c21c8fb701fa204430e87e7012a41e432b8e2308fa18a412a8b3509da45e47c9407980f22d3c08f8aca80f3028c1b5838104da009c0a180790ad24a242e781268287028c1368027015b4b9c02182ab015a049e0a18126815b183c96383dd101a18a431b80ac82872a1418d8a56824f2a1452b82290c1e0faa03cc26d06fa3904093836106661d3c3a887e303d22e3457b82290c1e41e482c827908ee031c05380ed063601e2093c36f13ad047e114860f063603f63278fb722d63d7207ccb4f06262d6a051c0f901fa047c0a180a30ad20e0c0e4836b0d7e049c1c7897b0db218ec15f8357230609cc252866303b1049e2b4864f07060dac1c88127184e0ac43078219059608461b0821084332d6c3ed8463102219a43f38d69223508463078fb70c3a0f346a2826d06fa059c7dd84ed0c6218b433b85ed0c2e45cc7e085e70bee3e4c34486851f56086411d82b882cf18a411e8657051e1bd43f24127957a25c45658ae504da0c5c34582111f81028e0a180fd0c9e03e40b3830301ee0e3c1c181c906d61afc4bd86d7024e14c415f86170146080a181c38f25820aae55e8acb0d4a2bda0b3c64f02ce18241558c2701ee3eec167c2b30c6e2c3c165c27116490ace5b68271174d0aae5728af708fa33c20b3c64f0706059c2528045018e037c1558c271dcd0aae56584a115ed050e07e864f01f20e0c1b586bf052e14ec9858321009e147c1c88143047a059c2b486c90556123c22f41678c9e1aa40f68abd059e2b2a08fc0fd0c9e03e42b692e709324b9484c816706da047c03e851f01aa07640398be1028608ce074842482870b2430e8513202d0426084897081fb04c407e81430466258c4c989a712e2128c9634233821208cc1388406828703e46888131213203940748619250a1aa42b680f906da03f43278143022e309c0398e871f5e11a47d542339522081c5124117822e06540c08df4822f388c0bf8ed681fb03e41b581310642013c07e8983022e2af484c85df03b7076c0f640fd86d603e4098804f064203f4942864f046607b408442aba50a0c8414b8381017e3264683812b09ce005401940fd86d603e4098804f06420a5c1c08391047a1aa407e90990c32177c07481db028607b618f866a8287295c56583ed15ed03f60a181090c6e0c7c3078fb4809f0c8414b90b70c2e45cc2fa804e81f303e4942813103da260c58d8b0f01fa045a108c2cb07de1a620f6c1ed056603e42b4836b2512193c94283290556101425280c701b608445a78ad904eb09c45bf421184220c4436a421186b635147ae8e5d045209d45658f7915c907b609880f9250a07b472082b3060639041088a7713ae2a44136869686070d6c4c98303134d0ace07c92850ad20dac098928909b64c2c155c64f080a0acc1b5831d081e0c745658b0113d609b41be84390a02070c40684870cd20aac31484ec880b267c4b8840504520e3c7c544dba50a136c0f6c1ed133d136e942864f0466042418e840f84523e2c1c78f5c8467258c4c980cf0465101e506820714ed10164b882290c1e0c6c1f5cf5922ee3d72108c20706fe49145128bb9101d07b654282071431050e5518207146d042652b820713d503e635481ed01f22c6c58780fd957a0df41088df9164903e60f686a9080a03f407c8b4f141a2d6c5b68acb021202bc1f540f9880a03e45c68a37174e2bdc0e18dca81f30df416780f9094903f60f6838303920dac35f92e52132050c1ab82a701fa11ba202d30b059e2db45658b770c1e11f470342cf86fa10e440887e7059e2bdc13f8bd087df031c25241ed83da299c5428a7715460d6c136863714ae08a413d90a50fca497a0f6c1ed166a1b0c58743eb8c6e1d521b8ca0d13d628646e58a2483db04c4354820703da0dbe36989ea83db4b9484c8105014e491440688110fce1d9c852836f169e2b2c1ad831d03d90dbe1b78b8d15b218dc92f436f8ece42941ad831d03da49f431b8af6868b42943f2865685d3101c371428d96b617ec5d3423f8c5209b482c80c7097608fc75b42678baa20343ed41e986c24b3a098c1e902620e0c13383b50bd20c9432781911e020a3455e4267826207a44c18383161e193c1be8211164a17a455e804504723bda108d30b167e09fc55e413183d204c41c18211076a0c9c0c885e88423)) (q (ReplayFast.packedGroup 6 0x18628880610aaa06a42bf81330ba62d5a030d34f140500f694289cb0aaa14442bf87d10e5229cc94289cb0aaa044c195849c804f009c01e8061076a2d343448483049a2d2a030c19700c20ed419381bf0aaa055c0b2c4fb0c35055e327869915922d641a183151f8100f60138165130e00f40138165130e4a14500855509060eac3e79047004e0594241898702ae43e45a2930b169905960b283310276263434d8483044e0a1a0b2c20312d2120c307908719e21a0c34d81651311080e00781bf0a2208342aa864f0aea080c0998ab126160c8418f851f1f65080e106864f0aea1444101851f1e59080e288820d0aaa4c2c2bf87d10e52007c9868b56837f2774241860f210e33c4341868914060594505403d807a2d220a7c9ef05be2822099c3c7160d009e1328133029e0ed4130843910221d7c1be826d047e009c129414f826609941da8439101a2044827875f0fce120c14a855501ea053c27d8b18829f13bc1c1828b097609d4063862906d615a40ec820312f613b40a4814f0a7a079c230845f0cb239f41c780eb037d0a56942907913bd09d61da9069172a13c45c8426582660994942813b1336120c0b5897684cb0a84132829504ea27c214ac555052909d621c88110ebe203c850894309fa120c145868904e90a8625280c708722044409875f09060a2c10c851112ed09964ce8265142d0a56241828c852713ec20e42878aa2085213ac0f5018e149c92e81d883ab16941394133826608ac09a864f032e01c419383b500c20df434c82750d121b8c407881121421f9c0ea828708ae2b82143c37d0dc620443af829303863f047d282e104720a8455c42758d320df432786e510221d7c3f38275050e3f047d2829508ae2b8a14ac1c305c208e41508aba850f070c1be86e510261ea4408875f072e0d841368243050e0bac11d8baa84570c9c0ec80d301aa037c115429393f20bcc4f34275852a27ea137c5550386125c278824d025a131210cc7a90f421cbc2bd413384ea0a4c099893d02e310e440887e708ad04ce09d829307060d9c2ba81330ad210e4408875f0fce086414580c7094a0764101853d04de0a5c19081d702b634241c886d10a3e05c2137c43910221d7c3f382190516031c252837d052a115c27e843910261ea42ba89e1222e0ce4293826e8433115c4ed413387060d9c2ba86eb0c9e0e4419082190b8a04ca14ac3951ecd0a4e942813b009a15d414990990a3e26ec327848301d24002149c04d250a161c4dd864a851b13ec2ff8be685070c5c92a41d383a60cc213dc6991b7d074e2b581f303a607aa13ac5550872204c3d4848304df15ec4dd85d1013f027c252426b8a8e31d2132c20d0aaa16ca00ec47b09f60072130cb19162a13ec19b425f89f610da129cb7d05e62b4a11fc637254508ee241928c84631a641a184d8844f144427d899084331a6432782110c9e1a64856903e84231a2481f41ff89f6141451d4197870a0a5c19181cc8323123c06a835103ce0e62030d065257e02f405b806082e719a42434143a356498c3e7413d8d2210043df81d4823f19bc35c87ed0fde1edc8278cd0819b0dec91640cb86d219f2001c02d023e4a140018b97163628645a7844115b1000e016811f250a000c4fe8b431c262c3a001c35b027a24cc5228b7b1606070c136822906fa10e482c8243101a204406580cd052a0a4c852875f04f631840018f66827b04f40a18167869e41a20a1c9eb045210e43a982f0827b2b2c506822908d641a419a92608263033c14481fb046e0c1a08fc02d023e2af45818ad915ee2b2c1ad8ed2823f00b408f8b4316362cd4587835f1da5047e01686430e0a047c0988b97171a2d3c1b1863f24ed04c601687050c8608a43758f86823f08c4845811e824f3e1c1c78f5a823f45ac23391672052390c12e8fa2801b003400481728207040c08f825f04c238f208fce2104c63ed2081cf5b1f020994707400b8016002409e409180164d72045c0910116008207ec0fb225d03e6937859f01d902b626c8e9f0d4e3a82051c8110ebe203c3b882ee80f31fd41fe406180b214cc298820103fe0d1c06a835100c2040a01cc75f06fa4aba016c36b0072049c0168acb16b60c5434583790c1e1b8440788110df61f9c90d86570cd218a427682ce805b09b401c80a300f20c9c1be92e906d602b415881c306c203f432780f90c3a0254247823f0db613b410886770bda185c8b982e50bee1aac68e851920b200b480040f98ad2183c136836b0d7e4b046db838902ce03e427682431f0619dc1478f651ec60d5c364846081fb183c15982cf068a07a2056c26d0072028c03c832706fa4ba457289eb0d1630d40e18361101a203c40890a50dea1bec3af81e9051e0a2c1438af7018e0a0c2b48afd1a1219a435b8d9305922c0432c8299017e02e40494039815a2b2c03c80a3064e183c1c0819114ee2c3c1b590e5052e08f402786bf00720edc1ee80fd08ee18dc7b28b6d09da050c07740ad81460dac03c8131064e0e040c8804f0d7e0df4056811f14ce183c96388110ebe193c6db80cf04d612c208fc131014601e4193864f04da0e041b590e5015a0a5c11e8191009e1afc3078039205236dc07e863709623d9408f86c909da426c0a1c2d11931047e5518bcd258e416440781f121424bc476f815917a103f614b8381064e) (ReplayFast.packedGroup 6 0x152413542538f9e411c5f38056849f1554151801904be015a123c3790c5d019e044806719d908ee2a9854f1679089627d83f8840714144fc41258a0a04920f4c50515c106fe2828a52805712a4015417b8a9e28820b9c633025105562aa8551128d048e719824f0b0210f417640bf82f6163a051c2a3017d01fe00c803d004e02fc25b89bb0aea147c03f86eb015209ea03fc0a3024601fc104894904124934408875f101e428497881f1051624fa03fc4b7137615d428f812306f6028c942807f02da1a640aa89a3047e25e20aac1411db9048e051812306fa48bc40987a909f624ec2aa92828247028c1be922f10261ea440790a10d1213ec25b857521324b9428f895f020a153c24b868f24a24a3426283a50cd211dc1dd83cf08de0a9415384230bbe001c34c9020814704ec1b384fd0aea028c1c0829706420e443758569250a45f4684831f02e5028e105813b041a4a144e7837d245e1a24051917c80ff1afc1908297038e15b4258909925ca3424050807f02a902fe00c84b70aea147c4dd864f1e5902a61b385aa80ff16b48ba404b8a9e097a00cc04b007a009c00c80a90416082405f812300fe27ec0fc8a42824702a41058209017e4ba495689fa817f26044a592850bf626d200cc03d0a4a009c01e804b0152048c1938367017e2ccc00c8bd30aa6091c0df80a7257e28d200ccb33064e0d9c9748019146902fe94280bf040627ea05fc32706ce02fc00cc3610aaa071421c82430ffe203414781350e5200643284123804e00f402580a902460a1a0dfc36104da0dec0e290690ff6200c40287730eae1bfc14782f1180a0772091c0bf0aaa15d420682f6817f4a1464089fa815302a455085dd14c902a694289d5015208344b08a6506ce4a144ea836104da0c9c2aa81c32152090c21c828f20b2203440980c70e521ea42bd848b1532196405380bf0b7a0782054d28513aa155485482f6809700f4013804b015206fc21a8331064e048c104848903d20c244fc41e986f608fa0f1c4890c1e0aca0dfc5dd088a298a05cc75703d102a602585250079012e01e804b017202a410481bf03c64b1c40987a9047628ca0f1c327024506fe22e8209255a094c4fc41258a1e2caa091c29902464afc05b80bd043e053404481b68173012c01e802701520cc494292c710221d7c1bd80cf229a11fa054c2250095024e51089f3037e2872025c03d004e078c155844308ba0c9c1b3857500961bac96890e5068e0dcc2ba86eb0c9e0a547e1809318a22a4c18a8a5881273f0c33482d50e26176435790328097117413a856900960a94287812e80970c9c14c80a9091e146404a8125037a024c0ac88b7017210cc32c845f08b6031c025806b04ad0ace37c840284af0a1412b8a468563023c27b4295852a2722155c2ab0872204c3d491f7153d0aae22e82750a71078e01e802703c50a864b2820d13b10a560fc89d883c70cc494281e30872204c3d48295041a120c946895e852b24ec288829483c70cc4942908103c60a5612689d2848f09b41238402850f04ec4da42858a0a298a13ac5550a9e274a132c5530a9e2aaa130c6351119094e282824d8a9e192a018c0cf006108961d1803c83470dec0d142038aaa08920f1c55505ed00f602b802714d600f41048a01250a2d242448449169500f602b803d1402155402b8027268229aa01ec057160a2d2c01e82df16a100f602b803d1696141494290d1004e29ac02192e521320e2c1bf8143261a078c0448b4d168a1a0c19284b31582187434041bf8a0608f20a7c4f10a062d8a040c2970ca1015e01e80270102053c02b4035890a00d20a7c14f0412080c58581bf13dd080e0a782090aa60d8c10192d71411053e52d814f14e508f62a984030916485a0a7c14f139608563368505090646ca0a7c505250a138c5384057807a020419385530406053c1b280571616100c8c4880509161bfc3d48b6103ba15fc04a929084071b1403f41bf88ba114458440a98a32199a040c03d004e080c0548a790412283c03fc123240202f4040807e81534ba410181bf041202a42828a088153082497481c506ce0854501804f035228244ee860f0152282c113d24d0d12125c407881321421ea4262812d0af502a61c0832702b20d4c05490c50d063a2c142851910260a943d48470842b4ba40d4821a837f080c0df92e91396296c193855506ce089c536829721ca08f4524860f042a29d434484830af61f543e987e70df6197435a86370cd213b4538421586ce4ba44e58327052e0e042aa829902b20d4c054865100661a0c092801301260a942458214844f155410dc4830069080e101821b064e0d9c2ba86eb21ca3c145ae83151599086e97481a92681080e53c81bf040629d497489cb0aaa0c9c8d587cf0fa2411c3db8729028618041b9832b03ba29cc08292f109d604d433a80a923363042101ca730a9e4c348fb8a6d0f9e056482380a90d061b7a0dfc50514e506a62aa854f1411044e0a0821a807b00f44c3813b004e29ac1059285021e280201ec027007a2554089820912824a142e3833121a226344c881978912055e2ff924c8227009c01e895507a2044c087894082274a1419890d10286264201ec13b250a00f4030c20b041a272a01ec13b007a04ec942851100c20e0414b832102261554099c4190afd044e504841923a9)))) (q (q (q (ReplayFast.packedGroup 6 0x4a1400c805300b62f3c2088af280b715d41b492850dd6439402d4053a50a41b45c78b89080608f43fd880117021edc3d880950582313c0828b7d24020c942d44001815601fc942864320da073c00e8175003229fc54f8aa5154219cc24b840300a618d412f8801020a083c2d787b124021cfc1e084ab014e1c2404a827d0002191c72240ab80fe4b940829285003a02ac0d181dd02262bd20eed285042a4934344880f0df6077457942158a9e1b3c92787ac83474a1425a8a9f154219c4214925081570064942801d14fe044c569407f803201fc00e821504a6043c00e807f0032085470f81a3147e28ec24180aa8347007403f8019042a068c22a8a428347007403f8019042a068c129c25315561044529425384a609ec556841114a909ee338811100a610fc3da8701258a2962129c9d90822271a10ace1f042a089611282090afe1f44827906904f5089670f8a1b142a0d8c96a4215950e273410a8a8080ff01fc087807f04a60a4c51d89e70636183c112924c852719c40d189e91416089e18d860f1e9e10e20d1c54f038a089a0c9c193140501fe129836b003a006413a829300fe0c941c081a3153e294c2b4831b0452183c94483ea8347070c1ad81110ce2068c52a8a75258a09b41be83330ec9068e3388111087e1eb43da90470e024b142fe407f803a01fc553864d151901fe00e867100fe1634547407f80fe125c545856903461802149c9d513a619c44e389cb0636121a129c01d0032094c0878a150742285a129c2750c362a0a049c1c501260ddc129823d1455094e148835b241a19cc3fd88010ee61da4136825313b909ee50d810f8412043a137c66f0c8e40f203cc6710636184c03c92c484a70d6c114825284d7006458b821d1625069e97290990716022403e8519034d08762a88485074e140c10e87d10af508763cd87af0439099e282850f177d0996543822914b1097e27285be84a70c3c15b424d89122cc2112c6891c350776307831b0d750736923872683270dec941844f24f5054e09a814f86260a440c9413f827e2f9a0a0c4fb07ed04fe1a6880c80b7016c90687fb208e10045f38b5480b72dbc1378ba8803b016c22680c1004e053c00e814102a604fc59c4153a0da0a4c5e78af30d1213ec0a9401d96e22da4868801c829f016c22680c1029e07340ee84450a9e141413d41dd80b6053c0e684f10499073601380c1089a07345b586cb16f1073627884bf004e03045b78689158e054e18d848c829f016c0a0d2e5262a426408d80b706a201640ec413f97b210e43158bca826719c4129405b827e009c02d855506ba04cc9828151064a0504277857f0fa21ca40ee810501be06da0a0c385039904ce02d81c3004e04cc1da814117562ce41338b70828304cc02d8555029e04fc02d855504be050202dc133027e054c510805b076a28ea0a9c133141215d498280c702a628cc13582651c3d04ce09f802709d20ed42a7826b026504fe112813f052a0ed45e58b390bba2dc214ac13f044a42c40a7c01d09f6192c5b4413f844a42c409f814f004e14141da827b08f615ec3e8872923a603d4586427b8c962daa0a7c027090613c40a7413f844a42c41da8295260a031c241827b09e215ec3e787d1208e1e8c21c813f140d0a5611290b1076a0a545118a3513f60de411f429589e21924308427b946a054c5054225803208942aa854f13f215542a78a150aaa153c70f852b0aea0ed41328a3b03520fd451042538626364a112c25304f605041c182950c9613bc1128325039b05440de81cd011e0a741d4422583860ed421c880d209e08941ce8bd8844b009c11283f508062eba112c3b504490a560a08027076a0e0c14a9305064a054432584ef037a0734047829d06a10a560e1837d0c9613c4372880d209e48345d985d5168109ee1da81410386009c2ba826504f610e4325880d102215e411285d50fce41e4570427b8a0a192a0d1c111101a204c39487af26261ea42a284ad085a15ec05383a508ee116a0a7c57b0de21f420a0c27b02822dd41da8b71161641a468c87fa828309ec01383b502820c940a881a309de114c0a741a3804e068c14a4141828213c48a28b59210648320a0c141052b11545bc41418222125c0a0803716b909ee1da857504ca09ec5ab8b7109f6086a13dc50506860fda129c26b04a509be3388313090d09ae1da81ff0c9509962b483b507064184982832502a214f407180df01b607340de845b053a14741d683a884a728241da8133941613c41da861b1415014e278805280ff0a44189859680af27bc11489dc80330064025c2a300fd00661518019004e015c02581330a9a41942bb854f0aaa149c13a89f904da2f9c344880f21424bd482c424f89122a92122d07f23d9050634581410801068e24182bc8283203c850826e827b050409e41438c1e25ba099c16505460062089c60f09060eda051c637091209142bd404b8546009c00c804b0146099425b90a904a615fa051c2a3003213ec15180a3009604cc3e68e1e80970a8c00c80270226093c02b80a325d2012c4e941338346015a089c2a300ae0dec1278019096e028c974832703fe044c14b8381026615342a78d0913ce19a434487f90c1e1fb435a41338546006402b837b02260e0414b84b703fe028c1938132822712dc0ff81430a4e153c0898a2084af) (ReplayFast.packedGroup 6 0x404480930032012c03e809313360d244dc40358002028c02180a3006a006400080890b71028e00c80010662022405180f1028612241db40a38002012c00c8089014642640538035131a266c4b6897d17ce0d6c0614035800200642a88089015600d2051c2090112028c03e894680870cc404489910a4a03c200cc089000200640888113023625744aa895312a212241368229008616ec4b2411b8002022400c811b012602ac092897d0b1226e2092c001011202ac00c811b0126049c092835f21e9049e4ba85891329046e30c860503b1044e000808901560cc4089898d023626d2089c001011202ac05183310226046c2ee8980808742640218528824b05ac4c2411b81460a32089c3310112264434d81408223012c0138956821f0e8c5b34109a2fa0422027c367009d020e2ac82c08027004c04140f186620a1a06cc55b186102c61b481d28157120c07340a381120552049c58701cd02260ba813a8107006c1a0407f8d82066a03ec4890069016e8e680f080af053c4f940538c6e3ec200ec55502c90006000805300322c5c2ba8057167a00749428643166218cc32392cc803b000400c8053162e015c59e823b003a298c4fc820909e6425a02bc00100a6015c4fc92851662093403e85510af61f3c82384391615015e000801d00a6043c531405380ae4a14029805b06d200042ba85050ce2163437590e5164e114458f40538002015c03e80530a9e01fc9a0407d89de01f4092407f80a60dfc02b9099014e4b94082805b250a153c000801d0ce2494403f81a716660efc586407f8a9e0364152821d1611016e02b928500a6000400c8b15091211449468b1d0f9e4b9484c9047020a029c135924d034e2c6202bc00100a6016c02b8001040619c44ed822713dd016e2a7801913e2082428282f70079014e000801d050a007400c8a5d0ce2007400c8a5d148e089c52d403589f6055a019c7270ff634bc90740018066006402980cb061a4a1400084ef006a01f432186470a0a016c1c7807f15fe18d497d407f845210440938637179d016e5c48b9103c62b52029c053000213bc01a8095037a04d40198369003201f494285750dd6016c87280cb2542053c17181e880fb4a141f8838f25ca046c84c821f00fa02540de8073046500d6000801d00664a1403f850f006901fe0008033250a006402192e5262a42641f8811b043e1874044838f016e13bc0de814b25420534624912880b700640418b89007a122425d4035a0da00d41bf8261047e2ef201ac2a5152a149453740338066043c02980330226279a019c0350066000400e80530a1e2a5c04a835b09de016c2e681b9061a0c940828a8d037e0a443ed82291afd016e09a8159029e2a32029c505000100d6000803503fe082400084fb04ce025428284ef00a60c9423285b11755014e0de81350ffd00d6000801d215100ce000801d0032141450a810f150100060298001003a00642ba8033250a0da483686430dd64394065807f006a016c1148f7f0a321874049403586b615d43758035012a146480f88b71efe170413b8af907922b3201ac5750dd618740498af915ce00d4578409384523bbc0588f8480ff15d43758643003a0064041901f1e7a1464152823d02c62e3a02dc40309c61fec6328ac68067014c00080190aea1bac02d832502b20e04872833f060200cc044905d036d016e00c800100a615d4375805b00fe191c70f8093041215fc2748f450f9e19bc8238508812715d437580190c8e028c05580930a324092055c66f014728fc2238a2680ff387c11240799406111c5044057841213a2029c0530002007400c8057250a010c84c80a7034e0fc403c861d056a4a1496c913d01b24a14563407986fe08fc9428b891702153c097803c80af014c02b855100fe18dc24480a30976277202bc00100a601e41b58019021e015c51985690156288419281590b9a279c944861d06a902ae087835b038a0a441218a0880af043c1b5801d0032153c055832502b2173406c861d140e015c50289dd0ad2183418d928a815719c42c6854f021e064a03cc0530002007400c8079021e285203cc54f021e086c508832502b2173406c803c80a7000400e801900b64a149729099096a014c08280a7034e02ac25a80d914e1016e00e827500020064029805b04ea0c940ac85cd00f20364539407980f2036617b812f054901e64e58a4914de044403c405b8002006400e827500a6016c10d8a8c80b7111c94187cf208e10e4536405380a6086c53d4053864a056401e812f0b9a29f2000c57500b6014c06c83690002154431b848909c615ec3e8904f0dd6439425d8b750c0604f45ae40d980b6000400e84e301b1058e2a884e301462b6a06cc435049e05ac53c405b8002007400c805325ca426408280a700b603642a886370912028c2bd85f30fa2204c3cd87af089614b4926816315f503662a88489014617cc409924d15ad016e84c80a725ca041402d80ab86b6154431b8489079215ec3e8879b0f5e112c296816314e5016e2a880a31495014e000855100a601fc02d80a313d101fe2a880af01b1016e2a8819680a7000400e801900a6007402d89d307a629ca02dc01d0aa21224051857b0fa21ca48e989c680a727341e9803c800301fc94280ab003215d4321800100a62e2c5e58bd305b219cc32392ca80a7)) (q (ReplayFast.packedGroup 6 0x3144ff41cb824a02044e489f1039627ec7c881350d121b7c40790a124e227e20e5c9f9039627d404089c9024a4c2c4f983b5127e3e4409a836707060b140e4850b03ae0e4418681d913fe1afc11783fb057e460c1ab41d98d160de433682830f0e0cb43f641d7824a1ba490889fe8397049404089c90ae214542f189f7261627cc0e0c2c5018e091a08cc0811392049418e8313127e482c4f94081823224fc09281c103960cac1ac86e913fe0d7c4f8832713de10e440790a103ae27ec4fc81a525e2313c0828135010227ca0ebc125023224fc4f7856f0a2e492c36189f68397072c4fb8125038227e42ab86e913fe18cc95a41cb823224fc092856309224b844fc81c106fe27ec917880d209e04948f986e913fd070608c893f0382072c32189f713fe18cc0eb832701523efc4f9831513b5075e4ff826f13e1072e092822f07f649fc2ed8641085627cc2da862107e5070608c893f06fe049400e89f50ac6015c0e0921f13f5046609281cb023214544fd89f9027249343df92f0823304940e5849306fe166437489ff023227ec09c85010d124934407881321421cec26581fb08d240043f5900482330494249856f249627e44fb850d0cda18cc23e8118839727d43068481076d0706092856f13f6015e3448056835319bc3368b16827b03d4008812e815f02bc73440f181e203240dc8001035218d409e81af8c1e41a40c7cccb100503c600181b9000206a400780f100221b740d7418b9ef643e20bcc501038102862da80a1053d04862d18cae822b18d43198b0881f705dc07d818b1be103ee0c78e971d29017e24a8a610c6a2a92026cc6918d62fac0bc8c928023004408a804d0005017608b8f0080230174008805f03b1004600880b7017a4a1408a805900be316c29881f301f6321407480010c9e074c32185ea80bf036c008c38306d207940f5853118b6080406980110242116202ec11506d2075c02e81e503d614c462d80d300be000a02ec1d7070602f410f80b700ba072c14e82730b6a16b434a830a83970e0c1b481c70396316c10080ff00220d5c29b81f283970e0c1b485310a7e072c0f941e3817605842e58156808702c4021809e805b0a947a24001800200b2073c00101cd077600082c883a7000438241bf800222e20dcc001161d06be0008a76835300045bd41a780022f520d1c00116b5066e0008a24832f00045cf419380022ed20bdc001179905c60008aa882d700045ed416980022cfa0b2c0011789058e000821282c300044eb415780022a8a0aac0011635054e0008b92829f00044d7414d80022c920a5c0011685050e0008a668283000459a413f80022cea09ec001159504ee0008abc825f000452b412780022c0a092c00113f9046e0008a2e8223000451e410980022bf207ac00113d503c60008b6c8193000450640bb80022aba058c001179102ae00088fe814700045dd409f80022e12049c00116c901ce0008b2c80af0ef427f848100ad01960398065084d022628d81bc80fb1a2c3068e3080f30ef42408fec80c30dfc34480578dce203c40890a10dfa028c262404b8a2a15bc2f14043800228bc6bb8bc0807b158c23c40038002000a01bc03715fe19bc56a40378cda19c456d40279dbe3a340f88f32803b146c16b4019892e13d401b4001808600740008019007a009c106806126160492021c001007a009c10681cf0086006436282090aaa25541a7804a803b000401e8027041a073c02180190412007409f89548033009c000803d041a006402b8061807a083400e8061007a083400e81cf0086070c3ed814f101a04d407889910baa2602030c98912f2027c4d24057803a4c2c4c8817112dd006601e820d039e010c1ae80190412070c2ba808912aa0dac2b4837d0872203440890a50fce11fc13682430baa03241478959054a0e042478257021202ac18d85f901763182013c11100fa018403c864f004e015c5018a0b02a603c202bc439101a015c5118699215a27ec6ea85d480af10e4408875f094a03c406381350516015a03cc02700f2007420f8093090605ec07a407d80c24c2c03e8a0b02e227a203ec07d09060af4504407d803a01e4013857506fa05a4058857b00fa445a058c01d004e153c4f3807d863209a2030c03d000215d4084847f00fa05c4030407d800224ec956894080f313f400e404ba12e259201ec4830222012c08d803d004e01f4288874114164c2c03c404b8236012c000803d132202c44a085550906227c349407d823600f4013816100fa282208dc0010c9e10e440987a90236120c792411b803211dc247811a81630ed4058404b803a00f60008127009600f44aa81110552272a025c12f06fa049c000804b022209d409e814102762a020a0cc6d082504f613a89d30a0e0bda09dc50721d904be0938001009600044af8957022224ec6368d2e824f0e8c9a08111035104960fc8980823717242c141138c1e2772088d285003103c61c18f7c811302242eb82a08187130c82d80cc815704444a9822912a101be1e290e700de07f2051c52d08d9024e20f8a02803b0064942801d096e000425e84fb07ee120c36f8527101e204c8508219035e1322044c20b054101f6182854f0ce2467c6dd4043809604441048942806b0df469e4019806a00041988089003203c44e18633091212ec4c84019806a) (ReplayFast.packedGroup 6 0x2cba04bc58b09a5022e31a834f0d9901c600080710116064c0788271024d022e0008097000501c604d8071016a000c151808a816b026c0f780f10c6a0df491986570c1e04f204dc0f100220004038930b003205a41be86eb015234f40aa40718d8a1bac0088071003203240cd843910221d7c17980f480e3193c04d81b9029a04ec03883fe813741a43fd904708721f6c0d1408b8d8a022c04bc6eb0151022e83487fb208e4c2c87c815280534b1c3ff904b00522032040d1a71fe901f601b82a480f301e40cc81811db501e67d981831dad01d675881d11cb101be30e81dd1e6d016e0a38b6680b318341f2805907ce0f3c71a40599c5a0f6c7e64057a07640cc329901480ab49041d9916309d9012629a859c808f034402d4045a5d6003c073403d8ade145c343403b8242474201bc025012600dc008811a806f00040588439101a00be827906900e5009616280c7021a004402b803b004a18343078036804b015c7c882c50022043401d802f070601bc01e857120c2034c17f804702b6193c30e80d503de3ccc7fa80df1c7e015402280e702c612440f3873f201239ac38483db004901160ca8fb705f20112023c64f0c3a01d47998ff50092011c06f8e3e809301d44d680590902421a023c189032a3aec7db8049008e0bd47ef8f831f3e0f5412a8aec80b325bc4e1894b08821a7201ec02f0076193c30e82c501a603547c8838300ae1a6401e8459020e025c02c80751e663aec71f8189010101d6306860f15d9016630e8689008a13647238ec30c1a183c0c4896a808b1a24818403d9f220b140698149056200ec017869901aa09241c1806f0c9e031c086801100ae15c40228491007a216c1be86e5101a01ac82c904f065e0164344807905ca2ad202ccb4123e62ce2022c0c7013500be16280c7021a004402b802f042e026a017d1eb07064c2c02282c501a601d47c8815d076a00ec327861d01aa043400880570392005c02c8563007a079c26f84dd09a6181c218864f0c3a031c06f838f071a095c01780ef1962312403e803793c62bc41ec8ab4805f187407e84d5075e31240179159053600dc760902f0c1a027202cc2c5018e0434008809b00ad00ee16280d3018e04340088f9100ae02d402c815b05fe026c16280d30116124c06a810d0ac606440f383ad0242116c8ce84310076109a05ac493058a031c086801100ae13842b1809b86fa18bc21c880d1022413c3af828b00322cc48f68b3680b3193c16280c7021a004402b8059042e1a6410880fe80b3026c02c82c5018e3e4409a810d0022015c05a810b06fa18bc060827f15e5042e06380ff86fa18bc57a8bd3146a110459940b5858a3e4406a816f0c9e15c42b180ff08b200441c1838f071a341c12b82811a920dd204dc2c501aa3e4402c816f00ae039c10b80e70ac63e4407f86990c9e0e0c2b880810d12375c2cd838d04ad016624982c501a603547c8814900b20ac428d9307016601241c78666810325bc13889a480fb120411a40578216004416280c7023201f402b80e7010202d408f930b1406026c5aa411f94162dac04dc09b23d9042e16280c7023201f402b80e701022d5c05a930b16e10206908824716d101f603e8081023e04647c881350022015c092810b140602d49858a0a824b00444a0898905ce4c2c4c8407d81020464008805700fa250412287da80fb020401e84ef02323e4409a807c810300f424885630c9e3e4405a8b712616138426f8b5716c21a2c040411f8232004402b811f128202d490884f91415047e08c8f91026a015c08f82e723da26443fd930b208e1f6c4c4411f82320d942ac803d09de12442b182c5018e3e4409a805723da19b43fd8801100a1e8c39287b10dfe03642578c5f03c214b41d280a708e611d422d80ef09020eec218811f062e077c0cf80550875047e01e8491021a0b140698f91023e14845ac815b05fe022c01d8592823f12442b1930b09c22d4a08cc10d058a031c7c881350022015c5ba8995141e042c32780b50a1a2de49858b5d062e091c3ed868b16de203c2b18491007a1c9437d84e109be13740cf86bb16ce0f847fd410d858a15c40718220816b02d40868f90816b12dc06282c5018e00447c8805714122dd41b2811906f22d5c0ad811f016a2da208fc4b7018a2dd40088a09058a00f4290819103ee43e208cc0c516ea004450486e5101a413c8348b0a821b04d4060c68903ea4bc203ec31703b1015e32780570376482c2b8807d0ac61244060839b25c20f1434c810d092e01e45a98a050d22070c2ad9013025a3fea086c69916c60d0c040c481202501f603e8081076a2daa040d20b16aa015c200880d101e413c85091d916be124c111851b22e2159450391ed16dd01f602b81c1076a482c5ac8f91018a004409a8b5d05ce280a02bc07d24162d5c1bc805716e2145c981803d018e18bc5b4407d96c2482c2b8839b16d207045ab40198396049400c8081139215c434389ff06be3e4409a807d127e0464337810d13f64c2c4f983790d160ba2086c6890a02047a03ec08113920ed44fd81cb01022724092920b13e60a4408c8c09026a3e4200cc1cb0102272409289f9003224fc905851713e627ec09991e3080100660e584ef010227240928019261614544f989f5062601f44f74019839627e408689fb039602044e481250032))) (q (q (ReplayFast.packedGroup 6 0x6d4033401581220054095403f834a020c336855906561ec4914403b899a039a01bc0050c2a0f0c091401b8c1a001200ac01b002a035a01ac0010dd202ca019c3bd000900be7b2917a805701ec002401f884e0164002401781e2050c0b8800101760d8c2ac808a800b01f401b8033006a00bc11783fb0bb61594374801f0056005c04e8005261200fc30a849124da02b201ac02f006608bc1fd801f1ed500ce01d8035002e00cc02082051a5e2f0a020c01f006a00ac00b8107006500ee015801f133200ac00b8033006a34bc4d5401f808200ec01580170066007c4d889ab028a47b4841810c803f010401d8035002e00cc9a7810d028a2f0c00f8b2e808300ac4ad8035002e00cc54b801f14bd00d601a803b8cf200ba01ac037007600d439480170066010462c8a97011a2e0a020c037007600d43948b87011a2a7201dc0370056256c393904d007500d6021872b0df61da4392802f0056005c0198035008e08bc334805b018a04345ce80510626010469289ac80b7010c017872b0e4a00d4023802b0df608bc334869f039a01464ad81791531011e017802b002e00cc4d88bc70a02067409a81391f222a72021c731100e1c9c823802f002e00cc02186e920ee417c086930b248a2a72021c2a30056005c06a403b805643ec4c540358e62201c00b9077006500be015814f006e2a6c01a810d005e1cd487e402f800202c400b802f006500d600b8033006e2a6c00080b1012600ac0a78d21013e0d9c190829704a23552015c043006a00ac01e8517076a16641528047021a00ec19380510cc216c2028c61d0c3d00ee01583b5054a010c01e80350075011e192815901d606f2015c043006a005c019802b00a20c94905927f054a3c1418d8af1054619bc15691a31e8900ee323857d1e8900ae01a8037054a011c01b82a5008600d4028927f170e2c4c31a8f3d007642f409083b90d2a00aa028c03701fd011e05480fc808700d401b82a500dd00d601a86e9000100d601b8035054a010c02380b1177a158c248810a808f010c37582a5006a043400b803301fa15bc28b924b0fb620349768bb68087010c01a801700660d9408684c10ff6411c94a4043854a016c54e4035806a010c374920b054a011c0288b2f14be005c1cf8032808f0a9400b803311de2ef454a8047028a2e02028c0170066102416e8b66808700d40518017006601cc00080b108120a941da816524ee1fec8238be7012500d6028803526160a9454d80fb0156005c0198145008e027a01ac05102ca005c0198043054a054400080b10456024c01a809e8087014407d809b1536054411586c5002e010a04dc01700660514068809e80a30c9400b80330ac61ba4248920b25c20a940288b6311f22a640148bc680a347fc1528689245e136440680d3211e1fac028810f1539014682780170066418c38a8f00802f4a1400b402d863e337200bc0170146004454d82a5028e024a00bc051002e00b404d811924ee35ec589409b90061e7c3fd801722d2029c028809b0aba04a204dd0470022491454a402d802e004415280510ace4194073802d152a0464827808c805b005c016856720ca039c8b480a700220a94028809b1006413c3ab808d14be0d8c939408da69e0234086409ba4ee1b1c3368b2a802f004415291690136014400b81c7153a190c08d8045269e04342588321009e076c578411b8c8e15f479d4119805a1b1c3368bb681371ba404d405181361ba4028409b81363da401b82a51e81026e01b82a50c863cf4028c09b0c6618d4594402d8ab215745db402b805a220c0ba811b0b861a843569027035a06d40d98ee51c96046426c8051054a15c490590ff10b60d1c19e923d0afa0b6c93784d51f523f9412e802a823740dc35190190a2e3cdc152920b173900b681a90410d4e409428b802c82333b1476386a11d7900b68128b9d0a42482c01640fb800202c204ec10523ae027205fc17701f6060405f40e1827204dc5714033823600cc51886e9023600cc51880e124fe02a401b82a501a9038601b89d1006628c408d837f0aca25ec0e282a50d7e043407e868b0ade00f493584d90b2a251417e8a2b09be134427790fd026e03847658c930a961cf424f84a7085a14ba06ac09d0b4100ce06a8a2d0066140408c8a05145619b42434119863e278a019c03313a2046c7c8813501aa28b44a2920b021a1a24200880f214249c4515403381aa28b40f782a500662fd4086403383de0a9406a8a2d06fe4934638880d208e25148278a2b01aa28b434484d901a61b140d2803323e642bc0828a1306b208b206aca2b01aa31dc4fa40d582320a9408d811f0a2e25144e8934f021a28ac33684ef1002413c09287250ed21bec046830d1426027435e89e306be03540d0412582320a9408d811f0a2e25144e8934f021a0e0451587fb209e1fe4046828f14260c746c1411f823615bc9258a2902322744152814714090466012811a821b00dc1528b5302322e6401b810c8233065c2b1849102320a9408589a1250a287407e856f04422e6c62c8ba0823300940cb410d828e2a22085d2e101f9041e0e7809d183a2e1a07fc2a501fb1a645ce84d880531584130802881eb0c9c00140d584c60aea069c5a724b503261038c70818f18343f040c1a54e491205ac0b523862be205ac6350c662ada04dcbbd0c6e) (ReplayFast.packedGroup 6 0x17470281851d9d005e000849123b60fec24982fd045e176c32086230b6a10ac07586e906d6159435f803d25a20c9c01b8347069616142a5810109360474328400d802e00041fd822f0bb61ba41b585650d7e0094001822124d616642a0801d01ee10ac320862523b602a403e839100660d1c073851b001a4d942f086510362007a00ec0010442150437485990aca49ac001801704da193c1fd822f06d6009400980330046007430e801b006b0014804400d835648ac0068055003d00ce019803114aa327c526403381c200e2011c9510b6e05f200bc00107f618a411786690c9e1ba41b580250006005c523837b07ba10e4067841b212a376431785f10036203423b8ab70c320f2c01a851b0f5e004c00c8abb0c7a036455c401780020fec11785db0dd20dac35f8d63002e45a400c802301d600be0798599009245943b580f7085619048e78625005e096a011c0010c9e1ba41fd822f06d6009401183910702005430e803f00661244215824b18922fb47a58e5b00ea096471f403381da03e404892bd189100561b580010dd2008c1c88381068e45a41fd822f004a124c01a80ed01f2146c0488015257a0b4c2af8c488047000411786e91ac60fec2ed836b0d7e008c24886410c4a00be03e91da80470e1c00083fb045e176c374836b0aca1afc07691830045005e00086e91ac60fec11785db06d6159435f80e501d20a9c00b802d870e008e03e807f0cfd005e1c883810046199400782e2801702dc00091d7038e032c7b181d500d100269568002800f48bc00b880d020a413c8eb806123e5000e0008003071e1ba40128007159a2c4453c837f16ea002c0048995063e09fc2868b7900961454321805316dd002e00080030dd2001c566860f000a00043748025076e29e2004c00100061ba40038b75004a29e4588838f012a022409a80090002000c3748007159a183c01283dd14f1002631b8b6f248a012c4078b7921424bc2003c0250002001c0048a4914b610441b18a6b008a00b40184009800e4a1408a800906c64ad41ee855d0c1e2b1a004c3e31561001e012800714b60064922880d209e47b45854007804a18d40038a49035e272a003c635000e158408983dc800f18d403092b48007193c00180070d8a00241dc81210bde1a5481f864f0d124b0456440098012000424880490c9e01bc625917f00ad002600381150d8a190c00180091d521a245648b0d068610440548b4c8013000c00386c50c8604543f5903a8007001c362806f000215bc28a80870c3a190c08a8002800f01bc000800707f62c441fd802514f22b34307800916f215bc28a80870c3a2dbc31b902c80130dfc1fd8acd04fe265428d8032800f01bc00080090c3a449c00380f70bde124c1e5851b0842105410b8087024217d402480dd0ed615041b5822f054e4c24009807d046205b408b89690b6e0b92004c0090015004e00080490bb602a433f80a1053e1dac8c1911d01d90026000800909260124037851b079608bc327836b0aca00940179099250a4b9401d86190026102c07282a723b60b3403685df00ca045c118402fa5822924564896901922772005cacd0242432c96040098002006c03180dd009200940378565045e088493585db0a82014400580e501be42ec8b2876b0c8218940528001045e0dac8ed8521015201f4004804080170094000801b00c615949358051045e01bc01791a7003e0b1c0059162805f00bc94f839280a329240198ac8805f1594935836b0092006c0548521064e4b441a3802f003e4d942158051189200142a1406380de000423b80eb092216142c5864308561afc1b5822f0bb619042da86250c4601c4054824b0a8602142a5912b00fa312403182c3017e1944073407d870e441a03bc58b2216025c267807680e3000424886431ed608ba037c0010b3202cc07480eb0922187400d807100de190c215822f0d0e176c2b783b1006d01be8b483fb00dd01c636281150c8640b2037cacd141e2c445b7803f0c6e02ba01cc26d019a00e439c40519eca312c011876a8063294c0288aab14c600c42088a8080a305c4531803115021594374864f14a639e426b403194a605c40288aab0dd229cc054803080a301444e98a6314a61104539405182e2294c531928522d22a7c053806f155649dc401879f00a101be0b8804523ae08bc374864f059a0c7c7e1403184e22a32008c3612585000e00d902c8003000c00080f100e200c400881e302ae05840a180b9100500c6000800300e201f4078806f037e0504018813a80df01bc000800303a601c403e8559111901f6078814b034e17ec05d4003800603c4000814b04da01c42e780ba801f469c8e5859f003d0026004808f0131000e0378003054601c400780f100fa18d40a181cb048a4b1a03ec00f00c201bc2ac86cd10061f9c03e925f027501f6078837d001e0184078806f0ab21b343fd904700e24a4c963812e801f003c001406f827e01c40b880f100de17ec0bd406f81e201c40b8837b021204fc000816b0c6a0d8c9428111252641a2030c36506c60062019c06f00660014030407b836a03d41c783d6800b1204002407387ce0012037c4ff0009019e1ef800480b70f6c002405987aa001201fc6130009005e27a803e8023004400b40518aba05ca012c02500e1011e1be833280870dec09840418362)) (q (ReplayFast.packedGroup 5 0x4d4006800301862cda007c00d004a00540014009801a009400180130012003c52c8abf15f202d4964400f8c9e0024007838f001a0094000801b01be007404a80e703da0c7c21080791e010076321861d007e40a4013805e803700740738089037a06dc30e803f0b221bcc8048e3f00e63f7a004c00d004a000c0048a59255a2afa004c0030012183c00bcf7b0871002600085630922004c0e1800f071e0e241c6800d004a000c314800914d209b41b0860f04e2061c02387510fc641e400b80a704f2099432784e7009e01ac2348080802f29a422f8257051e090a004c0010ac61244007838f071a003400192c71022204c3af87e70e7600241389079164e005c157845f01de15242a386c91eca45fc021800505f6105c62440178002003c1c7800d01ca193c002801d01122612009c00d004a000c009928500324ab44ec4013801a00940018013002b296400a8abe802700340128013003227642178a388027000c0068643001e00041c78389071a00948a8800b01b60394074801300be4b1c408875f002e3124305861d22ee045c04480e6802f08dc06782888027386408191a722ee17aa007c00d004a000c000800f14b22afc00b89ed002625cc0c680c7000200340078003004a296455f801713da004c4b9818d0c3a4a0200bc02514b24a1400ac5fb15f1004e13682070dd9003e327800d004a000c000800f0dee063400b400f8002003400780eb01ca166402480170842105c3b5864300ad003e7718f4102fe3922006c0010d7e15941b5822f07f61ba432785db001a358c00780130036007c00a82a7005a007200fc01b001e0034327861d007e00ac71f401b80021ba40068d6307f608bc2ed836b0d7e03ac072802e8027003c0ba80010dd208bc2b28025002603ac072926b0b3201240b6916501521dac8ed4013801e05d400086e9001a358c1fd822f0bb6193c1b586bf004a004c24983cb002a05b41538381014242d2009c22f0c3a00fc71f80130d0e405c2b7806721ce3fd2009d22b1fea016c02c90091fbe1244120400f801e003400086e907f608bc07580e501e6166402491650ed603dc21580e7239e01ec12d400f80021ba40068d630c9e0fec117836b0aca1afc00d926b0b32007c00a851b054e19940738013001e1a642db867b05c9007e30e803f1c7e4024039805b1fbe3fd43a483c480370034000864f0dd2124c00bc61d007e40ca006c00107f608bc2ed800d0922190431180e301d2189405285b5085645a4249861d01d6193c374836b0aca1afc01291db0152092c00b80e7003e05b439185230ade131c0108687003601da00fc01d2272013403e401d822e) (q (ReplayFast.packedGroup 4 0x33c0058019115e00443078009000209c401483b70182193c58f8207000a04d4073818d012a0c9400d400b800e00940068a610022000c000836922a2036c0728271163e0e0400580cf0c9e106c1f48de6801b0034003864300120004319801306d24544074864f0bc9004e00486330022183c030818f098100460068007016a002401280030002004c00a836304da49f40539169002e271c0088a50802f0d8c1308ed30ac2279200ac7510eae411c4019277258e2942009c007004a000c55b86c3148d001e004802500064a1400380130032291c963880d209e47b455c4013800e00249428025000609b40b385cf138d001e00480070006003e3078635002d001e000864f092200240128003001e012c0098a6506fa001c0184013800600249428019019e004c09a92c70836203411b8239209e418c8f681a909ce2c82007c61d007e00d2004c00d004a000c0048135001e29a4009c0cf0181003e0078001001204d40068025000600e452c860f0872203c40890a10fce196c002804b155a4bc4018400f801204d40068003001e004c01c8b368027003c00481350186000a007c00f001a0094001805f14d21ac4552400f801e0024006802500060004009805f13b2183c1b49151016e02f4138818b1526057c5564013801204d400180390012) (ReplayFast.packedGroup 0 0x480010006003c0084001800e00940068a610006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30177 : (runProg 6 (evenMask 217) (s30177,get4 s30177 0) p30177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h39 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7799 u55 55),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R Z5102 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z6786 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4227 u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1121 u24 24),(R Z5240 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6210,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7092,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4571,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5403 u84 84),Z1407,Z1407⟩,⟨(R u60 Z2252 60),(R Z6385 u55 55),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3339,(R (R Z7440 u55 55) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z571,(R Z4960 u86 86),Z571,Z571⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5608,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6584,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3632,Z7552,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u84 84),(R Z7828 u55 55),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,Z6036,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z6834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4280 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5279,Z1304,Z1304⟩,⟨Z2150,Z6272,Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R Z7196 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z496,(R Z4652 u106 106),Z496,Z496⟩,⟨(R u96 Z1440 96),(R (R Z5447 u86 86) u106 106),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6426,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3424,(R Z7462 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z591,Z4992,Z591,Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5670,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6632,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,(R Z7622 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R Z7852 u64 64),(R u65 Z66 65)⟩,⟨Z959,Z5178,Z959,Z959⟩,⟨Z1940,(R Z6088 u55 55),Z1940,Z1940⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6873 u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4362 u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,(R (R Z5327 u84 84) u87 87),Z1341,Z1341⟩,⟨Z2204,(R Z6314 u80 80),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7287 u55 55),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R Z4907 u87 87),Z531,Z531⟩,⟨(R u93 Z1486 93),(R Z5497 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3472,(R (R (R Z7485 u55 55) u64 64) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨Z1800,(R Z5769 u106 106),Z1800,Z1800⟩,⟨Z2522,Z6668,Z2522,Z2522⟩,⟨Z3733,(R Z7728 u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4171,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R Z5213 u86 86),Z1004,Z1004⟩,⟨Z1975,(R Z6154 u55 55),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7009,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4475,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1362,(R (R Z5356 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2235,(R (R Z6346 u64 64) u80 80),Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7391 u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,Z4931,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z5544 u87 87) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z6548,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3542,Z7522,Z3542,Z3542⟩⟩,⟨⟨Z696,(R Z5076 u84 84),Z696,Z696⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z6708 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3823,(R Z7758 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7804 u55 55),(R u65 Z19 65)⟩,⟨Z781,(R (R Z5108 u87 87) u106 106),Z781,Z781⟩,⟨Z1852,Z6006,Z1852,Z1852⟩,⟨Z2628,Z6795,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z172 72),Z4234,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5248,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u56 Z2044 56),(R Z6220 u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7148 u55 55),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z471,(R Z4593 u106 106),Z471,Z471⟩,⟨Z1411,(R (R Z5422 u86 86) u87 87),Z1411,Z1411⟩,⟨(R u60 Z2256 60),(R Z6398 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3353,(R Z7445 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z576,(R Z4967 u87 87),Z576,Z576⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z5618 u106 106),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2469,Z6596,Z2469,Z2469⟩,⟨Z3639,(R Z7562 u55 55),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4075,(R Z7833 u55 55),(R u1 Z38 1)⟩,⟨Z894,Z5148,Z894,Z894⟩,⟨Z1868,Z6050,Z1868,Z1868⟩,⟨Z2734,Z6840,Z2734,Z2734⟩⟩,⟨⟨Z256,(R Z4308 u84 84),Z256,Z256⟩,⟨Z1315,(R Z5293 u106 106),Z1315,Z1315⟩,⟨Z2156,Z6286,Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z7209,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z506,(R Z4668 u106 106),Z506,Z506⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5464 u86 86),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6436 u55 55),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3452,(R (R Z7467 u64 64) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z599,Z5012,Z599,Z599⟩,⟨Z1735,Z5678,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6642,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3686,(R Z7632 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5194 u84 84) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1947,Z6102,Z1947,Z1947⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6880 u55 55) u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z314,(R Z4384 u87 87),Z314,Z314⟩,⟨Z1347,(R (R Z5334 u84 84) u87 87),Z1347,Z1347⟩,⟨(R Z2212 u47 47),(R Z6321 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7296 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z539,(R Z4914 u106 106),Z539,Z539⟩,⟨(R u93 Z1490 93),(R Z5512 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6520 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7490,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5058 u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R Z6676 u55 55),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3739,Z7733,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),(R Z5220 u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1984 39),Z6170,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2946,Z7022,Z2946,Z2946⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4496,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1374,(R Z5373 u84 84),Z1374,Z1374⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨(R u96 Z3306 96),(R Z7400 u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z559,(R (R Z4938 u84 84) u87 87),Z559,Z559⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5552 u87 87) u106 106),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2363 109),Z6558,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩,⟨⟨(R Z720 u80 80),(R Z5082 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1832,Z5968,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6748,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3830,Z7770,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7811 u64 64),(R u65 Z23 65)⟩,⟨(R Z799 u8 8),Z5115,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1856,(R Z6014 u55 55),Z1856,Z1856⟩,⟨(R u56 Z2647 56),(R Z6805 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z180 72),Z4247,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2071 72),(R Z6232 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 Z3018 63),Z7164,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨Z1416,(R (R Z5429 u86 86) u87 87),Z1416,Z1416⟩,⟨(R u60 Z2261 60),Z6410,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3372,(R Z7450 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z4973 u87 87),Z580,Z580⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5636 u106 106),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2478,Z6608,Z2478,Z2478⟩,⟨Z3647,Z7583,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R Z7838 u55 55),(R u1 Z42 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z5155,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 Z1905 109),Z6070,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2747 56),Z6848,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4334 u86 86),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1323,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1323,Z1323⟩,⟨Z2160,(R Z6298 u80 80),Z2160,Z2160⟩,⟨(R u60 Z3068 60),Z7221,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4688,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1471 29),(R (R Z5474 u86 86) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R Z6446 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,(R (R Z7473 u64 64) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z606,Z5019,Z606,Z606⟩,⟨(R Z1759 u106 106),Z5693,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2513 113),(R Z6652 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,Z7713,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z988 u87 87),(R Z5199 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1962,Z6130,Z1962,Z1962⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z6915,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4404 u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,(R Z5342 u84 84),Z1353,Z1353⟩,⟨Z2218,(R Z6330 u80 80),Z2218,Z2218⟩,⟨Z3195,Z7310,Z3195,Z3195⟩⟩,⟨⟨Z544,(R Z4921 u84 84),Z544,Z544⟩,⟨(R u93 Z1495 93),(R Z5519 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6534,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,Z7496,Z3527,Z3527⟩⟩,⟨⟨Z682,Z5063,Z682,Z682⟩,⟨Z1820,Z5802,Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R Z6688 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3759,Z7739,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4194 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),(R Z5226 u87 87),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u39 Z2000 39) u55 55),Z6182,(R (R u39 Z2000 39) u55 55),(R (R u39 Z2000 39) u55 55)⟩,⟨(R u60 Z2962 60),Z7054,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4555,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z5380 u84 84),Z1383,Z1383⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨Z3319,(R Z7412 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z563,(R Z4947 u84 84),Z563,Z563⟩,⟨(R u93 Z1536 93),(R (R Z5566 u87 87) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R Z6566 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,Z7536,Z3575,Z3575⟩⟩,⟨⟨Z729,(R Z5089 u86 86),Z729,Z729⟩,⟨Z1836,Z5978,Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R Z6764 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3860,Z7776,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R Z7822 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5122,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,Z6022,Z1860,Z1860⟩,⟨(R (R Z2677 u84 84) u120 120),Z6813,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4266 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5271,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6242,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7189 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z485,Z4615,Z485,Z485⟩,⟨Z1427,(R Z5437 u86 86),Z1427,Z1427⟩,⟨Z2277,Z6418,Z2277,Z2277⟩,⟨Z3382,(R Z7455 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z584,Z4981,Z584,Z584⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5663,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2486 u80 80),Z6620,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3671,Z7592,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R Z7844 u55 55),(R u65 Z62 65)⟩,⟨Z941,Z5163,Z941,Z941⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),(R Z4349 u86 86),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1330,(R (R (R Z5320 u84 84) u86 86) u106 106),Z1330,Z1330⟩,⟨Z2197,(R Z6309 u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),Z7255,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨(R u29 Z1477 29),(R (R Z5488 u86 86) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6504,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R (R Z7479 u55 55) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z613 u80 80),Z5027,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1763 u106 106),Z5755,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2517 113),(R Z6660 u55 55),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3718,(R Z7722 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R Z5206 u84 84),Z997,Z997⟩,⟨Z1971,Z6142,Z1971,Z1971⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z6965,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4444 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1357,(R Z5347 u84 84),Z1357,Z1357⟩,⟨Z2222,(R Z6338 u80 80),Z2222,Z2222⟩,⟨Z3207,Z7377,Z3207,Z3207⟩⟩,⟨⟨Z548,Z4925,Z548,Z548⟩,⟨Z1500,(R Z5526 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6541,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3533,Z7516,Z3533,Z3533⟩⟩,⟨⟨Z688,Z5071,Z688,Z688⟩,⟨Z1824,(R Z5841 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z6698 u55 55) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3763,(R Z7744 u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4207,Z141,Z141⟩,⟨(R Z1116 u24 24),(R Z5233 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z2031 39),Z6202,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7086,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4565,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R Z5388 u84 84),Z1396,Z1396⟩,⟨Z2247,Z6378,Z2247,Z2247⟩,⟨Z3331,(R (R Z7422 u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z567,(R Z4954 u86 86),Z567,Z567⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5575 u87 87),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2453,Z6576,Z2453,Z2453⟩,⟨Z3595,(R Z7548 u55 55),Z3595,Z3595⟩⟩,⟨⟨(R Z748 u47 47),(R (R Z5095 u86 86) u106 106),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1842,Z5990,Z1842,Z1842⟩,⟨(R u113 Z2605 113),(R Z6780 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3868,Z7788,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7800,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),(R Z5103 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,Z6000,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z6787 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z165,(R Z4228 u106 106),Z165,Z165⟩,⟨Z1160,Z5241,Z1160,Z1160⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6212,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨Z1408,(R Z5410 u84 84),Z1408,Z1408⟩,⟨Z2253,(R Z6386 u55 55),Z2253,Z2253⟩,⟨Z3341,(R Z7441 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z572,(R Z4961 u86 86),Z572,Z572⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5610 u106 106),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R Z2460 u47 47) u64 64),(R Z6586 u55 55),(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3633,(R Z7553 u55 55),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z4063 u86 86),(R (R Z7829 u55 55) u64 64),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z5132,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1865,(R Z6042 u80 80),Z1865,Z1865⟩,⟨(R u113 Z2713 113),(R Z6835 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4294 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨Z2151,Z6274,Z2151,Z2151⟩,⟨(R u60 Z3055 60),(R (R Z7198 u55 55) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z497,(R Z4655 u106 106),Z497,Z497⟩,⟨Z1442,(R Z5448 u86 86),Z1442,Z1442⟩,⟨(R Z2293 u124 124),Z6428,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3427,(R Z7463 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z593,Z4993,Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5673 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6634,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R Z7623 u55 55),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z5181,Z960,Z960⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z6874 u55 55),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z291,(R Z4363 u86 86),Z291,Z291⟩,⟨Z1342,(R (R Z5328 u84 84) u87 87),Z1342,Z1342⟩,⟨Z2209,(R Z6316 u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7288 u55 55),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z533,Z4908,Z533,Z533⟩,⟨(R u93 Z1487 93),(R Z5501 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R Z7486 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5045,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1812 u103 103),(R Z5772 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6672 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3735,(R (R Z7729 u55 55) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z5215 u86 86) u106 106),Z1005,Z1005⟩,⟨Z1976,(R Z6156 u55 55),Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z7010,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4487 u106 106),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1368,(R Z5357 u84 84),Z1368,Z1368⟩,⟨Z2236,(R (R Z6348 u64 64) u80 80),Z2236,Z2236⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7394 u55 55) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4932,Z556,Z556⟩,⟨(R u29 Z1509 29),(R Z5545 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6550,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3543,Z7524,Z3543,Z3543⟩⟩,⟨⟨Z715,(R Z5078 u84 84),Z715,Z715⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R Z6709 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3826,Z7760,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7807 u64 64),(R u65 Z20 65)⟩,⟨Z784,(R Z5109 u87 87),Z784,Z784⟩,⟨Z1853,Z6008,Z1853,Z1853⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6799,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u72 Z174 72),Z4235,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5249,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u56 Z2047 56),Z6224,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7152,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z472,(R Z4595 u106 106),Z472,Z472⟩,⟨Z1412,(R (R (R Z5424 u86 86) u87 87) u106 106),Z1412,Z1412⟩,⟨Z2257,(R Z6400 u64 64),Z2257,Z2257⟩,⟨Z3355,(R Z7446 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z577,(R Z4969 u87 87),Z577,Z577⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5619,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2472,(R Z6600 u64 64),Z2472,Z2472⟩,⟨Z3641,(R (R Z7563 u55 55) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7834,(R u1 Z39 1)⟩,⟨Z906,(R Z5150 u106 106),Z906,Z906⟩,⟨Z1870,Z6060,Z1870,Z1870⟩,⟨(R u56 Z2736 56),Z6841,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z257,(R Z4322 u86 86),Z257,Z257⟩,⟨Z1316,(R Z5296 u106 106),Z1316,Z1316⟩,⟨Z2157,(R Z6290 u64 64),Z2157,Z2157⟩,⟨(R u60 Z3062 60),(R Z7211 u55 55),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4675,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1468 29),(R (R Z5466 u86 86) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),Z6438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3454,(R Z7468 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z600,(R Z5014 u106 106),Z600,Z600⟩,⟨Z1736,(R Z5687 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3688,(R Z7701 u55 55),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4135 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5195 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1948,Z6113,Z1948,Z1948⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z6883 u64 64),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4395 u87 87) u106 106),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1348,(R (R Z5335 u84 84) u87 87),Z1348,Z1348⟩,⟨(R Z2214 u47 47),(R Z6322 u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7297 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z541,Z4915,Z541,Z541⟩,⟨(R u93 Z1491 93),(R (R Z5514 u87 87) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6524,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,Z7492,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5059 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1817 u103 103),(R Z5796 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3741,Z7734,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4190 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R Z5222 u87 87),Z1042,Z1042⟩,⟨(R u39 Z1990 39),(R Z6174 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 Z2947 60),(R Z7023 u55 55),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4506,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1375,(R (R Z5375 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7402 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z560,(R Z4942 u84 84),Z560,Z560⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5553 u87 87),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2364 109),Z6560,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩,⟨⟨(R Z721 u80 80),(R Z5083 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1833,(R Z5970 u80 80),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z6749 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3854,Z7771,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7813 u55 55),(R u65 Z24 65)⟩,⟨(R (R Z802 u8 8) u32 32),Z5117,(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1857,(R Z6016 u55 55),Z1857,Z1857⟩,⟨(R u60 Z2648 60),Z6807,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z182,(R (R Z4254 u84 84) u86 86),Z182,Z182⟩,⟨(R u29 Z1260 29),Z5256,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u72 Z2074 72),(R Z6234 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3041,(R (R Z7169 u55 55) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z480,Z4603,Z480,Z480⟩,⟨(R u60 Z1417 60),(R Z5433 u86 86),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2262 60),Z6412,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3373,(R (R Z7452 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z581,(R Z4974 u87 87),Z581,Z581⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨(R Z2483 u80 80),Z6610,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3649,(R Z7584 u55 55),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4095 u106 106),(R (R Z7839 u55 55) u64 64),(R u1 Z43 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5158 u106 106),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 Z1906 109),Z6072,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),Z6849,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4336 u86 86),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,(R (R Z5314 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2161,(R Z6300 u80 80),Z2161,Z2161⟩,⟨(R u60 Z3072 60),Z7225,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4701,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1473 29),(R Z5475 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6448 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R (R Z7475 u55 55) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z607,(R Z5022 u106 106),Z607,Z607⟩,⟨(R Z1760 u106 106),Z5696,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2514 113),Z6654,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3712,(R Z7714 u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R (R Z5201 u84 84) u106 106),Z991,Z991⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨(R u56 Z2852 56),(R (R Z6942 u55 55) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4415 u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1354,(R Z5343 u84 84),Z1354,Z1354⟩,⟨Z2219,(R Z6332 u80 80),Z2219,Z2219⟩,⟨Z3196,Z7311,Z3196,Z3196⟩⟩,⟨⟨Z545,(R Z4922 u86 86),Z545,Z545⟩,⟨(R u93 Z1497 93),(R Z5522 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,(R Z7500 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z684,(R Z5066 u106 106),Z684,Z684⟩,⟨Z1821,Z5805,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z6692 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3760,Z7741,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4195 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5228 u87 87) u106 106),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6192,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z2965,(R Z7068 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4556,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R Z5383 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3320,(R Z7415 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z564,(R Z4950 u84 84),Z564,Z564⟩,⟨Z1553,(R (R Z5567 u87 87) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,Z7537,Z3589,Z3589⟩⟩,⟨⟨Z730,(R Z5090 u86 86),Z730,Z730⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6768,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3861,(R Z7778 u55 55),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4052,(R Z7823 u55 55),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5125,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1861,Z6024,Z1861,Z1861⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6817 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4274 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),Z5272,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6266,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),(R Z7191 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z486,Z4616,Z486,Z486⟩,⟨(R u60 Z1428 60),(R Z5438 u86 86),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2286,Z6420,Z2286,Z2286⟩,⟨Z3412,(R (R Z7457 u55 55) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z585,Z4982,Z585,Z585⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2487 u80 80),Z6624,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3672,Z7607,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R (R Z7845 u55 55) u64 64),(R u65 Z63 65)⟩,⟨Z942,(R Z5172 u106 106),Z942,Z942⟩,⟨Z1935,Z6080,Z1935,Z1935⟩,⟨Z2768,(R Z6868 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z282,(R Z4350 u86 86),Z282,Z282⟩,⟨Z1333,(R (R Z5321 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2198,(R Z6310 u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7279 u55 55),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z522,Z4904,Z522,Z522⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5489 u86 86) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R Z7480 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z614 u80 80),(R Z5036 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6662,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3719,(R Z7723 u55 55),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,(R (R Z5208 u86 86) u87 87),Z998,Z998⟩,⟨Z1972,Z6146,Z1972,Z1972⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),Z6986,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4448,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1358,(R Z5350 u84 84),Z1358,Z1358⟩,⟨Z2223,(R Z6340 u80 80),Z2223,Z2223⟩,⟨Z3208,(R Z7379 u55 55),Z3208,Z3208⟩⟩,⟨⟨Z550,Z4927,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z5527 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6542,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩,⟨⟨Z689,(R (R Z5073 u84 84) u86 86),Z689,Z689⟩,⟨Z1825,(R Z5845 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R (R Z6700 u55 55) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3765,(R Z7747 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z161,Z4215,Z161,Z161⟩,⟨(R Z1117 u24 24),Z5235,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2032 39),Z6204,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2994 u124 124),Z7088,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4567,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5397 u84 84) u106 106),Z1401,Z1401⟩,⟨(R u60 Z2248 60),Z6380,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3333,(R Z7436 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z568,(R Z4956 u86 86),Z568,Z568⟩,⟨(R u29 Z1567 29),(R Z5579 u87 87),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6578,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3596,Z7549,Z3596,Z3596⟩⟩,⟨⟨(R Z750 u47 47),(R Z5096 u86 86),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1845,Z5992,Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z6782 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3873,(R Z7792 u55 55),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,Z7801,(R u1 Z12 1)⟩,⟨Z776,(R Z5105 u87 87),Z776,Z776⟩,⟨Z1850,Z6002,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z6789 u55 55) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4229,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,Z5242,Z1165,Z1165⟩,⟨Z2041,Z6214,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7094 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z459,Z4583,Z459,Z459⟩,⟨Z1409,(R (R Z5418 u86 86) u87 87),Z1409,Z1409⟩,⟨(R u60 Z2254 60),Z6392,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3351,(R (R Z7443 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4964 u86 86),Z573,Z573⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2466,(R Z6588 u55 55),Z2466,Z2466⟩,⟨Z3635,(R Z7556 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4064 u86 86),(R Z7831 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5133,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,(R Z6044 u80 80),Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R Z6838 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4296 u84 84),Z244,Z244⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨Z2152,(R Z6278 u55 55),Z2152,Z2152⟩,⟨(R u60 Z3056 60),(R (R Z7201 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z499,(R Z4656 u106 106),Z499,Z499⟩,⟨(R u96 Z1445 96),(R Z5449 u86 86),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6430,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3434,(R (R Z7464 u55 55) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z594,Z4996,Z594,Z594⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,(R Z7628 u55 55),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4128 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,Z5185,Z962,Z962⟩,⟨Z1945,Z6094,Z1945,Z1945⟩,⟨(R Z2785 u86 86),Z6875,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4364 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R (R Z5330 u84 84) u87 87),Z1343,Z1343⟩,⟨(R Z2210 u47 47),(R Z6318 u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R Z7291 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z534,Z4911,Z534,Z534⟩,⟨(R u93 Z1488 93),(R Z5509 u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6517 u55 55),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R (R Z7487 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5049,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1813 u103 103),Z5774,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6673 u55 55),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3737,(R Z7731 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R Z5216 u86 86),Z1009,Z1009⟩,⟨(R u39 Z1978 39),Z6158,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2928 113),(R Z7012 u55 55),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4492,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1369,(R Z5358 u84 84),Z1369,Z1369⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7397 u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u29 Z1510 29),(R Z5546 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6552,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3563,Z7525,Z3563,Z3563⟩⟩,⟨⟨(R Z718 u80 80),(R Z5079 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3827,(R Z7768 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7808 u55 55),(R u65 Z21 65)⟩,⟨Z790,(R Z5110 u87 87),Z790,Z790⟩,⟨Z1854,Z6010,Z1854,Z1854⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6800,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z176,Z4236,Z176,Z176⟩,⟨(R (R Z1173 u24 24) u55 55),(R Z5251 u106 106),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z2067,Z6226,Z2067,Z2067⟩,⟨(R u60 Z3009 60),(R Z7159 u55 55),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z475,(R Z4596 u106 106),Z475,Z475⟩,⟨Z1413,(R (R Z5425 u86 86) u87 87),Z1413,Z1413⟩,⟨(R u60 Z2258 60),Z6406,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3357,(R Z7447 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z578,(R Z4970 u87 87),Z578,Z578⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5620,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2473,Z6604,Z2473,Z2473⟩,⟨Z3642,Z7581,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R Z7836 u64 64),(R u1 Z40 1)⟩,⟨Z907,Z5151,Z907,Z907⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u56 Z2738 56),Z6842,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z264,(R Z4332 u86 86),Z264,Z264⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2158,(R Z6292 u64 64),Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z7216,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z508 u106 106),Z4676,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1469 29),(R Z5468 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3455,(R (R Z7470 u55 55) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z601,Z5015,Z601,Z601⟩,⟨Z1751,(R Z5688 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,Z7707,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4136 u87 87),Z88,Z88⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5196 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1949,Z6114,Z1949,Z1949⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6887,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4399 u87 87),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1349,(R (R Z5338 u84 84) u87 87),Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z6326 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7299 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z542,Z4916,Z542,Z542⟩,⟨(R u93 Z1492 93),(R Z5515 u87 87),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6528,Z2329,Z2329⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5060,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1818,(R Z5797 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3756,Z7735,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4191 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z5223 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z6178,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u60 Z2958 60),(R Z7030 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4507,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1380,(R Z5376 u84 84),Z1380,Z1380⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨Z3317,(R Z7405 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z561,(R Z4943 u84 84),Z561,Z561⟩,⟨(R u93 Z1532 93),(R Z5554 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6562,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩,⟨⟨Z722,(R Z5086 u84 84),Z722,Z722⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6753,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3858,(R Z7772 u55 55),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R (R Z7814 u55 55) u64 64),(R u65 Z25 65)⟩,⟨(R (R Z803 u8 8) u32 32),(R Z5120 u106 106),(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1858,Z6018,Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),Z6811,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4256 u84 84) u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1261 29),Z5268,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6236 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7173 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z481,Z4604,Z481,Z481⟩,⟨(R u60 Z1422 60),(R Z5434 u86 86),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2273,Z6414,Z2273,Z2273⟩,⟨Z3375,(R Z7453 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z582,(R Z4977 u87 87),Z582,Z582⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5641,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),Z6612,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3652,Z7586,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u106 106),(R Z7841 u64 64),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),Z5159,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z6850,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4343 u86 86) u106 106),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1328,(R (R Z5317 u84 84) u86 86),Z1328,Z1328⟩,⟨Z2162,(R Z6306 u80 80),Z2162,Z2162⟩,⟨(R (R u60 Z3073 60) u64 64),Z7241,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨(R u29 Z1474 29),(R Z5476 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R Z7476 u80 80),Z3462,Z3462⟩⟩,⟨⟨Z611,Z5023,Z611,Z611⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3715,Z7718,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R Z5202 u84 84),Z992,Z992⟩,⟨Z1966,Z6134,Z1966,Z1966⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z6950,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),Z4431,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1355,(R (R Z5345 u84 84) u106 106),Z1355,Z1355⟩,⟨Z2220,(R (R Z6334 u55 55) u80 80),Z2220,Z2220⟩,⟨Z3205,Z7314,Z3205,Z3205⟩⟩,⟨⟨Z546,(R Z4923 u87 87),Z546,Z546⟩,⟨(R u93 Z1498 93),(R Z5523 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6538,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,Z7513,Z3530,Z3530⟩⟩,⟨⟨Z685,Z5067,Z685,Z685⟩,⟨Z1822,Z5809,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z6693 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,Z7742,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4199 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R Z5229 u87 87),Z1101,Z1101⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6194,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨Z2979,Z7084,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z4563 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5384 u84 84),Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z6374,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3323,(R Z7417 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z565,(R (R Z4952 u86 86) u87 87),Z565,Z565⟩,⟨(R u29 Z1564 29),(R (R Z5570 u87 87) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3591,(R Z7542 u55 55),Z3591,Z3591⟩⟩,⟨⟨Z741,(R Z5092 u86 86),Z741,Z741⟩,⟨Z1838,Z5986,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R Z6775 u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3864,(R Z7783 u55 55),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,Z7824,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5128,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R Z6026 u64 64),Z1862,Z1862⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6832,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4276 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,Z6268,Z2144,Z2144⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7194 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z488,(R Z4649 u106 106),Z488,Z488⟩,⟨(R u60 Z1429 60),(R Z5441 u86 86),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6422,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3413,(R (R Z7460 u64 64) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z588,Z4985,Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6628 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3674,(R Z7617 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R Z7847 u64 64),(R u65 Z64 65)⟩,⟨Z943,(R Z5173 u106 106),Z943,Z943⟩,⟨Z1936,Z6082,Z1936,Z1936⟩,⟨(R Z2781 u120 120),Z6869,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4351 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1336,(R (R Z5322 u84 84) u86 86),Z1336,Z1336⟩,⟨Z2199,(R Z6312 u80 80),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7282 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z524,(R Z4905 u84 84),Z524,Z524⟩,⟨(R u93 Z1484 93),(R (R Z5492 u86 86) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6510,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R Z7482 u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z616 u80 80),(R Z5037 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u39 Z1770 39),Z5759,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3721,Z7724,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,(R Z5209 u86 86),Z999,Z999⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6988 u55 55),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4451,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1359,(R Z5353 u84 84),Z1359,Z1359⟩,⟨Z2224,(R Z6342 u80 80),Z2224,Z2224⟩,⟨Z3209,Z7381,Z3209,Z3209⟩⟩,⟨⟨Z551,Z4928,Z551,Z551⟩,⟨(R u29 Z1506 29),(R Z5530 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3538,(R Z7518 u55 55),Z3538,Z3538⟩⟩,⟨⟨Z694,(R (R Z5074 u84 84) u87 87),Z694,Z694⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3767,Z7748,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4216,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1118 u24 24),Z5237,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6206,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7089,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5398 u84 84) u106 106),Z1404,Z1404⟩,⟨Z2249,Z6382,Z2249,Z2249⟩,⟨Z3335,(R Z7437 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z569,(R Z4957 u86 86),Z569,Z569⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5589,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2457 u47 47),Z6580,(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3613,Z7550,Z3613,Z3613⟩⟩,⟨⟨(R Z771 u80 80),(R Z5097 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1846,Z5994,Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z6783 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3874,Z7797,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z7803,(R u1 Z18 1)⟩,⟨Z778,(R Z5106 u87 87),Z778,Z778⟩,⟨Z1851,Z6004,Z1851,Z1851⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨(R Z167 u8 8),Z4231,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1170 u24 24) u55 55),Z5245,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u56 Z2042 56),Z6216,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3003 60),(R Z7124 u55 55),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z469,Z4584,Z469,Z469⟩,⟨Z1410,(R (R Z5419 u86 86) u87 87),Z1410,Z1410⟩,⟨Z2255,Z6394,Z2255,Z2255⟩,⟨Z3352,(R Z7444 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4966 u87 87),Z574,Z574⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5615,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2467,Z6592,Z2467,Z2467⟩,⟨Z3637,(R Z7560 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4068 u87 87),(R Z7832 u64 64),(R u1 Z37 1)⟩,⟨Z883,Z5136,Z883,Z883⟩,⟨Z1867,Z6046,Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z6839,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4306 u84 84),Z247,Z247⟩,⟨Z1310,(R Z5292 u106 106),Z1310,Z1310⟩,⟨Z2154,(R Z6280 u55 55),Z2154,Z2154⟩,⟨(R u60 Z3060 60),Z7206,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z502,(R Z4667 u106 106),Z502,Z502⟩,⟨(R u96 Z1451 96),(R Z5452 u86 86),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2298 45),Z6432,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3451,(R Z7465 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z595,Z4997,Z595,Z595⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z6640 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R (R Z7629 u55 55) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5193 u84 84) u86 86),Z982,Z982⟩,⟨Z1946,(R Z6100 u64 64),Z1946,Z1946⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z6879 u55 55),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z300,(R Z4371 u87 87),Z300,Z300⟩,⟨Z1345,(R (R Z5331 u84 84) u87 87),Z1345,Z1345⟩,⟨(R Z2211 u47 47),(R Z6320 u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7292 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z536,Z4912,Z536,Z536⟩,⟨(R u93 Z1489 93),(R Z5511 u87 87),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6518 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R (R Z7488 u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5057 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1814 u103 103),Z5777,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),(R Z6674 u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3738,(R Z7732 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4183,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u24 24),(R Z5217 u86 86),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1981 39),(R Z6168 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2933 113),(R Z7015 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4495,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1370,(R Z5361 u84 84),Z1370,Z1370⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7398 u80 80),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨Z558,(R (R Z4937 u84 84) u86 86),Z558,Z558⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5549 u87 87),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2359 109),(R Z6556 u55 55),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3564,Z7529,Z3564,Z3564⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5081 u84 84) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨Z2575,(R Z6744 u55 55),Z2575,Z2575⟩,⟨Z3829,Z7769,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7809,(R u65 Z22 65)⟩,⟨(R (R Z798 u8 8) u32 32),(R Z5113 u87 87),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1855,Z6012,Z1855,Z1855⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6801,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u72 Z178 72),Z4246,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨(R u72 Z2069 72),(R Z6230 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 Z3012 63),(R Z7163 u55 55),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z476,Z4599,Z476,Z476⟩,⟨Z1415,(R (R Z5426 u86 86) u87 87),Z1415,Z1415⟩,⟨(R u60 Z2259 60),Z6408,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3359,(R (R Z7449 u55 55) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z579,(R (R Z4972 u87 87) u106 106),Z579,Z579⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5623,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2475,Z6606,Z2475,Z2475⟩,⟨Z3644,Z7582,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R Z7837 u55 55),(R u1 Z41 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z5152,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6064,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2743,(R Z6847 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z267,(R Z4333 u86 86),Z267,Z267⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨Z2159,(R Z6294 u80 80),Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z7220,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4687,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1470 29),(R Z5471 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6442,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3456,(R Z7471 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z605,Z5016,Z605,Z605⟩,⟨Z1757,(R Z5691 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2512 113),(R Z6650 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R Z7708 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z5198 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),Z6911,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4403 u87 87),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1350,(R Z5340 u84 84),Z1350,Z1350⟩,⟨Z2217,(R Z6328 u80 80),Z2217,Z2217⟩,⟨(R Z3183 u61 61),(R (R Z7303 u55 55) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z543,Z4919,Z543,Z543⟩,⟨(R u93 Z1494 93),(R Z5516 u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6532 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3508,Z7495,Z3508,Z3508⟩⟩,⟨⟨Z671,Z5061,Z671,Z671⟩,⟨Z1819,(R Z5800 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3758,Z7738,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4192 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R Z5225 u87 87),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6180,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 Z2959 60),Z7039,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z406,Z4553,Z406,Z406⟩,⟨Z1382,(R Z5377 u84 84),Z1382,Z1382⟩,⟨Z2242,Z6365,Z2242,Z2242⟩,⟨Z3318,(R (R Z7410 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z562,(R Z4946 u84 84),Z562,Z562⟩,⟨(R u93 Z1533 93),(R Z5557 u87 87),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6564,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3574,(R Z7535 u55 55),Z3574,Z3574⟩⟩,⟨⟨Z724,(R (R Z5088 u86 86) u87 87),Z724,Z724⟩,⟨Z1835,Z5976,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6757,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3859,(R Z7775 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3946 u106 106),(R Z7819 u55 55),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5121,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,Z6020,Z1859,Z1859⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6812,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4260 u84 84) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1281 93),(R Z5270 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7177,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z483,Z4614,Z483,Z483⟩,⟨(R u60 Z1423 60),(R (R Z5436 u86 86) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,Z6416,Z2275,Z2275⟩,⟨Z3376,(R Z7454 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z583,Z4979,Z583,Z583⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6616 u55 55),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3656,(R Z7587 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R Z7842 u64 64),(R u1 Z45 1)⟩,⟨Z936,Z5160,Z936,Z936⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨(R u56 Z2750 56),Z6857,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4345 u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1329,(R (R Z5318 u84 84) u86 86),Z1329,Z1329⟩,⟨Z2189,(R Z6308 u80 80),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),Z7242,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z518,Z4703,Z518,Z518⟩,⟨(R u29 Z1475 29),(R Z5479 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R (R Z7478 u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z612 u80 80),Z5024,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1762 u106 106),(R Z5754 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2516 113),(R Z6658 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3716,(R Z7719 u55 55),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4163 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,(R Z5203 u84 84),Z993,Z993⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z6953,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4443 u106 106),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1356,(R Z5346 u84 84),Z1356,Z1356⟩,⟨Z2221,(R (R Z6336 u55 55) u80 80),Z2221,Z2221⟩,⟨Z3206,(R Z7349 u55 55),Z3206,Z3206⟩⟩,⟨⟨Z547,Z4924,Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R Z5525 u87 87) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6540,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3531,Z7515,Z3531,Z3531⟩⟩,⟨⟨Z686,Z5068,Z686,Z686⟩,⟨Z1823,(R Z5838 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R Z6696 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,Z7743,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z139,Z4203,Z139,Z139⟩,⟨Z1114,(R Z5230 u87 87),Z1114,Z1114⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨Z2990,Z7085,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z420 1),(R Z4564 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,(R Z5385 u84 84),Z1395,Z1395⟩,⟨Z2246,Z6376,Z2246,Z2246⟩,⟨Z3325,(R (R Z7419 u55 55) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z566,(R Z4953 u86 86),Z566,Z566⟩,⟨(R u29 Z1565 29),(R Z5572 u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2448,Z6574,Z2448,Z2448⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩,⟨⟨(R Z747 u47 47),(R Z5093 u86 86),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1839,Z5988,Z1839,Z1839⟩,⟨(R u113 Z2604 113),(R Z6779 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3866,(R Z7787 u55 55),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R Z7826 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5129,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R Z6028 u64 64),Z1863,Z1863⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4277 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R Z5278 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R Z3051 u127 127),(R Z7195 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z491,(R Z4651 u106 106),Z491,Z491⟩,⟨(R u60 Z1433 60),(R Z5445 u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6424,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3417,(R Z7461 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z589,Z4986,Z589,Z589⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5667,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z6630,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3675,(R Z7619 u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R (R Z7851 u55 55) u64 64),(R u65 Z65 65)⟩,⟨Z957,(R Z5176 u106 106),Z957,Z957⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6870 u55 55),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4352 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1337,(R (R Z5325 u84 84) u86 86),Z1337,Z1337⟩,⟨Z2203,(R Z6313 u80 80),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7286 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z528,(R Z4906 u86 86),Z528,Z528⟩,⟨(R u93 Z1485 93),(R Z5494 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3471,(R (R Z7484 u55 55) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z617 u80 80),(R Z5040 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1789,(R Z5768 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6666,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,(R Z7726 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4168,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1003,(R Z5212 u86 86),Z1003,Z1003⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R u49 Z2901 49),Z7007,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4452,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1360,(R Z5354 u84 84),Z1360,Z1360⟩,⟨Z2225,(R Z6344 u80 80),Z2225,Z2225⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7384 u55 55),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z554,(R Z4930 u106 106),Z554,Z554⟩,⟨(R u29 Z1507 29),(R Z5542 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z6546,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3540,(R Z7521 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z695,(R Z5075 u84 84),Z695,Z695⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z6706 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3773,(R Z7755 u55 55),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4219,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1119 u24 24),Z5238,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2035 39),Z6208,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7091 u55 55),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4569,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5401 u84 84) u106 106),Z1406,Z1406⟩,⟨(R u60 Z2250 60),Z6384,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3337,(R Z7438 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z570,(R (R Z4959 u86 86) u106 106),Z570,Z570⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5593,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6582,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3620,(R Z7551 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z772 u80 80),(R Z5100 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z6784 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30177 ok30177)
