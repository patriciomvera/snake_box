import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36683 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3522875) (lf 1062963868517204048) (lf 548869)) (node (lf 990895282651873420) (lf 17046683715) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 7822239236948668891180) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1071964473856475204) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046897673) (lf 1143993478645645328) (lf 7046897673) (lf 7046897673)) (node (lf 1035945575462789314) (lf 7822284277342989189172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651750) (lf 9371909843336049639448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407054918) (lf 14227767372) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662549) (lf 91270471270436) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447000599) (lf 12080930868) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 139648446742556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 891797948303196180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3285391) (lf 130857722298476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 6715317483540607893520) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1144008871808434220) (lf 17114325175) (lf 17114325175)) (node (lf 15101296848) (lf 5239505895649074839560) (lf 15101296848) (lf 15101296848))) (node (node (lf 24740957888523) (lf 3359103) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 6715326495137909162008) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 9371909858729212428340) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 936825693676175372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316510998665) (lf 1144003926019784732) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215908654132681342992) (lf 774704902915325980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027391120) (lf 698134917183275016) (lf 14027391120) (lf 14027391120)) (node (lf 13798732086116386390102) (lf 135251071254566) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 6715425577628246376478) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 13288562758) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3408145) (lf 8781532974780047196196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 6715389541134645952528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304816) (lf 7896026214343152943150) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 954842291477438480) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 6715398552731947221016) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 9371900852629469298742) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639370194860933196) (lf 130851414065166) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 810733699934355484) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372058511608756486326) (lf 15570108472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007679) (lf 8265006123018195828766) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 1044931877552980016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 7046750245) (lf 98965710602256) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 7896161322331974303790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 792708304966385672) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 9371765728147973521432) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 738671706507608084) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136316053) (lf 13087637548) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 105563585773596) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 85221547114508) (lf 1761367) (lf 1761367)) (node (lf 70927023792239) (lf 130855172161606) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 253979) (lf 14227767363) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 1044931880975925296) (lf 1810589) (lf 1810589)) (node (lf 3440943) (lf 129749620555832) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1071971069114302544) (lf 1106053)) (node (lf 10551960965571011592206) (lf 6346364587667236257808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 864785691555921964) (lf 4228309039) (lf 4228309039)) (node (lf 70925010313305) (lf 1044943975603830854) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154485291) (lf 123154966773776) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 9371810779537410097204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398541) (lf 85767007789084) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 6420178592157042720796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 15033172044) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 114360215797796) (lf 2007269) (lf 2007269))) (node (node (lf 100615582834835) (lf 900819985864613942) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 7822194193255813709854) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 10403102742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 117659287601196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 827459) (lf 78074452492296) (lf 827459) (lf 827459))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 7895918115857467949080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 936825696897597452) (lf 15638257865) (lf 15638257865))) (node (node (lf 792713258540826760) (lf 810734798842003486) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 94568469331996) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 108863462883376) (lf 17114783987) (lf 17114783987))) (node (node (lf 7895918115861830975622) (lf 963875879145463872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 9371756724247253647390) (lf 3825655833) (lf 3825655833)) (node (lf 1007709) (lf 720923) (lf 1007709) (lf 1007709)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 7895990173451506008088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 9371954895824997842998) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 8781442890692871716878) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 864785697394393132) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 698136016963354636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2015476) (lf 1048632) (lf 2015476) (lf 2015476))) (node (node (lf 10330573028832560988180) (lf 116561319460940) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548467) (lf 109961766567966) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 936845485422542896) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 3825524745) (lf 7822239221555506102288) (lf 3825524745) (lf 3825524745)) (node (lf 1026937276696404162) (lf 117659421818926) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 1044909887320424456) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 954846689523949592) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943849737030778894) (lf 8265006119719660945432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 117660629778496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990771) (lf 8560036929110215540756) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 11677319203) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 954848888547278876) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254295) (lf 85221547442188) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457101795695841518534718) (lf 130855843250256) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 14362001443) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 8264925065921484406828) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 107762541953080) (lf 8523620447) (lf 8523620447)) (node (lf 3326257) (lf 936856480538820676) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 7822104113566684741648) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695256) (lf 1044949473161969744) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 6420169582758764707864) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 963869282075770932) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 114358605185036) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750792) (lf 954870333855924252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189365777) (lf 711654508132024348) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223433) (lf 123159530176596) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 135250937036836) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171548823) (lf 1008906378532118582) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 6641611579735509680158) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 11812429872) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 6715326490739862650896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 6715425586424339398702) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876611) (lf 6124985639985762959368) (lf 876611) (lf 876611))) (node (node (lf 81000833945388945089052676) (lf 684626312694005776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 6715389545532692463640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135164195684672269221896) (lf 9371810780636921724982) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 91268994875406) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248239752) (lf 954849988058832926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995960976) (lf 7084333436405832597532) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309215443) (lf 85221278416904) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 129754184122416) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551422750854) (lf 13087801408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 7896026205547059920926) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 15838961772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375389) (lf 882796792335859750) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1543626759) (lf 1543626759)) (node (lf 819750800901554310) (lf 783705505100316688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 9371810776238875213870) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 738665109437841416) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 734172511369134104) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7822230218754297856024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 7896107289032050409536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735147) (lf 9932570644) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108257235091) (lf 107213927055404) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 7822239228152575868956) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 127556503011396) (lf 1040507) (lf 1040507))) (node (node (lf 84122707067016) (lf 622659) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 1144001175227039774) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 1071953475720118320) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1677860873) (lf 3162467) (lf 1677860873) (lf 1677860873)) (node (lf 3288637449) (lf 7822284257551779889168) (lf 3288637449) (lf 3288637449)) (node (lf 1026937276495052932) (lf 7084369478396991160372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 891787498916200456) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 1008913529116033048) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524477583) (lf 7896107267041817853976) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 139650862661696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986896947) (lf 10066788374) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 1144000075715411996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 792718756098211854) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 15570108504) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10478164998020038606868) (lf 1144031964036055126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 7084360466799689891884) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 127553751547960) (lf 6376054815) (lf 6376054815)) (node (lf 3473717) (lf 1062957271447437380) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 5829873768000938803216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 954857684640301100) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1062977065811017832) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 85772107743256) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 8265096207105371308084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 135249326424076) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 1008892084880957468) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477613) (lf 6420241642551826022428) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 139652339056726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443416757) (lf 107763280150566) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986125593821334) (lf 7895990176750040891422) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 13153894427) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 1044925280483213348) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 86871082516496) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664571351088) (lf 9371756733043346669614) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925349) (lf 96766150443016) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 864780748316999696) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 7895981166252251250712) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 12214435894) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 108861181181966) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 85221278679048) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 13153894456) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 109964249628744) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 7379562407478526738462) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1048699) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 1071947978161979430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 6715425569931664982032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 963865983540887598) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 747672308692598792) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080497675) (lf 783709901133471768) (lf 2080497675) (lf 2080497675)) (node (lf 61026184060971) (lf 819738700165857304) (lf 61026184060971) (lf 61026184060971)) (node (lf 128656485138570) (lf 963875879145537600) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203773485231) (lf 9932832788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 963877534184423468) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 864776895462899740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990909030104334484) (lf 891797947766325260) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16376365244) (lf 13154385988) (lf 16376365244) (lf 16376365244))) (node (node (lf 10268885128) (lf 963886874261880899) (lf 10268885128) (lf 10268885128)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 96767425577008) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 114355115524152) (lf 3457325) (lf 3457325)))) (node (node (node (lf 84122371432583) (lf 3211625) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046733833) (lf 7822320286348798918672) (lf 7046733833) (lf 7046733833)) (node (lf 127008023060679) (lf 8264961099116549947444) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1062924286098604040) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 1143997876692082712) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 7896161310237346398232) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436399631) (lf 9371909869724328706120) (lf 5436399631) (lf 5436399631)) (node (lf 1108019665060905138) (lf 130851950936086) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 17044108140563) (lf 954862082686738484) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772698647) (lf 9371900838335818137628) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 1071941932995690510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 1048664) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 936856485035114564) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1071971067906162768) (lf 548871)) (node (lf 8117414155484147122316) (lf 17047249022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 7896026213243641315372) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 107760730464324) (lf 17114587295) (lf 17114587295))) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920724719606016802824) (lf 116557896908816) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 963880284776317062) (lf 7896071253637961613364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 6493893502061884063756) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398543) (lf 900805692213452828) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781442908838841073806) (lf 123155503644696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322848423588385046542) (lf 1144030862041055308) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662517) (lf 96768029491236) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 936833944576983060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 135255768875116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7084252365015470014480) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 76974940848136) (lf 843877) (lf 843877))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 7084261376612771282968) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 123157382692916) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 76971719983116) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 1144000075715338268) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 7822194192156302082076) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097808) (lf 698136016694919176) (lf 15034097808) (lf 15034097808)) (node (lf 13798732086116386258998) (lf 11141120038) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782210711) (lf 954868679756505152) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 7084360459103108497438) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 13959299099) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 891802892078989348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 7084324422609508073488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953567408) (lf 100067235512366) (lf 12953567408) (lf 12953567408)) (node (lf 1990887) (lf 9127526408) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 963859940119330832) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 7084333434206809341976) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 135249460641806) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 783720904101576748) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308953267) (lf 7822230220953321111580) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1107970729612066824) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896681) (lf 15972810808) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945329673) (lf 1144024264971190339) (lf 48929945329673) (lf 48929945329673)) (node (lf 417835) (lf 105563719991326) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 882802289893998640) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 3825606695) (lf 9371756716550672252944) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 7674638242969750470664) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 900809545872900120) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 864774696439644184) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663150) (lf 738671708655091732) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339626117) (lf 878301994572759086) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 9371810766343270563868) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 1044920335097200652) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634747998) (lf 135253218738246) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1286299) (lf 14228676692) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1062946279485440048) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 8590655544) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1062977062656868440) (lf 1138821)) (node (lf 10551960982613777399830) (lf 6641512492847125954576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 7822284272944942678060) (lf 4228309023) (lf 4228309023)) (node (lf 70925010280529) (lf 1071965573368102982) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 900803497552822404) (lf 3195253) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 139647641436176) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7896107282434980642868) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 107212853313564) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 6641539521041959993372) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 17046683724) (lf 5436448841) (lf 5436448841)) (node (lf 2007253) (lf 127554355527716) (lf 2007253) (lf 2007253))) (node (node (lf 118207768879251) (lf 100060658950198) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 7895981169550786134046) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 85222217941014) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 16509829238) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 9371648630159615164432) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 6493893499862860808200) (lf 827427) (lf 827427))) (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421184014633310388236) (lf 86871619387416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333810761) (lf 7896071254737473241142) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 1062926485121859596) (lf 15638241481) (lf 15638241481))) (node (node (lf 936828446616682632) (lf 819741998096760862) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995961004) (lf 9371720694350722990108) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 114361021104176) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551489900690) (lf 12885426211) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 7084369466302363254814) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1269848) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 936839987327336486) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 9371720687753653223440) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315))) (node (node (lf 774704907479523466) (lf 9664225296) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 95667712540696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 139650191573046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 1071934784022183950) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 900814488306475052) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 9371756723147742019612) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 698139315498287116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510779624) (lf 108864805060676) (lf 16510779624) (lf 16510779624))) (node (node (lf 10330573028832560988168) (lf 117653516156995) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 954849988058906654) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 792724804284579878) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 8560226095687728234544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 7046897703) (lf 100065222246416) (lf 7046897703) (lf 7046897703)) (node (lf 954873085387358340) (lf 9371909855430677545006) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 954870333587488792) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 105563317338136) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 9371909865326282195008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 81372450848788) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 11678277678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574692) (lf 963856087936237596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003847) (lf 698139315632504846) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204243271902) (lf 134154378182736) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 108862053597240) (lf 6510338079) (lf 6510338079)) (node (lf 3277107) (lf 8560226106682844512324) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 7895891089861657165840) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 900814488574951468) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695248) (lf 1062963871671484496) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 15772016811) (lf 6715317487938654404632) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 12080218164) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605734408) (lf 963859940924637212) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 4362477615) (lf 4362477615)) (node (lf 5436416017) (lf 9371954912317672259668) (lf 5436416017) (lf 5436416017)) (node (lf 16443416757) (lf 11006902308) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615582834823) (lf 12214255651) (lf 100615582834823) (lf 100615582834823)) (node (lf 855784546461073558) (lf 6715398556030482104350) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 11812167728) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 882795691481956388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 7084261372214724771856) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 7084360467899201519662) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 82472499068936) (lf 942147) (lf 942147))) (node (node (lf 81000834017446539126980612) (lf 878285499884830736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 109963377180726) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 96766553096206) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 783712102170083356) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 130853695766576) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 8264961087021922041886) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 15973179502) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 8781532975879558823974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3293529) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 7822203192758487072784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 900815588086579246) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 738665111585325064) (lf 1597603) (lf 1597603))) (node (node (lf 25840603766799) (lf 702645109250031640) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 98966247473176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 630859) (lf 109964048269376) (lf 630859) (lf 630859)) (node (lf 69826438324271) (lf 107762072190996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626131) (lf 954857684640227372) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 7896026204447548293148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 792718755963994124) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443613405) (lf 130855037943876) (lf 16443613405) (lf 16443613405))) (node (node (lf 84122707067016) (lf 1597516) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564827) (lf 116558836432926) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701)) (node (lf 3375405) (lf 107758045659192) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046832165) (lf 105562780467216) (lf 7046832165) (lf 7046832165)) (node (lf 1630279) (lf 819754093328646196) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908614) (lf 10939990040) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221927) (lf 954846689524023320) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 13422395464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 108861718052886) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 878301994975412276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319459988) (lf 7896161312436369653788) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151174) (lf 85221681070094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148553160883421374) (lf 15972810840) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164998020038606860) (lf 1144031961552699459) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 810742496027377708) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 130852286480440) (lf 1040479) (lf 1040479)) (node (lf 3359031) (lf 1071964470836396100) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 6346382602065745772560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 963864884029259820) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 127551939764328) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 9371648634557661675544) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 116560312827956) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 9396289548) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 10940022812) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 6641602571436743295004) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 139653010145376) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705544077493) (lf 114360350015526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532435) (lf 1144014369366499382) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220062870) (lf 8264925058224903012382) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972287513) (lf 13154607172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 1071946878650089508) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 9371657637358869921808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304816) (lf 7084369475098456277038) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 9127264264) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 864770297789153296) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 94568200896536) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1144014369366573110) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458493610) (lf 114358739402766) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 9371729701549977747484) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610195) (lf 1044920334828765192) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421719) (lf 13288128568) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759301641) (lf 954873085252239432) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007677) (lf 864777994974527518) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 1071947979370119206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 10134560903) (lf 10134560903)) (node (lf 3288653861) (lf 7084360451406527102992) (lf 3288653861) (lf 3288653861)) (node (lf 55531042086981) (lf 1008901980485681198) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 7674593206973476683784) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 878297595049787416) (lf 3154370575) (lf 3154370575)) (node (lf 26941189316623) (lf 7822239225953552613400) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 12885524544) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 130851816718356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 1008900885470511148) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 7822284264148849655836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 936825693675937804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15839494332) (lf 114362497499206) (lf 15839494332) (lf 15839494332))) (node (node (lf 10268868744) (lf 963886881576763476) (lf 10268868744) (lf 10268868744)) (node (lf 855787295240175770) (lf 123155906297886) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 882802294390292528) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 1044949469739221048) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825606665) (lf 109960827043856) (lf 3825606665) (lf 3825606665)) (node (lf 118210990497927) (lf 100067638165556) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1071931485487562760) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 1144021517937393688) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 116558433779736) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747471) (lf 139651399532616) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 135249997512726) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140551) (lf 954870335466537012) (lf 17044108140551) (lf 17044108140551)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 10403086356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 129757942218856) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 15033983072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548461) (lf 9371756731943835041836) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 107758045659163) (lf 17114603743) (lf 17114603743)) (node (lf 3391803) (lf 1044943972181147718) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548883) (lf 3375425) (lf 1107999865461997648) (lf 548883)) (node (lf 1302559) (lf 5756068777307456864272) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 100067101294636) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621446814) (lf 936857584546742342) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 684626317392527492) (lf 3342701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786848202788) (lf 9371900831738748370960) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1035937878814244998) (lf 8265006135112823734324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 7674485122781442850828) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 900827138327379996) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 139648178307096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407054862) (lf 14362001484) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662549) (lf 11006312484) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546404981246148614) (lf 13087703092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 85222083985428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 702640711807500304) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 116559775957036) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 6493884492663606050824) (lf 876645) (lf 876645))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 711652309108768792) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 139650057355316) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 882782498684698636) (lf 7047258185) (lf 7047258185))) (node (node (lf 114910844559501) (lf 1144021518205829148) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 7895981168451274506268) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329702032) (lf 698139315229851656) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798700558169410289718) (lf 11811618864) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145159) (lf 954870336271843392) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 810734799445983262) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 13959913552) (lf 761939) (lf 761939)) (node (lf 3490065) (lf 1044925280483475492) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 774698305845559312) (lf 1368103) (lf 1368103)) (node (lf 12953551024) (lf 9371765740242601426990) (lf 12953551024) (lf 12953551024)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 963849490866397200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 783709903146827800) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 9371909859828724056118) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860736556) (lf 9530507278) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 29139004497941) (lf 878297596391964716) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 85221279006728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 16375513144) (lf 16510779624) (lf 16510779624))) (node (node (lf 48932092846101) (lf 116559171977292) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558540946620442) (lf 9371810767442782191646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 8781532981377116962864) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 3288653833) (lf 7084369458605781860368) (lf 3288653833) (lf 3288653833)) (node (lf 97926681115943859833552900) (lf 116559910174766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8560081958509419560968) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938927759) (lf 900803493190197272) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 7822284261949826400280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017630382) (lf 7231871355800711905300) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 900805692481929244) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 1062934733606715404) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634616894) (lf 13288603718) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302683) (lf 1144030862041055299) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 783720898263105580) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1071953475719790619) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 7674737355146901635140) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1099009159552991342) (lf 1204357)) (node (lf 10551960982613777399822) (lf 7379382255796850196496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 7896071249239915102252) (lf 8523341879) (lf 8523341879)) (node (lf 106390194929471084095537232) (lf 108860242092102) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900803498022609030) (lf 3228021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234443) (lf 5829873772398985314328) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389073414974177288) (lf 954852741669879836) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 117661971955796) (lf 6510223437) (lf 6510223437)) (node (lf 2007221) (lf 129753378816036) (lf 2007221) (lf 2007221))) (node (node (lf 87421443301511) (lf 954863182198366262) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 94568603549726) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 11007123492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 747687701855387684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 3557138469) (lf 6346391609265000529936) (lf 3557138469) (lf 3557138469)) (node (lf 70922862534705) (lf 123156845821996) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183))) (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 9371657641756916432920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852041) (lf 8265006136212335362102) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 81373390077966) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674638247921714299016) (lf 900806791725080606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318457409680) (lf 6641611578635998052380) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309199059) (lf 747682759421771784) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 11811881008) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 819741998700740638) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 1007704) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 91265371144230) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 6641611572038928285712) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 9127854088) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 13087408144) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 9371729699350954491928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 900825483691229248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 82473304375316) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321931657363) (lf 94563100622883) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 10403020812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2015464) (lf 114362363281476) (lf 2015464) (lf 2015464))) (node (node (lf 10330573028832560971784) (lf 123151745384515) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 963857187447865374) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 91269867438118) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 9002947953457562779696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 9371765723749927010320) (lf 7046750217) (lf 7046750217)) (node (lf 1026930679425286276) (lf 123156980039726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 882780299661443080) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 963859940656201752) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524510351) (lf 9371810764144247308312) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 123158187999296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852679251) (lf 90170020102166) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822122132367603810436) (lf 11677491246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675319574676) (lf 1008892084881031196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 47834326425623) (lf 738675560569667598) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 135253889826896) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 9371729710346070769708) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 114359611818040) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 936856483223175236) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 83572547584016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 7896107278036934131756) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450662480) (lf 130852286480472) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 7084252369413516525592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 1144013269854945332) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 129751768203276) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 963856087936163868) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719377) (lf 86871887822876) (lf 3288719377) (lf 3288719377)) (node (lf 6510223377) (lf 139652204838996) (lf 6510223377) (lf 6510223377)) (node (lf 16443547861) (lf 96768163708966) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 12215148598) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989974220161190) (lf 7084333437505344225310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106505241) (lf 1269816) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 891802890870915108) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 711647911062257680) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 7896017207143898185774) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098436) (lf 774708755769425936) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577771) (lf 774702703892070424) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 954863182198439990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 9529917454) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 963877533244899358) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 891797947497889800) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 135251742343216) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1144019866924638272) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 100066161770526) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 891803991590617126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 95667175669776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 8560027915313891016712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080514063) (lf 711652308504789016) (lf 2080514063) (lf 2080514063)) (node (lf 1433647) (lf 9371756720948718764056) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 9371846814931498893376) (lf 876619) (lf 876619)) (node (lf 69826438291503) (lf 108861583835156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 954870334929666092) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 100066027552796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 85221546852364) (lf 134704470204565) (lf 134704470204565)) (node (lf 16376496348) (lf 134153572876356) (lf 16376496348) (lf 16376496348))) (node (node (lf 10268885140) (lf 139648916504652) (lf 10268885140) (lf 10268885140)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 1071964470836232248) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899151881) (lf 3309923) (lf 4899151881) (lf 4899151881)) (node (lf 3825508361) (lf 9371810759746200797200) (lf 3825508361) (lf 3825508361)) (node (lf 5839069255) (lf 7822239241346715402292) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 10201096216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 10201169944) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436432455) (lf 116561655005256) (lf 5436432455) (lf 5436432455)) (node (lf 16443662515) (lf 114359276273686) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 900818886352986164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 8265096193911231774748) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 882790748645785614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70927023611969) (lf 16375513176) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 85837127663780156267462668) (lf 1144031966183538774) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 778271) (lf 10402922552) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 107760730177604) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 6420169578360718196752) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1008900880974053420) (lf 12819292335) (lf 12819292335)) (node (lf 15101313244) (lf 1071986464089030764) (lf 15101313244) (lf 15101313244))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 9371900851529957670964) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 738667308461096972) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 10469531676) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 6715389547731715719196) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 85221278965768) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 105564055633984) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 13154345028) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 1098968476816965668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 6420241635954756255760) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304816) (lf 819750794793762862) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720901) (lf 79169938022416) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 9371720692151699734552) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 7896161326730020814902) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9530179598) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 6715425576528734748700) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1062934733338279944) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310323415) (lf 13959299128) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48929945346057) (lf 963880282359513160) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 7822284265248361283614) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 792723704772952100) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 936845484885475376) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 3825524773) (lf 810727102864588816) (lf 3825524773) (lf 3825524773)) (node (lf 46734412128261) (lf 11677564974) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 747672310840082440) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 810731500307120152) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 7896026202248525037592) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 1144019866924712000) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017663206) (lf 134150351650836) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516071190661) (lf 11544059948) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 936833944040112140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134156258083004) (lf 13288276038) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269787) (lf 1008922871206674499) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9371954882630858309662) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 891809493645049904) (lf 1810645) (lf 1810645)) (node (lf 3359023) (lf 114357799878712) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897713) (lf 954842291477512208) (lf 7046897713) (lf 7046897713)) (node (lf 127007083520135) (lf 9371765743541136310324) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 8707908112678497615880) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 711654507528044572) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384938639) (lf 9371900836136794882072) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698375) (lf 963886874261880908) (lf 7449698375) (lf 7449698375)) (node (lf 1675403390463279156) (lf 10067378198) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 30238650343447) (lf 963869282075697204) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 9371909845535072895004) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 747682760227078164) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 130857453863016) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1144037459110920259) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548445) (lf 7084369473998944649260) (lf 1548445) (lf 1548445)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 1062958370959065158) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1062963869859545168) (lf 77978150488493595035746308)) (node (lf 10551816850382935736334) (lf 5829855753602429288464) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 9371765739143089799212) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 108862053744710) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 81373255860236) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 89620667269148) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 6346391615862070296604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407022094) (lf 1144031961552699468) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662517) (lf 108862657576996) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 1144013272338382900) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 774706002426953758) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1071941933398343700) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3449251) (lf 15972958318) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 7822122127965194256400) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 7674476113383164837896) (lf 942181) (lf 942181))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 7822131139562495524888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 864791189114060854) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 936825694213242892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114910844559497) (lf 878296495940796446) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783057) (lf 8264916049926136627228) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 698140414741495816) (lf 1728595) (lf 1728595)) (node (lf 13798732086115580952630) (lf 107763951239216) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6715326495144419672198) (lf 963875884313002048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 98966650126366) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 13959651408) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 792724797640802342) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 3691372583) (lf 7822194185559232315408) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 864786791067549742) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 702640716170477700) (lf 1008895936393117712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 7822203197156533583896) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 123157516910646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639370194458083372) (lf 7674638246268285353998) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 46731190542357) (lf 878300894926897196) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 74775381630984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510779624) (lf 16509747256) (lf 16510779624) (lf 16510779624))) (node (node (lf 48932092846089) (lf 116553870311491) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 900806791993557022) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 1062939682415673380) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522847) (lf 891809489148756016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 7046832167) (lf 819734302119346192) (lf 7046832167) (lf 7046832167)) (node (lf 117111478853765) (lf 9371900848231422787630) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 936823494652919816) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 83567984533528) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 747678907909849108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136348821) (lf 954870335063883822) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1071941932861472780) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457138711704186097745982) (lf 13959364688) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7822203208151649861676) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1071953478740197424) (lf 794719) (lf 794719)) (node (lf 3522863) (lf 891820484265033796) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 684626313297985552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 105564659515436) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 114359611883600) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3277173) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772000427) (lf 6346382606463792283672) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 954862082686812212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 9395699724) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750796) (lf 954848888547205148) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416622125) (lf 7084261378811794538524) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448785) (lf 9371909876321398472788) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 130852890460196) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985504407) (lf 954870335600754742) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 9371720695450234617886) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 11141341222) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 747687704002871332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 6778429477) (lf 6641539514444890226704) (lf 6778429477) (lf 6778429477)) (node (lf 11806208975238779568176) (lf 139649520484396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 81372987424776) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 734170311808974864) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 6641602569237720039448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 105565330604086) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 90169483231246) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256136) (lf 86866519416862) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 864788446912544912) (lf 6715398554930970476572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 792718755695558664) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 127555160834096) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551489900678) (lf 12885450816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 7822239229252087496734) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 15570526312) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 1044926379994841126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 6715398548333900709904) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 774704907479523460) (lf 1143993478645571600) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709976289488486540) (lf 7084360455804573614104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 7822320312737077985344) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 94568939356204) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 819740899189112860) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 738675560435449868) (lf 134704470319301) (lf 134704470319301)) (node (lf 1999080) (lf 13154058308) (lf 1999080) (lf 1999080))) (node (node (lf 84122774184073) (lf 1335372) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 10603823134) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 936845488106897456) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 3825606693) (lf 864770298393133072) (lf 3825606693) (lf 3825606693)) (node (lf 8412670170696942895236) (lf 139649654702126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477))) (node (node (lf 783705509597364358) (lf 963853888912908312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155303) (lf 7822320290746845429784) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986896979) (lf 96767089967126) (lf 7986896979) (lf 7986896979))) (node (node (lf 7822230220957885309074) (lf 1144009973803499566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 10469605404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426781003799) (lf 747682759824424974) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204243140798) (lf 13959692368) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10478164980977407000588) (lf 14362894422) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 6715425585324827770924) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 10402594872) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 1044942872669519940) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 9371630615761105649680) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 109962706092076) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976316444752) (lf 8590942296) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 702645109854011416) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 7896161325630509187124) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 130851279847436) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 963877533110681628) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622097) (lf 9371657643955939688476) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 123159664394326) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 11140530214) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 783713201681711134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332425) (lf 1007672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 90165859516452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 7822131135164449013776) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705568816) (lf 98967723868206) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 783715955024183312) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 7822194189957278826520) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 963870381587398710) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 107761669537806) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 1008893184392585246) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 7895990175650529263644) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 936833943771676680) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 11812208688) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 109956263641155) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 9371765731446508404766) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1269888) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1044926379995103270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 9371729694952907980816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 954858784151928878) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 774708756306296856) (lf 3154255887) (lf 3154255887)) (node (lf 26941189349415) (lf 7084369463003828371480) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 954868679756578880) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 114359142055956) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657349) (lf 963864884029186092) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 9371765730346996776988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 882790748511567884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16376496316) (lf 135253084520516) (lf 16376496316) (lf 16376496316))) (node (node (lf 84122707067016) (lf 139646433067075) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 117658348077086) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 108857557303352) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046897701) (lf 900799095412162576) (lf 7046897701) (lf 7046897701)) (node (lf 98531217821732469624815622) (lf 7896026217641687826484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1044909887320686600) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 1143997876692156440) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747527) (lf 117661166649416) (lf 7449747527) (lf 7449747527)) (node (lf 16577880243) (lf 10067050518) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 98961147322420) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 116558702215196) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 1044920335231418382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 16509747288) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 7896017206044386557996) (lf 1548469) (lf 1548469)) (node (lf 8523603999) (lf 891820488761327684) (lf 8523603999) (lf 8523603999)) (node (lf 3506487) (lf 1071964472044535876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 6641530507245635469328) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 11543347244) (lf 12819292319) (lf 12819292319)) (node (lf 15101313232) (lf 1108016360619688046) (lf 15101313232) (lf 15101313232))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 6641539518842936737816) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 117659824472116) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 13087506460) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477585) (lf 7084324429206577840156) (lf 4362477585) (lf 4362477585)) (node (lf 15034097864) (lf 108862054031430) (lf 15034097864) (lf 15034097864)) (node (lf 69826975031351) (lf 130853024677926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 105558217089088) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 9371729702649489375262) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 13288824902) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293453) (lf 882795692824231972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 6641602564839673528336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953567420) (lf 7822239238048180518958) (lf 12953567420) (lf 12953567420)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 954852740864573456) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 6641611576436974796824) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162339885) (lf 127552879132686) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7748434236364146507923) (lf 1144001175226966046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1071941932593037320) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 720952) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846103) (lf 13422362691) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 7896071241543333707806) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 90170355810340) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 96762929283120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 2617548809) (lf 7822230214356251344912) (lf 2617548809) (lf 2617548809)) (node (lf 97926090784102505085681668) (lf 1144009971320061998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387275) (lf 819738699561877528) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 100065759117336) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 7896161332227578953792) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 135249863294996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 11543273516) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 8265006121918684200988) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 936825696562053132) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 14228414548) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 139648580960286) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 936845489918836784) (lf 14832803997) (lf 14832803997)) (node (lf 3408175) (lf 127550328864824) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046832137) (lf 9664299024) (lf 7046832137) (lf 7046832137)) (node (lf 127008023044231) (lf 864790089602433076) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 5460875833932270125068) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 774708756574732316) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 117657945423896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449665551) (lf 1008922871206674508) (lf 7449665551) (lf 7449665551)) (node (lf 2007283) (lf 82471962738710) (lf 2007283) (lf 2007283))) (node (node (lf 47830836387863) (lf 963877534721294388) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 123155772080156) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 85222083723284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260675) (lf 135255500439656) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873428) (lf 17046986878) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 819749695282135084) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1062957274601717828) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 8707908146763358076998) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p36683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157e01c80848abb15742da855e8c4f1504019859f109e214c44e8861102a225c23186270e49455e39c858488df113c23748138bbe07f231cc6390dc11ea601985410266118c0c2881311361ea28aac44f008611b28a9c6af0d85454617890aca29f19143238024a29b065c0ec514b8d621b748a4c7290ca9451e25a86ac90e722744398634a28b218444b4257844a095a8a1c01b0199450635886cca27f1ac4370513d8f4a1efa393c29307b51c8e0fb81728c5b1c9c3168722a2771124343856508ed44e617990aca26f109c3018216a26b0b0c06450e9888e199429f84628b0f114425b90e88b0b16142dd8586a10b01ac84251338a56160a3cbc54108c51b8e22786e2873721843cb439987320f3c1cd5131806e045487d512f801206a2240c451090144b644387aa86e70194242436f86e60f241b7512b8bf2186a837c06b20dd44a60c886010b05449e0ad85df0ab51c8631a872110e6227444851258b66448e210876e835f06bc76881c31e7d06be0e081c71db106ae0d780150355448639990aea23f447c8908f0b04ea3d02890c27905023c1288fce451c7609dc71a511d8446010411d511b880a17ac8655119a2323b6479f81b71ded446688c8ed1037e3b3288cc1c503723bc288bc13502d544562eb861a8fb322243ec51138a1e2bd2888c28905cd443e33e82428aa315442e3510d883a0e4a885c135035140be1738751205d2db60548b6ca213143c6845107826a05c2882c16706d943ee04a80c8827b079409e85c68c43055487d44f3882e13ca30fc6210b66187a881c8ad10030f144088800a2030e1487fc8a70feb22643fa50fd889e19e423885df0aaa10e287dc5df087108060f18200a1f317f430d50f7812a031a87ac52d0df1222e44e888aa1e7089c1468024a1e3105c21d40578892015c23b488f910e223a877c33b07b543b611286990ca943ae00a801b01d920f644c883ca1d300f423747cb843a1f2c11850e7880610c2872c8650c21438e1f1843288c3111c230481d91362072870d0e121c63c7412d8f0aa1c709cc1338f00a1c33c0c79782611e29021e02d8086a1bf111c32e84a108c1437638c8758a1b704d40b650d989a6173427550d78322180410d40cf8c06109c3b840cb8196002c06750d58a32043a372c41f0dc9432e8658610a1a717fc39f876ea1a30784205817d0415433e0f0840f01b60832866c613219710d4864c86b10da203210bc1e5042d431e20d85fb0ede1a541f885d90eb61ac40ba50c58bf642fa279c28b06460c12276c4ed0b4e13ca861c5cb0b2e1832860c5dd0e161d7285fc41b0ee111162bb84438f0e1f020bac7590eb61bcc339865482df05bc0068174811f11141e38442811b023c004808c8efb011c235477b800e1df43bd448980d2122285ec7290ede16ec37c50bb8c261d9c85cc8a110c541561919054a16f219c3d7c8990f5d1226228857d0d36122285ac4250ee542ce3378468a16319c435650af88421db2856c2250d260952855c34307b5214619d83948f031e04428859ea153113c11180490049429e25a909ca14b19d423850a385160b226bccd790b8d428633e804908d9206e430881aa13f12e484ec69121191f3609b83da8f0b1e143e6409d83d2027284dc0a701522ca284cc88710a1120e2288482a11b1144242508588a242323c6c7c70c261e3443747bda10a1ef284bc6cf0609425628190938f121f0a848c8630c2540ce33b86cc906b40cc41a508f8d621b7212cc2590d321a743b9508d8d3e1212845c69d04ad422609a81a6a037176c80d508787f207fa418c5e70b9e140c3098831210b228c431508382ca0554012508182a2057c01241ff8bbe07fa83fc451091141f6228869f091141ee112869f04b141e61f78440a0ef0fb421f50758d7a0aa2449c8170f3b224c3ce506983c641a2839c8a3106122064498880a0e3227440a506f8d3e095a836c8631087228c421484b8f4a21923c4c78910691f5644f87d48f1f1e3c4188506908f21b442547878f0e211a835c84b10da1fda82ec1e320b941a61f782008f97206c43087caa0cf0fb48265065902a227442750638fde22643da50618322076282ec5e120b9417e0f281e901d941761fe8200a0b70a2c18050598c86192436e50578c6e18e436e505587da10ea829c3b5070941461ce83d50611413e113822907b5413614582cea09703441845037880240da824c7890f46043a3d9c8070f4b227c3d9478b8f161e9210cc0e9043104f609e8216a08f0d5c40387ed913e1fb2822c45308aa171a821c5290aed410619d903f85160fcc1ed503d87ea056421c503b840207f41fa8170a0730b9c1e18384a06f0cdc1c2503582c2076a372c1e5031e085a371c67908dd03ce37186410dc903c6078801301e521c64568431101f1e3440747e78f1a1f9a3bcc77910e218d2817d02f0ecd40ce44488a8a063064c0ec502f91521f8e44487e28fbb228c3ee502d826a0092815c1e5043140a6295855aa04f2014812c8a30f79408e45587c590da1f12450c8a3114140861f5843aa03f10d480ec8a11146201280dc3f9040140663c587b8a02f077c05281f3202b043c3d9889f0f41404e2f3861283ff078c0ad81fe8873078c0ff443788720ecc21b501183be173c1f181f08c2f07842f584050415185630b85a30c29403e35d83d90b8d) (ReplayFast.packedGroup 6 0x1b34325864d10b64874324864124921d0428e86ad0e9949463858758a207440c3b4524f864e43c2926c71f0ec9492e2eb923f0b76155a924c5f90c39491e91c84eaa48b0f942e880af2487052c0fa524181ca226a91fc5d70c3948f60728304a477415c8af47e78fce20da91cc82f0f6d48de42388aaa46b19ec11e523389b2171a918c0c104011eb63d287aca45f156c916c5572457011c80b5229882a4082913c045047548960bb871d072d488e3c48502a44319c411e521f8bb641a290ec41524370fc421f52198bb6080290bc06909054856047812703b1484e20a843ea1ab02a40698311041a4354908c7a30f85483e0e7910aa41b19c4905c03b047d482643684bd032e022a436c4bd10d9451e337914683f300fc0b981e303f2171a816c0612059481e09b83448fd70b9c3f187eaa40b17ec3b7520380ca45b2443c063110d480601f872302e6413c44f51ff8fa60ab28fec041047d47ee300902a8deb1bd41a24723807e1c8a8e0c67d009247028fcc0450cf60d9c12051f78a1a2c0a8fac8450ae547ce021846aa3e319f40248470852b1ae414a51ef8cde12fc8aa51ed8092470a8c1c047230547ae27791e9905e21528edc66f23b5479e03590a6a13b01a484e51e18d22478286fc66921bd479625f86aca3c70cec1cb51e189720dca8efc6910d59477603391c2a3b712d423651d98d3e09528ebc83d10ad475633d8240a3a70cec20e8396a3a316cc2c151cf87e641328e6c1612051472e0c5813ea39300ec02e91c2a38f19c411f51c58e2615728e1c6930ce2470612b82550482410411f51bf8cfa08fa8dec2bf047d46ee87485670f031e0441051b9807608ea8dbc05f097a02228dac05f112d46ce01e84c3011145c609a91712215221e17e8886a2cb107c1cb50e980aa459240cc6eb21d21c9442c8818a3630f6c04bc2bb0d6a025a8d7c415087946b63ec87eaa35718448d4c7fb10c9469e34e8254a34b0a4c32a45558aaa11c204bc0970529468e20c8440a3431c4c2ab50658d1a44fa449c661012200c415180b3112611822d0c5a120ca117a81bc42107b53abe81b8eaea33f17643aa519d8f4a40428cdc3cb0401466632c86a6a06f40dc757805f1e1213ec83f86971e1d465e34b907ea32b109c8c9c603205540ee018903aa32300f48c7c66f08d946361f78438a31710641095189867a04fa8c3c05d0111461602e8888a06f40dc78451838aaa1b8a8c0c05f090521b602f886ca2ff1a4c35651738c06086a6e1cdc30b8d414620e9050a1bf138c23050d98cd61ab2863c697090d40ee27190dea06f13e4783436586ca155a80bc67508d9228e20e8394913f02dc012489d883e226e2fe902a9133176c0fe48958b76156a444c2f3110f1a6412a48758d3e121a436c691090d1ea60dc87a890d70164846486183c640ea42fc3e9202d0966112825890bb018c8b9485ba18e4312118c50d21b107c60ef81f0840f0784103420d83c2083210ec21d046107ce0ef81f283eb077c0fa41ed83be07b20f7c1df03dd117e223845e88cb111c2324811873e40da107c1e1041d082e0f0820a841307841044249843e092223bc44908ed086621182188ed31d443b447658ea21d923b1c7510ec51d9e3a887668cbb129432e47c790221f1a3ddc8110f751e9e40887a68ffb21b43fe480390da21aa3f4c8030fd11e6640187988f0721843c1482390c2208a3cfc8610f3d20be444882e8fa322243e847a391121e8a3f7c8990fdd1fee44f87fa8eff227c3bf482b913e20aa3ffc8a30ffd1fce45187f28673221c19c4859910e22523cdc89d0f351dde44d87768c6b21d431a45b190be16c242bc8590b61215642d85b08fff21542d847fd90ba16c23fdc8570b610f163ff83c48fd71ff41e2477f8ff60f1219cc7eb0671001e3bf80068eef1ddc00347838f06001a409c1e3102545f634b848086e711441b9510f8446443a86bc1e521ad433e2fa90ce8efb113c3be5055882e4152852c44f214942ce22790b2a2f71a4c858501b83c6406a09fc1e7027d0a56113829484ab089412a4253844a094a26cc45309b107ee0f181fa83fb078c0fe420383c6080a121c223048509061118240847b088c11e423f844608fa128c22504a111ae227846a88e3113c238448788a2121a1a2c229068914d622a85348477088c11d421583ca085210dc1e50435084e0f2821288db113c2364469889e11a21c8c067072115f634d857ca2a3018c8a850d38842434a83dc06b20f5428622790a0a2f30f541e88394a2ef14ac2bf5175830e00928b9c11b011145c606e80248de71bcc3a042d380ba08941788254859b0b341e582d2a2df05040ea465d806619728b6c697211945ae33a9154a28b45144115041883a41023dcc7b9078a21b43ff516990ca183a85dc1ad003603ba32dc65b0d4d42d62ff90b4a11717a485d4391844a0e44845483b90ca1e5e44f883a8cbb111c32e8796a2cf1ecc21751658892459283ec06b20f9154e09c85c68aa3154c2a84463888e118a8b2c56708ed458e04c85c68afb1144034857d090d4586348848588a2017c242515f8d1a1ab243fc89d10fd4576151866109ce454a3fcc8a30ff20f123d5c7ab110e1e528adc66b228145661fb83688c4f111c0e28626a0df111c313489788a21a4425e848490a70894837484f8e720e6240ac1cf0115)) (q (ReplayFast.packedGroup 6 0x354c08e905f183d354e0f481e507b20f4c33180ed060925864b08049007a34aa4b0cd3300763702331c9610cc6363269ec5eb1ff1198e33189611c3209c413982550d2634ea331c6631a991e160f481e51bfd198e49383cd07b20b3c4b08db31aca00f43318dc109ce2f9416e8d3d1b75198e01e827304b6198c2738dfd215a373a331c25b0cc600e4357802703c62f9459086c3062a2214522878500fa34f410e8ab5028a35f24b0cdb303d2079c854892700760f341ec82cf12c234841328d5104aa1a4c13f8d6292c307a40f282a312c2139c5f28d3d01ea35ba69ecbe50b7e0f4c12a869d0ee61b5c61049619a6609946e782550d26251613f8dfc924f0f341ec82cf26c234f41e683d9059e079c1e981e91aa635944938301044a2582493cd6503ce07a44a289271c3a0b746ea8225004a191412a4927928a07a40f280f503ce07a46b78225004a113c4934d659b8e4d6c6b24dc7853e0a8c6e34d6f9ade0b7c16d8dd69adf17142df85b90b8635bc16e8d789b9707a40f280f49aa70f341ec82cf1bc6372c6a94d3d879a0f641678d3d1bc6354c9b18dcb9b7a0a940f381e926ba13942738ddf1bb6113c01282250c7e372c23684c104be34ba9b1c3cd07b20b3c9b0c1e703d24d8a69ecd3d079a0f6416781e703d24d8415082a31a9e4d8e11f82230c7a00929b0c3cd07b20b3c0f381e912ba25864b08024a6bf1014219535d83ce07a44a789510049417e82f84e509c2355a82fcd5d09ce37e2493c1e512a2249c06d8d7509ce352270cce1904b609c46964e199b7609946954e13823a417a69ec1e703d2359469e80250446371c14f83cd07b20b3c4ae4d3d879a0f641678d3d1baa384c12d8dc69c2718f411f4dff823a03aa69ec1e703d20894012863d26ba359469e823f1b8d34f62278dff0c7a1a6414f895109c6384c1398e1904e21ab42628d3ca6bb4d741508960a6bb18f49ae82a312c14d7611f8d4e928b079c0f48945128600929adc2a11a9d4d660bf8208a1bb17741fb90dc8f0315943c0913aa6af02bc0f953558a1a173405781f324724d129a9c6750ce6155a9a8c6010e72068c2c1534f8fea202235bc6b70b8d4d36113822505fd47162e7925e82d305a48e2534ba0ba00fc98353498336068401243678bd21d440ef85cf0ff5090e1b38242a68f0a4418253458b9a4afa383c7070e2e19529a1c31b00e2044a817c28901ae40ba9a0c41f0c02068c10b533f8bca17a467544d189a21324348907ea67b173c7f5533b883e063c10953398c02064410a53378a0621263c48848a66b18040c88216a05f0c4420886d7205d4cce20f819f04254cc62e78feb10961842997c5150bce4cb62e78feb2657212c30947a78f4e21ba994c5c10b7a160a7fcc20d05631ef430842ab85620edc1554feb87d202940f94bc58bd217ac5e24e759fd639d42498ff8a64f177c3859324a5774aec416532587fa1d62991c5290b1e152a963c5e1258d4c1e2f09306a64305641b7531587c20c3c98a42438cf6090a98fc5e120794c762d784db0a914c6e37d854aa6331094183c7310bfe1dba181c30707a20c0a98bc15b10254bb61fa92ec861b0c3498ac28905594c4e29487fea62314e43ff530f832a0762986c4250ee14c2e2ed903ca613229c3b2530787fa10e2982c82f0f854c0e20d92e0a60317643ad52ff8d3a094a97ec30d25854bee299813ea5f3105c196528987e24a2297bc417259d4bd61f8875a841f17dc209871f041d4bce2ed929ca5e3018c12852ef882617dc3b352ed82b207ea975c677047d4ba63a0874c8fcf0b9c3f38504a593105c96452e7824a187a972c29906a54b8e37b9206a5c30fac21f420f83061da4811820ea12f034484b52d9a5b20b9a1dac3b507014b7e0338250a5870f9419b83a1045a0d4c96182b0a5bb19dc11e52db8e661dba96cc7c50fc94b5e1f79212a5ab0fac90952d38bae4922968c14103f54b3e1f7843ea59b1f7417352cb881a1d92964c32720414b1e1fe875aa58b0ff40ff52c38fde1f5a95ec7d50fda4af2960c1410a914afe26984eea57b0ab41e18356a28319cc8a052bb907a152a95cc24b22194ade2038764a56b22ac401850d0c194ace91b8576a5630fb4942808ea55f134c3ff52ad82ee45ba955c06903b102e605f80b8a553159428040b981720092953c33b06d94a9626d854688df19d423752a387f617643ac52a189a613a294fc1610ab54a6e2ed929aa53b17ec30e529ba03610e401f80bb029a009294cc385252f1fd43e0528f87f24a3a94ac8a10ecd186e2fd861aa52714bc09f52918f762102947c5db24614a3606081fb059e0b240ab928aa4e317d4938528b8cee0902944c41b087d4a1e20d9076a50b41742f082c30eb54a0e2958580a503030482e527f848e0e0a93ec85b0c3d49ee2ec9248a4f3134c282527782c20db293ac063004949ce290861ea4e3036c107526f80d24222936d0930a0949ae2fe86e4a2071d4438f8337220549a61f8924ea483108c920526788261d94811820c90671a6c240456f81b617d43a886d70a0a20cc41b87890ff61f1c454820f0ade1da2932c5f309a64972931c6d70ecd49862fa818308ea4254107525f828a07c292ec767106a141292dc52b0aad216e42d92598652023a92bc167087149563868758a4a71ff4455485b8bb20fc43ac875b0ce6) (q (ReplayFast.packedGroup 6 0x3644014804f08ee2094112843d01260f641e682c91a4202d434f87991a8a077403f908c9a8b37f41398dc0816b02d46a284e303ba01fc609848d094238226a2cd691bed34860f381e906420092412c297104a21ae01d9360904b1e6414f8dc504fa36fa3cccd4f04e6358a342c69321b111de1ec83d3009e1a4c0148255060a11dc311cda51b3e13dc6d944979b1a09bc6ca4477897a21aa22fc4b7240510f60f381e9089e00f401243218c7a192c366404f9b22363c1318d9480531a140148d371b2209ec6f64029864200a46c8894d087a3514049845f08ee138c6ac804f016911de6fb84f709f238046ba86b10d1a1b8417e82651b9d117e1908d91129a10f46a280930b8a0f640f383cd0b7e16e42e181e921520b248ad845f04e2370a22fc4f704e2372205ac0b51ab10c860148d91129a10f46a2809307b2079c1e681e91a4234d42718d3321520b248ad83208053024c6c8894d087a3514014845f0d1a1ac469a86e109f2348c17e8d4b1a59117e69a832189ee34fa014c685087a125c6c88685129a10f46a281e703d200a413282711aa235fc6a740b589ee359a027c4f906423522014cd9104e236444a6843d1a8a024c2e283d9079a16fc2dc85c300520b246e184f71ac100a66c88685129a10f46a2802903d2079c85482650c463742014c68503d2079c8548d55005236446a9804f08ee207c41290710f361e6444280b500ee099413d81b309ee362c22f8537028e25146be4d8b9c02362c6ba4d7d9be635f44438d6a88ef1a146aa8d911aa609ec23b4d8b910e373a6bfd0a90c4535a627b8e008c4713248bd4477809e00a41328dcd1b961e4c03b8477102e1e746b44477836607a40f390a91bd20794230845f0c4614dc23b89450ac235fc0d481b51b15372e3cd8d69910a35cc44384f71be535868ad8dc89abb09ec6f54d559b2210f413d8deb1b2209ec27b8d91052e25346a2809322b637ca6a2c6e91a751dee838877b0286117a21ec94d087a36ba3f4c6ff0df110f66c886851a8a16e485383cd0b7e0f4c21e86191aaa09ec6f68de91bea37bc27187e89aab16e42df86191aba35546b08d69085a182c6764d458d0a429c6c88d211a6e34cc2718d31079a0f4c6a2843d085a336a6a5c2631a61198e3318d9090331bfc3ac4685929a1a146d746e984f637c2342cd4b1b22024c1ec83cd0cd61ba41648dd31a42375c6ea8d351a7e1a140f481e7215234cc01883d9079a0f4c27f8d391a46372c180825706ea20646a183910e72349c6a2843d1a62159c2168ce890331ab42458565103235048fc8d310c4e34926ebcd3f03d2079c85483d907a61a4c348868f103634b4180804505ba34946a18d351a6616fc2dc85c31a7215fc2ac85410aca31826eac4b90d59374e6c8827b1b291e062a087809b8f29545398d85861e2922374c6e91b2236046c1c27104f636fa374cd911a4236043744d77879a0f5c9108d7726c136061e683d724424d843868d77808a0db2374cd2b053e34c41e683d31a8a10f43744d65a5b61b72121c0450485352e4a68daf0d1a024c35885bf07a6352c1e685b90e861d626abc0af1479354e08581051ab9353669a8d3f09ee34da6a5c76f0db9347e13f8d909a3b011c88b494d929a364223bc04f08ed253613e8d94928b079c0f1804502d9249e35890ec91271904366487d84660b2240dc1e703d2453a3f4c60b1a111eae3d581848127024c6c841dd8212138c52240939b62249c1e683d9059e16e42e1809303ba1fa4151881b007a00e42ac887d00fe224c4b089451bf2417c0848a44928b13141398dfc91270a8c2738c19148a251407d81091ad6384c6c1487d8b8616e401e80390ab21fa4151889309ce30644a28d8510fa45b46c049458a8236aa449c03d1b35221604880fb016521f62478c129037077469447e99a4200f401d80391aca353c1398d630fd2417c6a58d570b72170c6b085590a8230623f4cd4b1aae16e42e184c5213e35646b08559091e150467a41dd83ba3532190c1e903ca03d417e82651aa107760498927079a0f6416783210fd2206c0ee827f1aee372c17e82651ba5077613f81dd1bfa01241388dc483bb041424981dc9037206c13f8e0890370a8c34b908d096625142738c1e8fd30c843f484e504fe38423f4c105054601bc1e683d9059e04c4522432184e20c8224bc4971c0a12b47034497892e126c70746e9885a303a190c3210cc709ec1328dcc864309ec049810503ce07a44438dbf215245ec2458d731bd20776273889281270c8413d8d551be616e42e289270b7e170c80783d907a6198c180832104e209fc13d8d1d060a009c0078011079a0b3c08286e91b5e024c273905f23c237da049c693054629146f482a303ca2e1c0f18b2103ba19848ae8883110a1e7c40d87e908ca1184049848b211a347a374c6e91bfa19848ae84e709261de6441881b08c11ba6342844905461abc3498dbf1bd219c4330915d09ce195443e894d0dd21de268ec0491b7d0c864938d530642115c4b0853d84de34c2190cd531a420a8c68e83cd07b20b3c49383d30cc60c146d9802703ba078c0f481e51a6619848ae84e7110622145908b870f3e206c3f4846501da024e2e980d105aa03dc0598321012610141f185f5041a1efc3d287fb0a7a07c26a9c3cd07b20b3c49383d30cc60c1401e803b1aca) (ReplayFast.packedGroup 6 0xf9c92f43398cde4792017c02f21bd088611083389af30fa46bc4d618bee35826a9c40d1aa51e661fb87989b4b016c9074d9f87f248c26cdc5df24ad363e2ec929c9b1b106444d421983ca086224bc3ef03fd0d861b08496887b19e421e494d88a225326c5c049237d361e1f893009b0717849924d818986464243ac06b10e935fe024910e9af7104c81288a11af535f620c93349af717dc6b0820b0e3a05dc2c14d798baa4d5a6bbc5d522ce4d5a6b9c5fd0c3935c62ea84330f664d5a6b6d0a122d60b226b4c201269603226b3c439040202548414d6582ca080a6b1c33b2209358620987649abb058438c836c9aa717bc9264d4d8bf6448a6a1c3e1063a10ba6a0c5d31fd534fe2fb90251142082c1be87648c4f17543134d3b8eea17a43084d3987f24a6a69bc0c125d934d60be86169a671ccc1cb4d318bca173c3084445888a082a697c3a5086d34b61069211022134ae2f8817f041534a62c986149a4f0ca42204d258c22348e85c87649a3f162c8214af98c06109c3b74ad189a617442d84a0b8b6616ec389929e92c3063c20f83928f331c343ab478187e21c8e20c843e8dd30c04182809524e9198e39887488c4f029c0f945c58bea1dbc3b583ff0d9e49b410645c38e5e45222aac42722e514f62f68529266e15d2259c03f03ee450c3914497826e1bd221ec0470aa90f5e26191608723016c09a81cf03590dee03080f4816b02d45058147143d02d60a58149140901fe2599016805336c403f80291ac2347c3748de0805319ac05a822306a200a400c837b0d1e452c21e8d290722379c13d8df2872310f405a83511a5200a4331806b07ae018c27f839087af35746ee43919ae609ec6b8437b86f610f405a83511a5200a4033866286f70dec21e8d290d26198a1bdc66b016a0d4401480090482006421e8d2904460f641e983d70b860e5c331806304a60c1435886550e061be21a8c041092d02d621e80b51a5e14f469540b5816a360c6de40b584ea09c46ec407f9b6234ec05a807f072235a203fc0b506a201fc1bd85c500d637cc13a8d7d1b910dee03f8351016a1d0c1bd8d4f058200246bb45c586a201fc05a85c506f501fe349888905e60064033807f04a51716342848b0f3217142df85b90b86353c0228627001244e46bc8e151c16387c6c38e011be6012c0e3878086a30d441c8cd4f001235f21a8c6850f3217142df85b90b860d446b683911ada12e427d8f0886a31a143cc80b504ea0d4425c8d7309f637b21a8c0b504ea1e641a8439189fe370a1bdcdc904ea37ca1a8caf91bd502d61bd8685087a1e6469185bf0b8602d46938067072244e469f83510afe12e427d8d3686a3348c349907f227234fc27f8d34816b10f41bd86930f32348c05a837512c102d61bd8693087a1e646918351016a258642982531aca34d205ac43d1a8634ac0bb8d311a72079c1e681e307a60f5c1cb87431a820dac1a780b502e6011c699853f193502d61bd8685087a16e42e18557096a12fc05a8d4c86a334c469c81bf02ee0f341e985b907ae170c69281d712c20e5c3a18d410ab60db42a1835115a125860bb8d390b7e170c4298d350b02159c56e437b887a34e41e985b907ae170c696837b1a4e354c69281b91a6235ec1c981d704ba0de46a7862712c215642a08ada9aa710f46a9437b887a0dec6a9cd7b1a8701146a7437b887a0dec6bd86278092353a1bdc43d1a4a34e46998d531ac635ec6a780090e8634c469681e707a60f5c0f283951a8606c41bd86890ac2189a6b1c43d079a0f5c6bd836d058248826a9c43d1a72122c2478d531a6934ee69d8db09ac310f46944d3b887a35fc69d8d611acd34ee6988d631a7535fe33b8d4f0582011411e83cd07ae1c341b64d7d858236026bdcd691a5634b412e8d309aeb00fc0954d6f8d320bcc89f4d6585e635926b4cd6904ea09a46dd4d699b9a097c6df4d679be209e46df4d61850235826b2c4ff1a7d358e13b82811a55358669d82751b8935560cb81d495f313fc6b9486b839e021224bc677058e08fa21ec4971ac621ac02d81e703ca358411283910d26461421e8db504ae43646d98d9b0d060dd424584bd1aaa36ac6cf81a9241e15940d9906f1af521ae6b1849710d62be46b0cd611b1d2be66ac803903ce0f340f183d30b720f5c2e1822500ba1a4c21e8257072e1d0c1b5855702e521ae6b18d891ac2363c112805d0d2610f486c84bd03aa2be224bcd611b1e01746c8802910d6125a6b0cd9504c609746b04d639b2a36bc13b827d1ac336346ac8d9090d70b1c4354d598076353a6aac5bf0b8612f42bf4d538cd6477a57cc5bf0b8605dc2c085b90ab2367c57c8daa9aa31a543704af99af62be46cd4d4f85824baa57cc5670a8206e457c4d4b8d22451a6a4c1270a41351601f80c49a43048c01b8088929b079c0f4822500d600923ccc2f10f3120962fb820c9037002407a479983d2079403180f48f0b409c219462380d6476223bc807085d07763ec880a8127137c3ff407f8d620f4c1eb866b21da1cb41cb404f8e6215fa014c94d1b5e013c0148d9101260f641e683d30cd61314356868d0d26206c180803b0f0a0b246b783d907a60c045f583cd07a60c642208c4e809f024c027807f0d32095c05ac6990d6216fc1e98d6480ff3694014804f044a079c0f4807f00760094228862280ff)))) (q (q (ReplayFast.packedGroup 6 0x396472782771cbd4ebe3a18ec2a73b4e4471d8f1704da3d029c9c70d1b053cde6d78f36a4bb143c92e538b8b5e152a9b4c7b308654c0629484458be2111292ec0d7021d398e35e8df28f5b1eb40e64d958ba6398a626c31f19d925162f9925c856f4e9415b9369189a25149c58d9520820c2c1f9870d2602178482e82c30eb94e2e9d28cec928b251485e938a928b1c3414583f3067610741b58945058243029c5cae9273a37fe1f98dfea6d30adc9d2938aa6c7174c1f18e63828e07c26c8c2611e2d0ade1f982b71b2237fe82085b900521af4386875c9b2303dc15b8d91189a398c9d28dff15d24e4c6564e638516398c02c805d05fd4ae62918f2a9b230adc1e78423083a31346c88dffa17a4dda6c8d3a501ee2ba46569369178131369d288f1a6c633b221dc19325710ade9d283f3275e313421d8f251b224d8c4788dff209e0cec38683db240647941b5836d2762375c11982b721820e5c82e90da86bf0f541af82caa7630fcc1ed82b906d5387e57c80cf0c061a5498e4c4da74a4ebc7928c4d19da0ec45814c4da74a4ebc7928dff083e03dc9b18c4d1782034c8ec4dff9bfe4d8c85e4dffa75e31346568dff1c3d4ebe18f831518994eb623891f100860b229bac3f304664dd29c0c3f304664e029d5c011004605b29d4cb7f028e34429d3c0f91d1d1c5e1f987170d961d5a9d2c08f07e610fc1e783f30e1a1e64160836aa747004c12853a1814e07ba9b4c07102fa0ea477893691c754e7e2de80bb013909fe13d827f04ca3eba9cec3a91959437e298872b0e06437a9cdc5290889398e1f98e63273539be2488e6ea73721f40425399a04a4dba9cbc21700c240aa799c3f302c6030c0fd4ec79142354a741cf151d660b8c7994e63806e0212715ce2b1d06041c7634e259c56389407e8e629bff09141298dff0d260a04797443b87e610ec67653958d3a018c12a539380e20ea471d524d80de075a71bc5f10826354c0c1924c9c6b38d413a82691e0138d671b825d1c694e469c8826b04d239129c8cf1d050238da9c7c35d07b54e363f987b0a71703dc198536987e6016c9b48084a71309dc780536984664da29c3c3f30466058c1b453858d9e1dc29c1c05b03594e0601b82c89113019c444537f80ba095a9bec03906dd427e212909ea6f71ccc57c5379884640fa9bbc31f1e4923c61d888f0a6eb030c16450438b1e410a9b9c73903460e5a9b8c17d07094dbe2fb90d0a5ff0024128507ba5fe41ec12880670b094db620083a708654dae7918dfd1c994da601c836884b3180c2138258a073180c0678af9042e40ac367871d02ee034481c5363a63e4d8a9b3c3f724a94d9638e8d60a6c70fdc38687990eb22dfc68486bd0b921b1e1f186c5814e41bc31341eda2ce07b2312c6c70c4a1b12980d30116fd4d860c881d4a6bb1c4c9adc16106dd41be83787b6a13f1b6c36c909ea6b31ccc8928758a6af1af41565355a2b61d3a9a2c1dd26294cde8a78626a64b44f4313531da08a05d2980c3e3198e342420091670c4d4bae6168d411a214afe2ee92bea5b3035474052bf87c60dc43138d4118394a7e1f18626a5371b3c38e8772a4c717cc931528585220f6a93acdef1159499e4298584a4c3201492fd0251bf1495e2028df8a49b408c10552259ac2489410552318f4a0c74908c8070869483e11490a8a12f4bbc84b8824a39f027c35e91cea4070a3c1ed51e587e608d4388836a99ff17dc67f5175831a45d2824c05901111f6e82487c28f171e2c3ed51df830e4a4a8ecc0f11d6546fe2959126a37b103c10651a583ce0cf481f510581d244128ccc23302ba0dba8c9ceb525e23c5a8c8d31522ff1f643db517381a215528b6c06704a945ae30186e4a2cb054c0b18024a29f1ecc21a514ba04e08328a4c7c7228f14a45685143835a085a12cc25900c6464a89cd025219d18e631b8638928b0db41b5894507b5448e1ea83cb07b2417a887c3d507960daa882c0e7004943b60a78024a1bf0cfc37c50d586d60db4022823ea17b2c0c1d38cc693ef27ec4fb8654a1770cfc38190bca16b1cc485a50a9867a009284fc3f3207e413c19f8654a117433c20792d8a0df20bc6f9500f8602403c182505fa09e46941ed4d2d81aa34b25d9c40508022eca817c041238d403e03182569f9f080421c803f21f5387e12383151e29387606a8eba9c330cfc1ed4cff81a60832103c183040d0dc65ba862719fd0b4616883709737035c06a8b9a9c2b1e148684e13842e40ac03080ee9c23409c2174e0f808611c2705c603084e2be410b902b0e62018485d4e09803606b2703c1071c9938162918fce9c03148c7b74dff9c723c546fec05d04a137e606a85f5041937de57c8d51019d1dce30184270ee537d636d86549acf177c6b34df38a1e4afa6f8c0a9021d37be40784329bdb203c21a4deb883e0f6a6f4c7c715a1379e02091bc9b370fd46cd4de3830617c41054de182c215726efc09f040137761d884369bb719546eb824d07290b461ea82d09bb30d741684dd78e5a1cdc32a4dd5867645926e9c3f50871374605493429b9f102c9304dcd881e43526e5c75121153726262917e9b8b169c98e4dc387d24d526b1c7131ac5370620c8d269a3f179468f467f8cfe46626c2c3171b0936fe28693449b7b17cc8174dbb8be24d626d8c5f724cd36be1fd92849b57) (ReplayFast.packedGroup 6 0x104467f4c1d87da484a5bac14516e92c9e5938cec973718048994b27811e0d541f6832318da484c66383a1048e10fc8c9841917350d56062835519450d6620e941c86ab0d641ef8407183a30b411683ab085e201c3d287d50fda2c9c6c192c70df61af41aa83c305512c9e6168b7f164e029495f870b235a0aaaa40c22d1e254be697c843ea8ff08b4616547d84ea044aa3dd23525ba1d5aa3cc09f20b90d66062835919452f761168f0286b30d6467692d7198e0cdc97b80f7065a519c5ee52eb8a463c221accc1d018a2dfc6518ced185a08b461680a5018a328c1f383f124a23444975814b0f6e1ed43ec87ef05560a9c35e83c306b151de1f891aea8eb0cdc831547387e249421abc3df06ad51c602282c8a8df4d2c882546d85860cba1c0d05d269635a487d934685af0b5c1c0546b82924c8a9b8c7c10fea4dc29dcc28906224ee2664c40b08263322a34c28907ca1dfaa33c3ef23454dc619b83a326e15196005801b02e1318e30285c697bb1d440628c2d18da2e6c6518bdb07ca0a245ee882503c2318aa31d307269605c2a30c3ef0e45517e07b852322123caa992d3251bf120661fd8818a5330e7c7084bb3976603146518bdb1a2e331c6fc8337073e060c94c545d87f60f6aa08c39f2821418e1f39063281d03ae00e801701d5387e21381e5209e387c3ad545b8036005407754598e6244caa2bc3a30709387e3648e1ea8ab4a1c85e54538f6e1e8c92e545187ce0514a028daaa89f1cfc899544da04a509a9eec41327b949d620392748de71d34379874ea89715642ad870f08d95126323864d0db9511e00d800d018d511681288a1212d0d663ab86fb06b11da62f78768a66f0f8c99b4b7582922dd2a0bc71d282d510e3d9940ea8830eb49b48daaa4a31774928543f89a6143c28250638296418aa1ec181220142f685e8c2ca8435084402543b8802101c664543982fe0722a19d0251142209497780d1286542f65bf80f70196029407b90bca86f148c74854358e161d22a19c6cf061150c606782f7232950be2ea8df2a85b1af497a542b865e4762a14c70b0ea946b635e87548347107c0d1434b869a0d2c8d682a6a72b0f949ca429d853a0d529ded3bd0f690bee297852d0689026e17d809aa72b1ec43db87f90fb20f0c1a482a6a203103438f91011aa50a6614c83c492c34cec0c7939512c1509e2098df8a84b0b2433b941ea8470d041ed50f58ce20902380c70121e90bae1759178a8434094412541f80760902a0ed025114248941ea9096a8371ce40cb884f0c461612a0cc6710599505e37d8748a823504440854158e1e1c046fa54138076075aa08d34f085d503e1f385d3029607c2a06c4010865425e2099096a81700e40b54de38816378aa04c52b225135ee6bd87b0a80f1a3c3a054058f6a1fbc1a95297830617c41c292970415500e3f787c098f3500c63c83ab1959500e1d083a51909418e8318356a3ab003400a808491e30b3c165804123a90ade00e800f018d031615b80c50bc223c46c8c33b1a8b1c349fa43719b223d0214ac455089e155a062c3f706e223c420e80f7056e0cec14a9403018a07a46a25403808200fc1b453fd81ee4ff214ac2b701ee0a52a00c42325c14fee38e8384a7ef44f46bc4295852a42f629191091d2123c615b93fb20ba23c414a8e8f217a4fda9ffc1011c714fee9c993faa7ef4fdc67653fd8a46442479e53fb81ee0adc06553f9882e4b82478c8f127ef0dc4942c417243535169428d4485530f841544df58db237d29fac3f718b61d729e7d0db279d47f61b6804506d535166a291fca7e7004c00480c8a7e3316c3ab4287850e1ec29f7c40d1a7e1ec29f6c5f70826082a9f5c3f70e3217743ae53e9882634fa412c41310494f9e23a8f5ca7cb1eec42653e380b6084a898c159207a4bb42d9902b2262076a9f0d261085d4f7e9e7803b06d14f76219902726dd4f6e1998f24a7b342f465683a915d14f5e200842ea7ab1b3c06883028473058c11c836ea7a7019c1815275a4ea1d9a180c227044a0c029e8d29707014f3e1b4867b047d1da638f8768a79b0cec38887031bb50a1e45082870d9e4bba143c7510816078481288a1104a0dfc06887f9050e0c120cfc19f033200929e5cb6d2793019c17f53c7881637e21bfc40d0bee35841bf820a9c5700fc020836e983b0c6c6164b6d860a0bfc34c8256964f4bac5bf429596da2c9c0538c1c8137026c14a4e259c4a38ac07c81011d3d4f169a293c0a78717840f192c71c3e1ac40674b6d814a2db28b9c17722e54f061f08434a77f1f049dec7af03914dce20f9372a77740746a941678e26177c0b351fd8cf647f41b452258bee104c81288a124490dc69c98370a5b7108496d467b86d219ec1b653b98822035c36b85f30a1e134c3f34deb867637aa6f8c50f1be14ede0e4939b82824c1a837c5f10b1e4e6a0b3c1672051318e3e283c498b70dac33b90d497d300e40b6437196fe0adc5f483f70e1a43743ab86bd06e230b25f4c2b717d202941fb870d21ba1d5c3ac8c630d7a17246a0906f18b50dc61f480a506220a241b8917fa2fe0ab29dac289054d4ece02c80848b5f180410d45778bda41cc42185050b5e15da0d1c6010346086a9c2c40f204a1f7410682e70bc64e121b8c3e91a820dc29d8d01911554e569ca839697bb103c2088bdc9c9f)) (q (ReplayFast.packedGroup 6 0x3f640918ea2a9d319ac3a194de9f2b3e4c2478f949cb7097472d4a7b8bf24a0a28dc51b14f6145c53f451b8a3614646794d2395ea2aec0578a988f9717a469144658f961192a73c05d04a95396093808ea9c707bca70c84b0c1d537e1f88756a9bb172c2f2932329b720ec30754d982fa102c15854d78bae40a2a6ad13d0415534e6d5913d1a5550f619b943ca843508421b5277867649daa68c4230c06465410b81872209533e386949aa99b10943b654cb8b9e28a2a64c0db24d9531e1f381f0a98b018c85654c38822349211ec23b047a002431b8256a7870ff49e153a18baa4e823f5c3fb0fd5081e2058206a3bf05448ef52638822498a6b1c3f51ac537061f68dc0a38b0f9c8e243d987b200a435e83cd059d1dee223877a8dd30c0437452bd87ca4af2881c40d220515be209856ea51b0fe4946517180c245c23d4c4470f5135de1f48d76a983103461d54b187c652c2a5fc7390afd4a562f492950c2152f62038403080231124e2c5cd0b962712a5dc3e903e552e60cb9156a96f0ffc1ed54b58f4a522a9d8d3b1202152ce6bc8bfca9634da40f9433d829e0cf2a57c5e90bd617945ec54ad8cf211c2a55c5e90bd628eaa54c4051a55438e20290e2a37b034c8de41039c4a03fc07d81031c4d529e21483daa94b21943094e2182160424710448780d2121aa44ce5d0c253e462f587b10f4a4094432820d0206184a506d4891419395672a8f911c52042c75d42d185a211aaa51c5e9219952861f190cca93f18dc243549d87d207c2a4dc3f70eb9517ea2f88aa9a47348c3095295a52a218aa4cc317063a2fb2a4bc3cf078e0daaa4ac4072199524e00d800d019152462f0875ca91f101c6e550f19c5643da6f5c3eb21e135c60f28dea94f30fa46b84a0d94f22832990c2c7264145960d385809caf459421c427f84fe395aa46c09f29170f8c0f9542d8b9a172c66b4c578b9a172c62b4f8fa85a0c7c7c754898b3a165c508433d8a660cf2a43d487163e0c5c58c5487863a0c4459853ff8b9a172c53e51cba14211a43be867906dd43b62f08fcea06f19b4338836a9f83011c1b74fb7a04e4f027d7cb790b322a6a573cae715ca164c66f4ae78b32162c5734fa99aa632a27d3c5cf0b9a172c5b442d180920b42734c40f18890d7e1f9835e939317342e589c89cbf0fa418c8d769cb30fdc383875c9a4b17a4692427f84fe397c133827d1cb1397e13f8e5f04c639a27d2c3f5241e0db41b5822322c928b65168a191af228d245bc0a7160d1e362f5878d041122d67d288b7061e22d27d2c31d062e250a5c2cb851af22c3a19ec33d23953e6620284349f23395407f81031c813e3e516831928590dc61b88f049f1b00fc8764eb38cea11a2707c6751c1d399602f8e618076022272ec7bd0415395675993ff1e550ac62f582b10415394605480a51621393e19d903684c3395472e8e5104c209e47274e5d9caa0a041358e4e9ca339441368f8c9cab395472e825d04ea393a72ecfaf04be39a272acf991f2209a472a4e539cc2394c13082791cb9394e729826d1f1d39867d28e7704be3eda168c3f30086011c1684e579cc23e9c7d482811cad39867e08e6504d639827e0c26d04d23f02a42c1910b01520e12e8f02a8df0fd40f190a9a09e42a41ed546785be0b6c78f545f9006184aa2dc5eb080a515630987bd041950b65c2831b14650e0e20083829a7b103c69e54298b6a04fa7fcc5eb080a3fe253cc59914f150762f285729c13004c7045097914240941458325083a425aa08c5df1b3d4ff6a0793e1a27a378a9d3c015001205ca9c8cd790f664f029b8c5dd28510d560f28355043545066c19141258d4b7633986cca52f42040ed52358b7250b4014519382965014a074c4d8fea0e0a029c0c500a51bde19b946880a7014c37b8c4d19da2f6c8c98ca2a23b064c1258398a213447491381faa17b19ac33987469d5f102c9b84c998bbe0802642c06103510d561c583da80a70d545d9805298f3177c2ac4bb3884e078c1fe904f278516a6061815703f50b9ea2d82e687170e2c2d447e188025042029c7e100a63134a2f4859a40635423e7c03b01090e5612e8f088493051c64c405386aa03dc3f08331084a0b5406290bd17662be43b682f305ee1b6436d805318f23ad406a8bda80a70d543b785b3060e03143af80f706ea0e5411483c90686014c3ad93fd0a4644241608eaf04ba3c6a029c053057e09249c886710caa1a26008824084933ad49d38e3a80a738d47a38f171d6a3c14344805304be09841248e3b1e821f3c43688591e7618b45e0c5651e7d2ece1aa80f70fc20cc42128307018a1c743998c792862331c5d98c8519ce49fc5e047eb8d961c243ab47e1a8aa0d523efd23525ba1d5237bd28906a916a609d82e78dee0d12153c33707ce077c144840905ce1fac3ef87e10b521e943ea87f503ea0a9c1a68384a4ff0cdc87fc40b252d1da6206871f0ed243fc93f424f832620646eb8655049e0e62921c3e724854e56983814d28de4cea921c5d324854afe2ee855690e321c46a951ad832a01640ec434b83be4e541a581f486ab0d5468d519387be10141d593e086ab03141aa8ca29acb177c1fc80c31ac92c9e6d7946686ab0d54593831f080e0f7c1fd92510756344421788070f4a503c5bf8daf28bd080e10191f9059144ce206876899ff) (q (ReplayFast.packedGroup 6 0x8c96781a72b2224d449e85e711ee26644c289ef0b2653a40a29592a59f24d4967865308420c1ca9b893cab2b173cab8553791ee26c44c2953713de164c0bf94a90f7e1f043d287af238a0724ac9c91f02920ff492889e2ab1f52a4813935ea757185c49e4935a59e194c0118019275610840d3959111ee006401181a7126a563aac8c45108aa17fc3988588ab1f26c477883a713314eae329802300320c1c0d4939321ba4eac88c88f6a59f106c970865308360c1c0118019035223dc967801102d64462485c5c91216078c82249d391ee16644f149c18b9e0f8ca784653a57e013c32989ef1382247c2f285cf08ca278c2c5928913620f8c4e995110c1e21943d290110c4e0504aa488ccaa331424a8c9538ab1b5384a07465398f2013c32989ef13c6274c2f285cb0b1614a49e1893d03c2544430784d310ca36b43fd558b83064c02ac4c5cf0b962442735c49d1cd546a629491a88f5b36540a387acab0f20bc434558588ea1402ac1c5932ade52a2ac0d0c9086555fe1fd875aaafb1434309557b87c655e62cc860f109636527edc427060d3f2e7ed8fcaaaef55bc86755758b9e217aab9c14929d155c6307884b238955be3de860eaadb0ea4116833728a155ae0a281c8aad3433c26980db0a1a49b2485c5cf0b9a242aab3c32d011d559636694ceaac7107c0c791e29bc31c4c6f04c7982b631e2a42c45108aa521285cd1952172033a948d40f2522152aab0c0750399557e187955d8512422e06d908aaab71814aa255598e3a478aaabd2810d99555636692f4aa5f008c008952eaaa744f4a07555186765532a5fced31db14596228802300321154a5f91649bd317d40f085291bd252a263cc44f08aa31e2953c3eb254d553e2139334aa9b1c341fb836c9a670cec2108d32aa97124c72254858c025212aa4c08303b5551e2ee8558aa8b078c2f090448f671ecc0f84fed9fda139c754554390ca20ac6df554190961852a9fc86510564a82791ce4d04be3c8aa9ed43f20e61ec2a9dc1770e3a16127f1ce351fc554e628a88ccaa67544c308552d8a32184aa71c1770c2d4ebe2f486c2a293051ca7150b981ca1b82762d0b90c19193e29c860e88a7187ca9988cd0c9e176422984552a59193e4e98019003e03b449e80d50c9e192c3228d8f1d8a1b7450191491d8226c43b093af2a0d54de4d883ab130954d6269850f0add54ce28e9530a0cf0c8c833464faa66193c4d888cd2292274aa96c1e52a5945266c78a030be61d4420385d90c3a17e42fe846513de24f44f181e1229237e2a99c451089e54c428e84c6a5d3176430e464f8bb218742fd85f90c8a193c1f8843f082a4ba2a98d2bf138147ee20c91faaa5f11940b9442d885a3ca2a93c5fd2a43176c30e52bfaa5e549ca9095312a66114495f84a51ebd54ce227848f09323d42a98c6450c7a3fd2a97d5272a5e1144247849f1eb554be228844f2a4e3d3424a8f4aaa5b17f42e3552b88464cd2a94c5b30871549e2288f5d0916191431e86ad089e3dc42488f4eaa4726c43ba8a02926b26640be818112694afe228844f1e95119638592be806b00d423252bf889e115495f404f8bfe013aa90c44f2a42548c24d9525891e38f2a91c4511c7e54842278451094e3d2aa90c451089e547e7a78f5d0926390aa44c5eb08165222a5fc45108aa52faa8ec4232055546e27b8f849cdf12a47374ed79dae071479e404f88a21154027551981061322923c0a7248d545e3da883d0a9154562038432aa2727bc2c589e2aa2314344e9550f8f762b42a86c6b10d6a0c12449c63711253d5638c92769de73af475d860b1d893b7676e8ef30ad23d8a76ec5670aca3bea769c5431da614fc76e45438a8615047aa550b89f23b0a796cf711e5a09f479f4fdb84e63f2c13b8fbc9f973f6c1378fcaaa133af427c8f66aa0f1764a7c5505896e4602435c05b10d5399625d81271cc946ee0df91baaa0747540b8550189fa1ffaa7fc761140546a626991a8a9fb1b5c67d4ceb99d61b5c62554fb8e6a15fa2cfc1c50b3d53e61f887589cc3017473054f79c12384a361c775256d1abe35782a50d8553d6524831914e535d601c8d74a9e7051c9de8d94a9e310142f590cca9df035428a945aa4ab0fdc2ec9254a9db106c3b754eb8bfa106410b54e982fa43441d193be88cb19a4232545f8aba14ac40a85570b664a0a40ac05b00722052a21c4b30d1e1ab28aec2bf1b15453e0de85670b3d40be15f902e9feb131435640578d16015a3bcc4e700621de48ae4fe39e0a3c5c12f8e3a9f3b00d410e4f97a29e40427cac58b1a6112cea74866f0cd619c4355874309653b8618c842e9d3b17a4a2f92b68afb4cac80844b3a58e1e649b887eb0eae1d542ec84b319da336c6438c0f19a6338c22c822d0b2e3e7a259c57d16ce323467a8c1719e60eac0a5822d015e3b842598e9c8afb15f41d583a51946326c63d8f950b2e1ccc7fa8f938eea32922bec57d08023e5c7c9944328fe165c64d4f939f3a3e4c29f8b77184a397c6804f979fa63e5c7ca822d184a116460f4f9599361164649457d8afa3f4c7f18f971f2a1ccca75877528ff51fc65154eb9a16116468a4f95997e116465c457d8afa32fc2cb8cc68afb1ce42be8f952886327c2c88ca2a88708b4a3f8597184915f61e383c90afa21d41c94fd9a88610ba751c4e109ce) (ReplayFast.packedGroup 6 0x280e0088dd693f700449a449f580224202383c0110e0d27be008908293cf004490040b9802202e24edc01122e1274e00890f282eb00440ba465580221952012c011004926ee2ff87310ed526e608e9048933301148e14985930a549471f4985894e126c7a5497f807a11aa4bdd1a7072e09424b9c80f12c70e7ca064955874e4f724a3d469100d24f663486d71a3104f6a7e8c54827304e409e83c7087124d628a9012923f10141f185cf03e61e947c89210922f0eb4ac741ef828e07ba488c3d507960da2155c22d0555227e00880bd113d24160088d75004a02dc0b547798632307a31ecae70c791b0e0088677124d1a26006912e8ca7144467946458c8a194c75384e11d49194e27284e71fd119168008eab09c63fc231ecce119ce163c5744453984e166455e401987560c6421b401188a627ec0088653003111960a0901088a3498c81190ce889f0c2c1ac404f863e10da00cc45313f61de40088465009e218c22989fb130a280c3ba8019259e114422795190c2511960278863257e114c4fd898514061dd400c92cf002218f44828c791376172c232463d809e218c4c28a0308a627ec3ba8019259e173c232c9b90c25013e22989fb130a013c2e784510022280c45093af0e3a409431e861702ee16143ba8019259e1194a9988650f4a45bc808404f88a2261422989fb140622849d7871d204a18f430b81770b0a1194322804f122e15c47ae464588a2261422989fb140622849d7871d204a18f430b81770b0a0064aad463d803224f227ec31d27810066232801885b31454866404f9222162c48b4019926a006422989fb2a46013c48f845313f60044a428fed009e5624a9988631142261443287a510de203c50186c30e3a101c3b3875103be0f8c80881f3086a050404f830b05b2107c0c7839723c60cd41e483d510020a6c27e82c9128e503c4aa44fd8c7a1a2216cc985101e101c1f184350616077c3a889990c8a401ca0789732a9a0cd41e783d510020b644f78d53201e258a027c45313f6013c00c95230022114c4fd948508a213f4a898f5c89fb004422989fb009e521498f8fed130a13f44ed89f512fe172c20383df2a6621bc1d58dee89fb004422989fb009e521498f8fed130a13f44f3897b080e0f7c1d58433100a22845e086c289fb004402794851fda26642e5858b0a523dcc6d68da909fa46aa4b9c97f1aa625ca4d8c28b12152696960930691ef039499d48b3907a20b222ac5ef0ea214a42e5860d10c6228442187650ec615cc1df9500852b51344314023814e50da008c0190022114c4fd804f2a450046acd88b3123e1154008829513a500463868023002211940b8930688ab006422a89b0919b1c7468f445588aa233418f8455134a21bc4078ddd11ed2696a9c8614931f185443188eb9142498a470c5cf1a764324a8a48b3803207ac011801108ca05b445988e1134a051c2cc8ed8916711944e9804f14060f8c0f58023002211940b685cf08aa17a42038d3b2196219443787a5101e23aca8a898f063e22ca4c7c3e31b2a0e9c4bd9551131d278e8ce886493930394211896785160c94182492587be24924a0d0251142185ca9d86c2924b0eb4219490b884648f247dc6012a39115622a959a8c9717ec3b54455930a115423289c9009e4b3c47d890b22ca16cc4a08863204a2284492864a92832724a96492588a21b0c38e858502ee4eaa485c04f259e181c30295332a8a218c81288f712162504a5489f491f7013c00c952288ab013c22a85b30bc618044b388fb13ea164c02787790032192ca9186108c97013c23289e711f621943d2864b26c624924b3c4650ef2192c485c7752a22184c43287a511ee247c9b189e28c97008c6cf864b28c51de623289c888ab54740f2804f0032551482285dd2a46179c485886310ca22843d284550ef24d8c4f3926312cd242e485952daa22184a325c64b0c7a5592a8ac3e32a29261600c89b0819b03444c24019819a496400c401f90ca179c30740198f02266400f801901da114c4fd953908a2148c75d8f6909fe3d6aa33c6bd1b7d4be620a91e2930b519c741490182fa5222190c5e92a59033622989fb25f2247c2e78901019a14240279473064223dc4f18599140656444c2432186421e62a97c32728ed53fe1f48d9491d74714a0788eaa5f3192c31e85e12aa942462098d2a9e473c8c789500793ce276c6a9898e92032404802c3f120074be40474fed8bd217944fa495987e211024a8d44521212406066808f024a049c31e83f120ba486c1e781db2a5e1c3486a48db88361db23bcc92524c6240222ac8fb24c6236a066d531089e1144263845313f65674027844f08a213249068f090c9618f4366899908aa51cc97a879929be03342d9874313c615fc4ac858b200653fc80240cd8022113c00f92c7200e03347f689511d5119863308778ab3b114ca8889fa928b104436b80d7128925461528950ab37114c4fd55998a52051cacbcdc50ffd523e3ba948e92b325fc11689589373143428889b89c233844a545593881a372aaa0d541238945262cc9148ab2317a4ab8551d81ca5472a9bc4e309c23a52a74c40308694b3e2f485eb1281450e3ed820c9333192c32289350db90a562ef8294926b114c02789fa834f03948ca404f809e069c9bd81a7084e180c32980230032450a0d3c0190ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a129cac0a9014e2caa8fbc5151429249e30391f715e90c16182892705fd4e162868a34a55f14345444301860a0c046b352978026002406347858f0a082a925cde121424d72915c5d70e161d5444a922b249548062f585cf0b3a55c28ffc403061e4e428bad53d0c4d459689c87b09f9f101c2018ccb034e310a08cc11920b91f5e2e6851929e10afe0bf85930561090e21180e5042504668ba8bb522ca1f5c6638243195e046462185e723fe0afc60283e11f9e069c65c8ccb0b9a1434a4a4fcf857e47fc8ba8bb50232310c7e78cb8a2cb1f5c6638243195e26543ba93c319953f3e3eb8cc714d614542f38243195e148c7958fcf0eea50c46654fcf8fae331c2e68243195e30141f090cd080e17841fe8ccb1f9e465215fd1ff013e1f5c6638243195e03045358cb90a4614542e68f2b22ca24d415f886910de3c243d1880f28fa013a8ffd175176a04646218423013e1f5c6638243195e078c8ff8a6b063a30141fc828b22ca32e42e6893507b621944158dbf0d7a178498383610eb947fe1218caf01820c646024119848632bc08c8317061e29ac0608c0482331f5c6638cb90b9a090c657840323fe29ac0608c0507c2046466587750bd214348664119a2ea2ed43eb8cc7232a046408b850d1e5547fe65c9175176a26548ff8603084e465410b9081260d47fe3eb8243252e32ba8bac09f0fae331c1218caf0bd645d48ff8a6b062e034c8de87c30f46043c28c8cb8a3ff45d41218caf013e030460292c70d7a4c5489c87d2a2eb17841fe8c430fae331c2f58243195e10e40a08cb90b9a45d43ba8ccb084a0c1c9288d83198632fc37d850d107545d665c87d7272a4b1a6f4c72f0db65332008c42300211f5e1218caf0fae2b7c9798ccb0ea237a23ebc3fd0fae07fc65f861f258e48042905105861e439a3ebc5db0fae4a7466547d78bb61f5c1218caf0c3a17f42fc91748faf1f5c9628cbe8faf1f5c9798cca8faf176c3eb924919851f5e4ca934b20ba02dc983814d113e47fc5da8cb90ba2050429487d71072360c882931aa3ff17f475280e104291f5e2fa81e10ea21ef629492ae861b509c3de8934852b164c308424387de10fc04784171b5e0cb4a688d830df64b1c35e85e107de4c1c82e8141013e0a54535924f2502224c6218c0504864d9c63d825307ca08b418687d70fde0d6c04781211c690a5682e809f258e1af42f09461176a0a5456f903d18f6486c0478417061636bc6218c0505124e141f291fe852b0a549448cca852b51845da85eb07de494465f85990b96145414a860ea9af0784a9a54d1a4fa331aa64c8651056417404f9485a8ce4b1a9e6c3ef0bb648649e68438a8df40ac9cb8bc0a89b51cc65f54158bca403a9f8c5330336160a39dc73d0e7619523b1c5931a6113d63a884f509ee1fec4528762a7bb173c69d53cda9d642046c65385a04a33fc0698ccb08364e129dfc0a522fe4cf2918c3e3014a48c4a5d53ab8eea2492854d323215234aa891c775224520ee2c585290c1e20ec2a5534981b6310a8b2c775199626549e18bb5258e1af48b284251972310c86793490f7d4e5635e8cc70b9a179c286861310ca4d2641594791b7d1b0e14586c2a5bb0a2c4b383250d870bfc82686c305914b3e23a8574a58317eca7652bf87c61ecca8a4d1d8ab634742ab52979996101c66387750b9a1464948c6d71b9523ae4758804a4b7409430b523d8bfe1daa8bacbb515be330c0d5817f22e937a69938cbf0bc2187492485fd198632e46f48bb4802317f444d8011042d483e2f092c71b06411496e52018c3e32e42e886bd0a12147453584d325d2178c2fd85fd0bf2332c5da8cc30ea2078429491eb013e029c82e8b5480ff17642fc861926e21c2ca6b925b2506011c03f51a7880a45de9df820aa2eb17dc209820b0f821ebc8ba87bf0f4a45dc65f858f26c6330c5aa919d8bf254828bbc5f70826082c3df87a524aa4c9c63d8b551b56175465c51759dfe1dd4663925518f60eb40e48149028a32fc9938b54a2cb0fec4ca8cb922e2331c92887eb060e32fc8b28cc30d9214a42c58757258e1e6437d8b55219231ea8b8c5fb0bb21dbc0ba8770a2cb265484183070b861bfc661876f0eda17c42fd86cf1bae331cab48c42a25f53248675123880e3492864c5d3219144162c5858d198e32cc879c51d0c3d43260a59290a0df05fc83750a9907a1f02162c2b9058a0f6a84fc5fb01e5231e02988c68103020403d8024a1071d642d985b90ede413c2e144638062118a840c095007e004282fd02b078e0802573c3f70e1a4fc2321c6410676190c31b8ae6a08b0fec40c87eb0eb61b2432a41758d2a1d6c35881749a9b1ccc6a6502d80ca120a811c6b10d2e1952080cf6d1d86040472550138e661d32807c5cb0c21401e29485e50ae940062fc9176912b225491f4e5d8bd639743074ff1823243ea26cc0431c1e11c433c875c81331acc04c84d8802300448164fed8022534272bc0111cad3e960088fa49cb3004472c4fe98022483a7c8c011252d3e3600890a89d570044a374ea780223e32127c011049d067e008819e9d4b00448ba4df580224e526edc0112799375e0088df49aeb0044a0a4d678022441269cc011213d339e008905e98f300448914bc18022359a374c0110dd1170e00885c2924f00444934ae9802234e2573c0111bb5) (ReplayFast.packedGroup 6 0x1b7e11282231e2e3c5413782631e0108a61f8801d044e08a436f8db707b51b7e00792690c9a191c20d86df082a25ac4ff8995048e007411286d71f7500760078225044600744d6926912d61b9c20a8995048e3c04047822906522574573822d13011b9e00e89ad07e2413a00ec64d0c8e18fc328801d01eb02244fb401d885600744d04021a81e40444c0814112dd007600786e71272089400b801d114644844ca802112d603d406d82471d61008621290b51e6227ac48d85cf0041228e00786e70c9a191c37084251e620c1c48d89eb0b9e008439988a280433cc448d83e31272089c00b80210452088c0d889951bc6060c3df8d891dda1e941ed81f307f60fdc4ae8981053e03aa373c64d0c8e42e2075c4052532378a007c8c9011223b40078f3101d61b9c21394588dcf03dc044800f20ba231c04f8f3111da1b9c212936929291b9e07588ed01125162075c6e701d522d61cf833706ad1b9e471800f1e620ffc11286e706160c5c4b5842508464da44e789ff12721734a2d93d51b951b9e4c3800f844e003c37384230452079445a83da92431e944328934917f10042f390cc8dcf03ac49c891b080a0f8c99289ce856f0f8c20285eb138210d407e914a81d723b44d6400f81ee003c07582b7117e3a0448d40c78b9e0f8c468400f9236238c07b88ed0112003c9b480c7130a46541fd80d12aea1b9a063c91b11c603dc476800f1242031c4d6492193424da44d685cf07c6234449048e38112238a47fc39f1aed1b9e373895b128623fc4a789490a320c5c80a929e91db3e5c798841711da25aa4c3d05d01ee193431f89871e6e1b32476c08911da3e5c79888e301ee105c075864d0c8e106c36f905d013e089449c890d01a61f0c7588ec10f460b7408785091de53e5e7cb83f1082e413e91a904e9f2f23b449c88ed12d603dc07580d312360adc740ce81014e273a4eac0a70fb524864ea9337124134fe1f18f96930f4b1c15b49718bd6184c437880f10c6433421b83df130e34fc4b85495935a24e44b583170fb551664d08052a2b30c4406b9574934326844d648bf917e24e2468c40711a13b2e1f3862692df08a4111915891a31dd4a5146e79d961b9a063c407080625ba007c00f003a031c4684089a4aa0222468c22704460c2c04788d107f60b22476c1e511d951261ef87d6a6d314644e747db921a034c3ed534d87c617540f850ff8b160ac2845c5d921f13c363d288650ec53b2e05280a7129d3a56093861e9d1714a48644e898d9e422a151cf0d1d2a0a8c74482a11d1939fe2f590d09c6b0c3c217498583ca26126b5c3e326d24d8a4f8c82527aa4bba4dec1770ae926ce2f585cf086652c4402880d013e4094401820d0c260344284812c934f17a43b349a18eea27fa4cec599201d2616213904e92cb20344018934922717840fe48d1935a2344464420f8dae036c107490d8bd646f2483c8a524c523b620c83f1209d238e32686470c7e19444fb48d7930a547a468c31d12b9228e11282291145230e2eb929c917f2324069896a91731c7c87f48af8e3e3a1244ac5f102fe469a044c5d9002e007404483fd264e35cc94e88b901da35a46d7808f1272225445f88af134122e6963864d0c7e555a44ac3fd0bb249241128017003a03b46b494491b5e0c0c0478895119222be1129449060625ac18b8e82912b22e44d389b3133a52544b2438f83c217d4a2c40899302003c010808902d638d444a88af071e277a457c3e70296234445788c31db122be15b814b040a005c00e88af281e1ec481280ed11c603541fd88d71cfd230e6ca858f0f62409446148e3844e08a406a8df91ad652da461c5d924924a74461942713e123462ec88d111c6166c2c792490c3e14744de48e391a21764924861f11da14742c688e291a3052c76c489581122344010800f02d626042ec8895121a052476c858f2492244a373c8ff0152241a1c7c64d0c7e49449b883fb0d9902262ec8d730112089c114929d0c3a16fc71a94d1243a0e3c373841d29ae0f6c45c88b587f63a2a373c9b30c9a191c00b801d12ca1b9c07a86d701b63b2a1c7ce35080a26041ef85d91ae60224a6894f1002e4924323861d20fe178c2df82270452007479f8f3b0ace1594778820b1e8e40941c7880529ae0f6c21780ed07f60c2c9a688b4a9a35344a78c5d9249227aaa68c5d9249235cc94e86470ca21d040108017036241fc2b8cedd1eba3ddc2b88ef69c6b17646b9893881135344a6b85d9044e08a430e861f243616fc1ed83fb044a088c71a8017044a003c1118089098a0ccc87054d78c8e18fc112800f0042088c30f851d245605cc0ed81270d5a4382a68c5d90c8e003c00b8021078e49443ad817324f6187c0ea81db03620e3c3a684c521b152562e894d6a907065c427547d8ba2516626991ea912b176400780210e164c9c0b58894a8af1c2c81444778efe11daa20c3e728814f0e2ff94589e6308a411381e307fa0f6a745c0f71e623a2c007801d01913c5678a8f169d1708941118e891d160974747527f9c6647360df8e429e6347344ae4f0d85463c3414f8f3085470a941518f02a39b0294a3c891a9e2f08941118f051e2e096c7924f15844a088ca418f1491af234405288d69d0b0cdca2b4e2d873e49fa39ec73d247938961cf94749c431c648e641039c4a040c7108e2d020a)) (q (ReplayFast.packedGroup 6 0x221c17c81150dd246dc8c380851ec6122c0c48f771df601541294255898a3482026cec300ba3db4026825504b7225c7b142559df601440368f571b6a472478886690d264dfc1ba802b1dbe11cc2468f7704a73b743d4404d806e36d48e48f110d264dfc02e8f4724123d8c1378f3509fe46147c2402b8d2608940368db504a6158412a802b1c9601749bf803910da3ddc856841d1dba04d40e7886b1b4a0e1c01289db20560a442dd85b30b7a0f6c04e81f7120a0d9486d402b84aa3db40368f571b6a01bc01584a304b63bec0268a131e2226648fc8f4700c63e240dd81010cca01dc3c9907108c213842718f8306a23a6212dcf470d26096c8b6425584a61a4c12a8e4b04e612e41388f7684e73ddc12a8e4b04a6158443a869304e33b74138916c84ab094c2b084c510da3ddc40a8edc84a709547258f4704a63d8c12d862284a709547258f470d2611cc13994c5215a45b41298ec31df64ccc0dd81d90b0a2b2406d8aa884e7095472582719e8e096e6da827504f63c4479a8045238e43d4177835d207d0956112805d007242b412a8815026a21ac26284bd004a037c7b6950b1ec5095602e90ad0d264dfc20e8db523923c447a391d3072e095426284bd1eda3d8c27c8ec322a209bc79a42558072089402e869326fe0d0401290ad1b6a47247888f7700da3d5c8c380df1f2e0ce4239848f0b0a322c1168c1480db36d412d804700da392c1388f6304e63dfc33784c31eee460c7c483d71e421a4c8e48dc900ba09549bf8f111eda3d1c045881523a652e41a784951dba322a1ebc2731efe01b472583d71e6a37b440e43d784c63d1a139c65904e23d8c1eb8f1104e6208c43d865f09161a04353427387ae3c440368e4b0cb213047b68f77091609c47b1868104b643a427c8efb1d8621ac08d82731e690f5e12d887f0cb2122c1388f630d023ddc1eb8efb21d2208c43d865a87af01b4725865909823db41388f631b6a016c81c8f2123821a64a8d427180da392c1eb84b704e101b612d86251efe284c7888f471b6a011c0368efb23ba379e1348f2080db096c3128f7f1eee284c7888f47038e01bc6da817703b209a4790899900c601b46a5c27b1e69284e13a8f4690ff10f47c446a389fe3b0a32cc6a304e3096c8c1874a84b709c4725825b1efe18961408f4689cb542c7b6427184e23c4412d8f7f04ef09dc7a344aba10a3c82138cf7714263cd412d8f7f04e212642558f631cca3db2138c2711a963d8a138ca131e6a35647c1867d1bce3a64138803d047e0a5c12d8f7f0d021964353887910fe1892138c4e504e1284e5098f110cfa012412d82410e1a1d2a6a5c4b72141284e12d82731efd0ce68428f6284e33db426090a084b70ce479a825b1ec60f5c72591e72091096e19c8f3504b63db425f8d812142392c1388f1084b7096ca85433984b63b0c33783391c960f5c261915f214d207676183d71ec619bc2618a128673096c19c8ec30cde207425f915f1a96429e7c2904f89fe3d8a40ecec31eda13e4827433984b63b0c19c8efb00d23d8c40e866f097e284e8af84ff1f090ce676f8f770386096c037817703a601b4788833904be3c8219ccec30d2601ac19c8f63103b13e47b6406d801201bc7bb8ec3205e3a6407c91db00da161476e869314260ce4095425b84b601640318e4b214e3c8212dcdb504b63c448f68f21103a392c853c2691e8d41261328f20903b0124261904907ae3d8c261866f103a457c7c2425b84b63c848a88f35214e3db425f82711c9600f44dc50a784b63c848a88f3504e2392c1eb88872a363d8a12dc25b1e6a37b412f8e4aa09f429c7b14ded80b2046c8d94d8b894e3dda43bc48f1eed207627b84ff1eda0474761467f9dbe070c7bb465d8502392a263cf4704ee3c446ac8f83091646147c282d3098245746c5867f1eda3a6414b887909ca21fc6f642d39eee1a8c2458f5705a63d8c2638681024e40e479091851f0a3d1c13b8f111ab23e0c33f887910ee41c440e865d21d23b7c4358efa85a712ec7b682d31e4240e61358f4685a7461434f8f8505a613ec76150158e5a0d0c1cb500787fa52427e5c00d001206b27ddc13306fa06dc0c243d983ce02e41ec4f0d9e1a47127cecfcb1e113e5e20e83c906820d0c05c92dc9eab107414582ff04960fec7aa80b903ce508a7aac3fb083a0a2c1ec8f37a1564b7278bc3e321953c5604181d89e030f3caa64dcd8bfe3732776c39f257d3ac61f18805100e40943d28617037207c24b7c30f12dd3a0e69b928c9d0314548ac4e6f8b16401a48bc3df122d194e286865283df174c0f74e5787d61c8a70fc1e526f137b632c9152894312847374ddb874650f26e6c197289d372e2f58dcc9b6f1774a2b486b807221aa6c4c60127e131e61fb8f5496ab19a47ce49a187a231e24cac11916a9261e338941e849f102481c4017802e093a1a5c3e906951dee019877a84070fe41014981883a376a4b7c4032789256e2f791028adf07842b742d19d660b424a7c3f51cad1f861ef87e092930fec70f49438bfe1cec3b748ed8e1646fa471c40509f9106e20d83068fcf14bc2ac45a38806168c2d385050fce20dc1db8dec91934d746c58de0918f560430848a3a272218a370c82505be4bba17ac64d0c8e1b7c45182f50dc1228e00e8f86819b03347418ec105ba3ac2373c5d52961) (q (ReplayFast.packedGroup 6 0x232a41bc0f70bee1124225885d01aa140c41b87c71049221e8f484ea910b113422585d5014e47aa441cd7912ad21fe22684490e3e15ea43bc1e1089a112c2d887c7041521b63d2936290d74fb410584051369217e18b933690bb274428788ca90ab27840ad891c904705040ed4821880a207e1f1932481fb0784226844b0b621f1c3dd820d01fa07ca40ec08303ad205691188548f531084231479f889a11240bf85748f371beca8347958a12187a3c9c60125051dee03883af03991dde1f590ee8e770fdc38693588e0f035c06a8b9c8b47035c20185150bce168c8668935076e4b3443145a78bce20144069073100614142d3860e8dc309c410d46df8c2a1e9c9a14477880e1d4414483e108ed1abe81288a10dc11a8e32e85a712891a2e32d884b1d951a066d5938d1d0919fe225844d0ff50e061fe85e1070119a62ec875c8ccb0d948cd809c8cc305341b2465f8bd217ac5ea413983c604e42e3465d88221454948465b8b9a0c8232cd4b510c919561fe90ec8ca31af4963464d87c22342323c5d510bd190e090863f85220272315c02502d605c405d8c988c4b0fe410045c3884a0c9482d45bfa502224c96345a18e3e448a02ac6730d6603fa007c00f00a9167e0078f5487b3003c1ec4541801e250a272c00f21010206007808089c3003c81144c7801e1cea0bac00f02e912ae00790448947003c9074011801e0042231c00f22e11186007864287af003ca3743d3801e4f321b2c00f113d0d760078fec869b003c4a74339801e396217cc00f1f210bd60078ea6833f003c0cf42ef801e3a92169c00f1be90a7e007898084ef003c6eb4273801e35d2138c00f1acd09b6007931c84b7003c5e04255801e170a129c00f140508a600789fa844f003c4fa4225801e1c1a111c00f13dd02e600780b88217003c5744101801e276a07fc00f0ca90096012800f801e1b7a07ac1fb03fa0f1c031c5b3042d008636b955c803b0ec472f400f84521934323863f0ca203d44d6801d0616179c080891b07c6173c007896b0806433428689ce801f04042f389ad003a003c185864d0c8e0894113832501fe008418486dd00c610148ca893880c7018c4e7402192360f8c1ff8425084610d44ff8805100e203481288a10f4a200c01092b68203179c4d6801d001e0c2c0f58f3107fa17841ff81011272042c4b58325084a10744ae89ff132a0f844aa83a511e649d4a10903d258a13ec4e289708217003c79883fd020224e41ff85e1135a007418590cf204a20149e08d9f12b904064c2842305ea27fc36b896a81ff003c112822302363f8a075c3df01d503e61e985bf0ee102261d58e5e80db02bc8c88d7880c7246c9c8895c8043022432686470c7e194449c89f7123627fc30b802120224f742b489df028236dc4f540598a2a3dba02bc42328b901562ef89ef205101361c6838707b5012e09980510eed00d6a499462806754a410b402b80563dfc026803300da00ac7bf80351e4209b41698e4a806b00cc0158f7f1e8e131c32e403380563dfc01986251c9500ce0158f7f006609dc788403380963d8c01a8f2100563dfc019804d9e6a09f47a340339cc200ec42e8032809712ac01ac02b20723dfa019c12709c900be32486cc805700ac790802f1e2209747a3402f9eee00bc72591b51ec64834111803500563c840368f5700663b7c8fc804d1f1215842c286650a7e015c02d813510d6207c05c907100c500ce025868d1f0a00bc72591b51ec600ec01984c513721a8a025d0b1009600bc72591b51ec64834111803500563c840368f571e8e01542b0858500ae207c41090712132016476f91f9026a21ac7c480b90cca14fc031c4631d3101662a0859e80ab00bc72584c5009a3b7c019cf47038a3db40158f210066098c79a403380da3d5c2a08033005e392c01a902f1ab254dc2d0860b1f1501367a3802b1e4200bc72591b51ec61a2c906898707e600d40368f5723f23e2429f91bb1df60e446d291791ae1012e0178e4b098a3db48da8f6300b2542a01ac02f1c9601b47ab848b1eee123c8b08f62805f3d1c6f3802b80563c440178a131c9500ae015802f1c9636d401a8f35020a03fc74c8ec30082018c8e14035805600bc7259151205e3b0c07c8e988057013401a802f1c9601b47ab802b1dbe00cc349805522a23b0c02581010f2a42647a382751e2242c424584b91eee3d8c2a0914f09fe3bec4448f84820301b47ab8d8b00ed015602a8f34816301ac8e14055805e392c13d8f46809b00bc7258f471a9600ac76f806d1eae00bc7258f6d094601347a382751e2200d40199151205e3b0c74c804b0122138c03b879320e21e6c23080b10c561dea026cf6d1c96042c08091511e6900d60178e4b005619fa017c06d1eae00ac76f80330d2636d48e48f11009a3a6402a8ec3012200d47b684e301fa094c79a91851f0a00bc05982a51f061a1425e904e805f138c334879f0f3a220c40b86af005e3e0c245868484a73b0c74c8f6d00da3d5c271829f110a1e7440b802f093e3dda01ac06d1eae131486c8f8309ce0a940368f571fea19b47a38f89069a151401a4055809a3a640368f5700ba1a4c8a888871e6a3e1402a8f6d098a478486c8f631f0621dc330405589ee096a026c06d1eae36d48e48f110cd20174856869326fe10741ba802b1dbe00dc12a804d22a2) (ReplayFast.packedGroup 6 0x234e286860e89e3111c226844b20ba4c1c04f81410a92271c32884f0916717c40f0844d089636b43ff48978be207841e98447089a112c4ee89cd260e12f42e881410a9220e46ce87fe91170384445488da67614f4445c0dd004922062a4851529b521fe2268449130121e692f886290af0c7420292612781204e211827104251b06223844d0896172c49c46338b9615243cb90e48c630ccc1ac446f88de23d22a3c53d083e177c109902b033216f41b28665096114f6070933289b3113422581e12355130e2f2844d0892507444b8787077e4c22237c46f12390ee6226844b0c22130c43183bb07721ffa237c46f264e2782261c44d0896231c1df83c1235512c6111881288df0f4c2378919098612c225ec3fd0bc212f2261c3fd0bc214dc25ec4d920b912c62238f4e88df12c429e8da90b9617bc3a885370ac218cc223844d0c5e18a431884490896235444b88f3107215242a38149036a46ac3b086fd111a222c44088790d8212f4237848b0d4e130c25b84b51ced130e73884c31ff511be22488571ffa39c401e846e90af161c73d8e79218e0024237458780be527c2c344bd888e112425e8ff31fce39b402f90c6897b111c31786290892122c3538fe71cda12f47f7453d8962143429e40638832018c8c6453d8b9617bc223844b0a7a212604f84eb105645a241bc141122520b63ba84328a7b417448e44b1896214f448e479f889a1124a0e906d28291e6e1e989f88a7b28045d9893a89630f4c226844b03c217c40bf879f109a1e1c3e3820b0782215c2e584978ba227321e9c8df0f3614f41e98795130a125c25889230bb6487c8c6809f0282275c413c447089a112c45944b18f361e5425889848f3714f41e98497106e237c2c689c325e6240a29ec3d3130a49ec29e928913e514f64c283d30a7a209c41685f10f36060c90e899a8f37125c2e98985088e11342248575108a1e5c3cd8546905b4a244c24827930a125c41b858d13864c0c6a6897527fa262229ec985106e14f44968d8d0c3e023c08f85208a7b125c1e98795130a16344138795130a125c224844b1b1a14f4a754827927e12c6862884925810f4e4c28497088e11343a888df0bde0f4c0ef85d311aa20e425888270b1a273c44b85490a8e05dc38f814102961beca75892b254e24a2413c5ef0ea219fc4228985092e20dc49694eb02ee273c43f858f131249ac47244b191be17bc3a8849707a6174c0ef867f0f7e23543d88985106e12c46f1940f13124b544ba44b187a6104c46f85ef0ea2125c2e981df0cfe1efc69588d51072209c0f58795088e1134224858d0962273c44b854900de05dc0c1871d0282074446943d3921e237c2f78985092e20dc41689b7121216342ed83d311b920b648788df0bde261424b8837088e11344a181e1122a20a44168843107a23f42ed83d3231a24b40a0858d0a9123f64c28497106e1134224890311fa16344de94ea922b1e544c28447089624524a1c90f11be1e544c2844708962354414891589d6027c90f891c921f125c2e889d091bf49ec4f648dd930a125c223844d089246341f781412426152441c884311aa15cc0f0871f1255234e4c2849711a6237c0a592f911b92126367871d109114f60bb80d10a792356226844b0ea217bc3ff449791aa251424b89b51186268a46ad47313c121262268449089617b428088490ae5225e22684491285125e4c289a5092e17f41e9923f121d125e44b89a513b620dc2268449122a24b449888fd1b360fbc24b892924262354495859503021034457906b0ae924564c3861e912f269493d891507a624cc30f84130a12225c93e88c493b749ec2f785f7122a0f4c49949a5934a261430f893b130f104c2848897130d26964c28d8d0bfa1d4493d861f011e48fc284811f13b223042f789a5138d273e3a885ef11e5271619492289167174427588b30a9126fe8498500902b1134224844b112e03542fa83c1102926962ea89a4935b13ec41249a5888e113422581df014e221a4ccc93b1196104c44b4987a4fa232a4c2c945135d23ce226844911e526060c18de3088615d24b8c5691ac125ae3858d1c928b25144e8495d8902120c31b800908d925166c78a010c3e25742fe923f128925762848751128a1134225893b03c217dc928932726e20fec48e86bd12be175405791ea80230fe480d80bb0872030c0084945928a255e2fe92e8929f44a42c0873506e52516500894513c2253c2ed8837137e163492489ec929f17442038751106e113422589bf127624742cd81e10bee23d43ff88770f6205dc8b7934c928b28043a88837088e113422589e1127617440f085f70ffe1ec441c85470df6251448e940f1af2260c4af82d11e9d251622385d1089a112c0f087ff1072269244bc0d5112d0a961528fa2928719fc8fa4939a3ae152244fc3e3075a459c6d5488581b6225a231c42508c521760419060906f221449c8509106e21744e8889f2a4e247249cd08b106d246e223844d0ba6051ca8b9362920b0cec9b94837906e24ea442c88510ba187a479c67f108a15d2442c61f106e142447989af1b0e1af43c0892f127e1d442f9890503be2212482c837123a0f4c49d48f3a51226ba44fc44708964a7c2ea9246912f112422585f5212a0832444c6bd200d167e192859e906f20dc6c78a00906f187c41b885d8a3a)))) (q (q (ReplayFast.packedGroup 6 0x12022c3c0830b0d21ae48188f90f3617ac22183b90b9e077c226844b0b62203c435840508660eac1d289832aa2265a435c79b119621ac47e88c09207232c3cd886b1182240c1dc48f991961e6c43588c1077223e4481c3e311fb4a2436048f982821e6c2f584430772173c0ef844d089607c43d88db90ffd230627d88c10f3521ae465879b0bd613ec22183b90b9e077c226844b28e623a42d8867f0f8e1eec432861311e626d44f9886b07c61014a5490110b2205dc07e88f90282270c40e88ce91e71c2c2ee83b90f36173c9289371078e0f740f881410aba156c33a85bb0ede1dc4358825491d3110c6dc48cb87721e6c2e78443110322042218e16902b0ee43cd85cf03be145440a44fb93a21e6c2f484430772173c226844b06ce2194abe4443888613ec3dd8a0107721e6c2e781df089a112c3a885e90b6113ee27d947313c2110c50083b9281e13ec3cd85cf03be111c226844b0ea217a43ff882913061e6435e89d11af213a428c895f24b2232a441c3b91106272a27dc44309f61e6c47e89b491b70504a63460ba0fe12240328554888723a427d89af083627b4305871d088621fe3c0893a88871e6c2f2844d0892110a305c79b09f626bc20d89ed0bca23a4224844b15f2236c49d86cf10fe378c30589be91d313ec4cb8733224a434c3cd83b9089a1cec4f689af130653e4a3986fb13c2162c864434386861fa227dc79b0eea13ec20084051402265c9bd893a89f71e6c3ba84fb1401211639a874889f7211439884fb13062216386874889f721143cd877511d20c1c212896d1fb624ec27d860b11092116479879b0eea0ee4226844913da278450085e50b1613ec4c187990e76265c4e8887f12762be4067871d0d62507412a88450fd61e946bc895e89f71e6c1dc940f02961ed441e84fa91e71e6c1dc925126e20fec35e895f1b862742474ca01060e0f1c92889e091cf1cd439580fe91bb1e6c1dc8599123522f60a08db690bf224c89f4793911640aa136c3e3030617c43c240f98ee203e41e3826d0b8e1acc3ad46338d961d72261c40310bd07de0fb81650986139412d80650f250f4e300822904350ee61e983b913f1110e0c18de3088615ea2a6c71d29d90ee648e83b9264e153431948099012166446e480991d2164c4ec454d87724c9c45e854d1012239c28a88f291fb1dd44d748f381ee2662473d30720ba4d2c99c814d012a46b40124809a64e0ee4319932707724c1c82e880910aa198403c92ab11cd202640483fd0bc2417445988bb25ea023c161900291674174983866100f24c3a404c54d264e0ee43ba880911e617a43a888cb1166417498384470cc212f423d8d990cfe194ca5248f390aa4c1c82e866100be4aaa404d32711cd153650083b9264e239c2a6860993764b1c34b88ee8a9b179c5d9880903c241749638e0f0d7a360c37d809f260e0504223844d089636747ac86090c161ffc8f588390a9a271a477c9bb0d62128a2a6c447089a172c2a648e7a58e111c224905d1c1e3d2a472c36520b9237e46f85990b26279420d89d891bf23e4474841b11bb162c47746338c6623d2462c081261e0092460c9f30b16279245ec9ed0b162782278c1ff262e0f241e380bd016e13c242ac8c50b162302404c9330b1624c2360c9a90b16268a07ac0f52672055c0a6888a8c6716644f044c38c0214ac2ef81e3042a417c8b18228892f26b43b340f583224cd499c80f5079e0f1c070843928520d92237c6011116085445e905e877311bc4f683b909861e6c48e849711aa24eca3981e10bd21d4447a89e127261b040a489828c2b561c30644d99116085224bc3b909861e6c48e849709b226ba27dc447089a172c2a444d9880e1dd40a085e90ea2111c226844b09b213ec2e6860d10c621943ff882b09d21af4803843d1bf513ee47386330c2a271c4378167101e24944bb44d9880e1dd40a085e90a1a239c31989c702ce25dc1d683df275649d44028809204a22843d793af03921c740bb84fb104a2e6c4974497a60e24721dcc91d260e0ee44d784c30ea21e6c2f48141123a0fbc0ab84471b0643f46fd86c110a90ee6261879b0eea17a448e846f11ba4c1c3ba85e90ea205040ac815b0c6625e424b84d9077224c41cf9341131918ce223844d0c652376223844d260e4b140a0863313b1235630091fb0832417498384e5042d22f605b8228912f100446344c3923a11bc2614881889a112c0f085eb2355212636783170b45209e299819b02a64622261ca0113da360c96383fd24a2130c707905c89871bfc3398447089226ec2708fe688df24743cd846f0986212498388270bca111c226814102b6125c44089c6909311bc26188270bca111c22585190b9a212482e4827917a1434983814102b62304a3c8826898711bc96284c2911b06240c9836489e3477c44582ef0425130e23784f120ba4c1c9a580b7029a125c44b88d512622ecc445888d05de27948c5898d0ea2268c38f877509852356983905d0282027c223844d0892152441c883f108620bca0e88d5046224ba46ad307029a417404f934b088e2ecc44688d50e3e08c44c548d5888e08c44eb4897a60e05340a0934b07a6111c226844913ba24dc2a48bb3111a20e44fe8991108617bc38f8572892f0f4c459849713b913c644b84f11167172c2e689c689e322cc414883909e1) (q (ReplayFast.packedGroup 6 0x245657f85991a1922c685b877a879b1aa41e641ed875a05140f640c799d2031c2ec8a871a0a143c48a8b7b014e4a7c2ea87b70f4620bc6f986bd0eb60fec458810f01aa35cc5eb49159a0a4c9ca9392c71a1a2f5c35e85d1080a37e43df882b28f237ca487c149116924261d383ad18ed240e1fd925091fb11f417f48f98fd60952479c0d722e9237e2e794ee91970954a6648bb8b96173467e48158196205474d4883aa86184a063c0c71a2d0e5e20e911d072d04ee0618024818f2a1c09d87db018e33a45bd85150b9e34642f4861310ca1e9494f8d048fb723cc67440c7950e04ec68c8ce9080e031c4588c2927822034401865b1a09031e3ed80c7150e22ec4048ce9119623f21cbd05d072e030c1a08024901317840ac870d299e4c8448947db950e237c09dca870fb6202428a8ce916f604ec4588c292aea034406a919517ad04ee34d813a9013220c6748c6916f62024682469b8fd6033c34d8af88fb72a1c28a85e1150e1f6c1a2c8dd06891f6e5d98bd7110631a4a3c87da868b10941fe81e32726360c96386ff0e12224c13b8ce722420d841a29493122523763f584ab103209dc39794cc830b0614394d12d000d031e68b88dd018d1a6e3948276818f2a1c06380cb102a1a6ca1b48dd818e2086983905d2696524c1fe939324a205c210cc1490391031e54388cb018e23e46748a8702772dec5eb88211a09031e543805311f22374543851519d204ec5bd80c71a3106b62e785cd16d504ee0f2828b084651743019137043204ec9bd81ac91f323e468b48fd97ae3414a248c9e91f32a1c28a8daf257123a636586c901fd237668b8a870a2a237495c48df91be33a246ecd1711ba33a447988e891eb0d04a3148df91be23ce3ba8d1891d3237454388df98d20b7c68c48dd950e23746d78053150e21fe6348b7b1a0a21fc5eb48dda6f6180c21394f7042d233e43783df12e522c64588c2891970c7c67448c1862a31a245dc42305160fe42d48033102609c4177939f205500ce0c3814d006522c618e8ce8910731a418b8ce891030f9c0f9487f8a32275243dc77505bd21de490929e90e700f40ed486b8e92510c3a744eb88b213aa35bc4070d6d1b0620186c08b530fe42d448558f0618d2418c5231d510af615982bd07b5205640a80a9014e2c9240acc1b014a2daa404d29f014e514a3d5c407080233123cfc407080a2f6215bc405056d00462ed80108097498c68c40018002012a003c001000d18d600086348f370004439478380021e0a390c0010e411cf6202840317311c561d38cc28e0b05140a38c968dcf47cc3be88988d83100462046b7880631aa326c31d0c991a9e8d2904103591a8e079893d1f0d1a6e28c8d048cff1e94317cc9f238a2dea16fc5150d45043608982df0219182e1d38e14856f10045d84109863a145432640fb923e0adc07d810928b516c618d8bdc8b0f05f472e457b867625822a0c8a126c913ee36b850d24c912de35e806c85af1efc3e0877f0fea0b5a25ac30f004112b635e836b04560aba24bc5e90a1a134c86780db0dae49b2245ceaf21a111f609d844c88bf101c1f09263061e407a226c0670359112e38b8d3908931a5489f8798888f1434221c6d7291d0f3623e84cc877310141878fb7219d0e6e6bc884b2af90dfe209875103c24094450837f0ff105d62e6957c820f4094450849681fb0c8c6f540f98baa104c37393ef2915000e34d860a8003000c07c89e1020e237447a80012a9e03f438e80f908861e6c4f689e10b161e7a07ecaf9000103e60ba80fd000203e4221925126f643741ee898b133e258c4bb41758002110c1dc879b0892112c286919501a220c2083c0f9135d03f64068803100e1e944028843000203e422183b90f36173c0ef8447089a112422580fd019e2be47ed871d02ea1794698857b0ffe184c1cd86c110aa05dc7068e032916041c2aa845f1a8d05d60008fdb019e109c07c879b077227644d4940f202225f40a0870d0f320fdc1b786b1210608d444140fd900e1e944794001800224ea07cc00110fd00160bb93c2800312b4000852b0bba000c2ff80fd26a600143ac870502ea48f439e80f882eb05d4270857e800b17fc00240fd8bfe14ac2ee87550eb61c54002c3c7079a150435b8770800713ec50040018f36110c1dc85cf1102110c2248f650886111c7ac879b0bd60ee42e788e90b0e12dc00083b307c621dc4d7817703b213ec46f879a8003161c25b879b0bd6110c1dc85cf03be23a433f88650c261424225844d0b621eec40787c703e607c404f8001080a03f4317400187721e6c2e785eb089611340ef88e90b621eec0f9809f03e2161c25b848b088619fc43286130a121f1c256856100021e6c2f584430772173c0ef88e90cfe219430984ad1c0e12d2000c0f702561e6c2f58443000a000c00080d1041a0824726840b03721eac03b44b5896a106c45d462f82821e6c2f58443080a10cc30b862f041a07140bb830b01a2075c09688b08b0f0ee43cd85cf0bd6112c22681df11d216c43dd86290b0e35e43cd89b70b2e271a317c4431f3118a61fd84691d6619e43ab45878f36254c2cb894a896b13ec40a88ce895b110c6dc886a87371e6c2218809088e380c2248e0d0b0e351c07b81b3000600042568077073621ec22484431c1a111c701862f0c521a9c70d8691096a) (ReplayFast.packedGroup 6 0x18ac4c889990b9e24d443287a50d55266602c862b16c126463158c868e430c5ca74462b80b21c8431589910b9e03ec49a886510de1e94407929f2022471415d8141154a35545d6499193222636a778b148c571c8402c898d0b9e18ac49a886510de1e944079341253e503c15d8cb4932f1004a20498d80b226344c8c5cd16dd26364c687208d771b3c35d498d926a21bc40782bb26822652390c9910b9e24d443286878f4a4a7c6494507a32a03444c644d58ac21d7c39891950ee600ac06886cf0dd6141428384d50d0e1c824c8c059169126360c887310ee6161436784730a0d262629585dd07f61c2c6db894fa45a43024a5c5cf0b962d6a1cbc0f1072d25066728c89281e2d8a49fd3a703ad24c60c88601129d015e145805690f30c5c6324041808243da355cecb298e052c66b463399ba32247658b628c5718ac0c886328c5714ac315863387f6252a315c70b0bba3472312ca23281e296a304c6090c4a1244aa546259ebe12a471f46099e963d4424e8e3c8a4b0fec38486328a372aac267c59917a502d605a8a271422051452f447b8a1a29fa04ac4c90cde11c202cc0590c12025202cc0950c5601620cac0db1ff1016623d8059012a17fc39881950a3511ee02c80950a4a4c1c30385230a3621e40b18625211211ec02d84c9099e1aac2384879923e434c84445259766025228dca0d0c0e149428d8f668c574f0c39885ff0a5615fc03485df02ce35941fc887902aa18aa43cc3f90871160e2f5945480b3181c2918058872f1c1c75d41958b0624c443c418b832a062c1cb4859927e518a413c31715951cfe0be91a68c8b1dbc3b892e310b11896210873f07f2078c7998e4f23c60a340d2819d004911fe28c8cda860344dc0bb92d10391025604a8a8b012a262418081670e1646fc23f85cd14fd0e5e09d905c860302549ff85e90c0e29fc413809513124ffc53f8941060226344c1864507f207ac4c8828b0c4a065ca5c9483083a0e5c994869f202a02ec04e88e905e20b3a4a0c09513122504180498d930623044a049838bc21cd425549418c8a4ffc23fc5e90c0e29fc23f880d1006209e95786128c8b1784a67870d1012437c36586c9141a23a447386a90e950c061808989012a4ffc69d886f101e448c38e84bd07f2078c0f586070a4629fc4c8828b08fe23043128197083a42aca5c9483072e1a7c05d88e90c8918964ca8a39131a298223fc407142a24945304301931202549ff8d3b10ce1ebc891871d10c617a42f083f9299e202486f88e9060210e4312814102a604ec23f8585128205dc0d28a0703920e9c5184301904e34ec437880f080e4a543678a7f13220c041858983086d0c06145842326ea0c024c8c44714a926361ef89869317027c1184989812a29ca4c3c40710c621bc9f4880f105926162868a7c93070ec450a49318b0a260423d89310c4926062da91d092fb1434a2d497987aa37624bbc4072755135e04e932909ae239a250ce75094239ac7f24975880e1044a60497393a602724b6c95f15c20e7c56a49638d521aac07f46e188461b824afc3a7075a31f24a5cb9b129643024a9c72b11d1252e36586c911cd24fe00d8533246524ee18f8d2e923b0e7c4ca42bb87be258a114c195127d04ee05d813a82b3172c0ac41f78682517204ac09503ee08a415d94ef0c43173468542bb8bd60fe40f18aed19ba14642e6861310c64094839890d21a23144658828b0e72107482082bb0bbe18846b284390c56069406a84d30a0611cc2c242bb83c64c1c48e9462845307dc04a85eb07f2104c114893b0a56177c6cd86211aca189421c862b21821c2c15d82c30aae35b423d8941100a218c32d8af52756324a49dc229012a0c84a7748c5883a517243cc3f90b6a14cc3128439018605c2114c095061a173466d41f787f2181c0ff85a903ee4c1c82e84bd029a02ec01288c5127614947b38d150b2e33ea0fbc5a907f207fc04a81f7260e41746d784bd029a02ec012893b04520c862e585cd1a0108a62f586070c26516c43180d11282017c2918e5483ef16a41fc81ff012a50b4983905d097a053405d80251276104c077c5eb10f2184a04ac1f7012a03bc5ef84070452366c5e78aab0b9a0c84437880f128724945d34229928a178482e8bcf013e2aac190822910ca2e9c4158e63299d08a64a284070bd20f7c49283ad101a231c4018599128507de04a8bc301df4d2c0fb860103361784983905d017608a410b821501de247c38694cf058e525a0cdc601084640ac10b819b04e125162e585cd1795250e32d8bca82b31734681409582b202545e18bcf17be14642e68ba7080e17a41ef831f21990ede1db82e489d320bc269931109d124fe0c580249277142428d808108f6132249bc50d150113ee20780db09f5056679981588c1316a4304415982b20cf497680bb004a06540ea4609a60e41740a680bb004a065439886090b0924ce20884fa83ef0fe42ef862503ee10e2498c0bb069902562d4933926c246b40a68025012a4172460c5a9267206442c28d89225201942da8025012a189230ac6151b7d21fe0639055150e24b449788c110fd24be3c080c6925b031c495c08f1b5e401231dc3db005f0d8490390070c7600ba494c2c3011d248e04c8c62923f00540048170923b04dca2e491b8072540a1a2c5e10689246658085991a1d))) (q (ReplayFast.packedGroup 6 0x3f6c4e7860113b631744ef89e11642117c5b849e187c6173c20185e70c264334431830f1142498c61049df93be100c4f08b710dae498ca4788ad1f4e203c49280fb168127862e785e70c26218c45092631a15277e54b8af70b9e110a4eec30f2781276e7ed89cf0b9a179cabe88650f4a276c5658b3920224d8c0a08db718c9276e2e685e72afa21943d28447160a2e048089363028236dc68a49d9965e0aec59649d787c650324eac0a9062249724e7c03519b6273c62749d1815e45224e7cb6115d617342f389cf181e370c05786bd22924dc467149cf87f62bac92886571fb627442f385cd0c1e55c44318c8721be4d9c10e85b5139d274636b8cf0939f41cc26985e70c02140423994fa939b051c640446f87c2441204cc5e713461e2443486570c1900d682e83fd0bc202649b39251000a00d20b1cec524c504e61fa816303f5026630092c70bc241749a58099027211ba3d0c5cd0f421e8c415886909de16b430749cb989e0c4460749c78a1a29ba4e1c70b0aad26fe6c2831d17d526f60538c1e8e4700d482e4005800a415439149b5881a26d21e9d2f107a526de36b8a4e935f26dc52b4879a83641ea391c005083621e41f68723135d161e2cc8586936f433c51d43d383464e8c1e949b58822293a4d7ca3914aa2a2c24b8a7e935b28740a28a4c93531cd435049a5a14235b416549a38bce49e2020c32305160fb4020499f8b9e45224cdc52b2a8d26663359418872b3c6c1ca8f3c932316d42c443d383464bfc1e9498d851a02724c4c03d0072156243cc00520aa21e2020d06700820b2a4c1cadf15f651d456948798c0e21e445ec0f10a4622f24a9c75712a61d22490c43d09992306364896286e30dc478448bd8e0e3bca1b8c3711cce097c7d5437184ea396a135c371117a09ac9c448bd9e16097478e48b185be319243cc005083241da43bc1bb1c5d06be0d78e2f1c7607147214545a97e3dd42a28f4e90b33cf47b381c71c8108a611481d88f9b079c3e646c78bd655bc48646ab8b6a2604937857e8c9f0b3c33b82c8834b092c0d2884e8b8b146462e4597a2ca503a1cbc5cf0b2e56321abcae115fa389454d41058b9e55e2002c005020a29cc3ba8a7f151617fc7ed93190e6228e452a847b0317134c06d85c4820b240c0828159a1be1c34422821c820b14543038523020a05640c5942d0a2a338c66d8c8719e22d842f384d30ea2077c35580a70f621edc3d287ff105e219432782308317041428a86070a4605641cb898319b62f0c678835701aa509c0c587c30b0a1e242398208872f4b1c36485e11306078c30088c110b10d5ea16851519c6321c57585e7039b05242cc88b10c1d05667ed931909a904160028775072e056468581050e1a1e646c186bd0d8e2e02082c0050eea0e5c1fd8d0b02b232941ef810517be10146fc93250f7e2e0441585e1258e1af46ef8df2820b00143ba8397194a179c6858d1502b2145408288771702029c8a4952b160904161ef85e71306360c96388c10df61af458283ad02921664307886510ce21bc3f6882b0f5e203c1ab8df3039a0ef4082842e872f181c29185151fb64c641cb4877994a34546858b8118de0f7ca078519014e0c5c20187b70f4a1e8c403810f085e03441cf81a319951bb63038e008c67313c4868bc2800b00143198a728cbb036c2c1465799c6166457546338c0e001423f8e008c5718040c886e08b47177471044d581e21352283c7a310d224d226acebb01af035406b8b9485fb1c341684005800a05a2168c36d23fa436a119c4010806293a10ec8e90f3105a6303852308f63dba013c4690cf20b42002c02721ba0012088c46702d103ee86f852b27d62624474847929f5009e08880270b9e03ec10e8bce843f101c2008bb6843b173c43b41c19242522a088c0270a2a173c49a88690f4621bc40788650f4a4044a45809f043a108c145860107c6173c00283f3120a0bf40cd902b04660344164830b05ee10d421b88d1022242d420081c115c1087601385cf126a21943d2929f10de203c1f18005120a0874a5e8435062e317210ec5cf126a21bc40788650f4a218c83985e70a2a0f8c39885070ee61b3c10e9363104e10d42d184011581087643c84350b46100461f40599a06051c57b402780b23e9c4c680591f4e24d443190731142179c28a8005068e016414b86070a4618ac10f8da31b4e066c01382330e1a3c247b58667043a1f2444786fd0dd61bb49d787ff09a62dc217ec42305160cf40c890d704e203440ae81d700de4e041858110843f437c8ca90b505fa09dc78d86570e22087c26a8f6a8c573f6c59c865d170102d628c8b6e800b00145398059000a532c05a862b0c6621943d288bd202118ce2f3957d14fd18ae02c8005145108262f384d30a1a140a05ac20900b20014514862b10ca21bc3d2880f2022503c15d8141016a3554534462b80b200141048a290bce532cabe8a83281e052c3d28807057618ac8698a668c572a2c1d592be861b036ca2d420994c2001602c862b1322266c31980050b9e24d44318865204a1e9476591c517762b8c18693c719ba37346534005961e03542f3899910c64094a138209000a2d8a4ccc9350b9a2d62319c99b0a56264431580590a2a179c4cc85cf126a218c43288a120e61e9476591c515c644a438e93510a0e329c96586329337) (q (ReplayFast.packedGroup 6 0x1460f85e9173232e4196947697371664ab94b2d87a617a43af801f15ea0fc4a398d010b322cb460f921319722e645e788d516de395c36b80f3028e05bc76d4b99a8e634049b795730f7e324c3d2939329fe2dba596d4731a020ca46e08b9928ee2f3c3e08cb90f5e05f4ab98c9327262dbc0a38b2c97330ca46e09477179e4dbc65c4b9597222ddc5a481cd14512e465c8859913a256545fc4b91997e326cab68c2487a70f4c0029567003d2d965e981cd174d11063d8940e87a7007c1f88b6508324d046e089c7088247ec72b83d3023651ec286837096cb1d7c0799473243a41ec24b851b176a1b5c1238fb8965b0ea40e44b239436146450d8b23039a2c6a37bc4110ea21bda58cc6fb29bd2c264ce884b29fd29de5b28a77265e304a580c3ed065246ba579ce49038e3d0a574d4731f4d2b560028c2e959b441c0fd48b7815222da561c5e71583212c0ba4abf8dae2f7a554c86320e6238254dd0d1023115fe839902503c2134c28084730afe161429381770ffe0f0410542cf879e316a166cb092a822e42147c9951af2301211bc0b911d20b3c166828f13a608dc07f4a6996ae35e46034a45960a166468a4a31971e35e458b4a13945235e45244a118a3224da506c5cd0bd2184c503c8650f4a280e5c68d791629280650080a701522c62500cd57143927fe9ca8a2b015e292a4fec311185d27ee43189f98bce05d24f1cc4529b22e7a4ebc41b003d272e28c8a14938f110408f91fa937f06dc4f149a39a020e9ca7949918a2a271a4bcc7751d3920b6203882c84db102c1364647863a191a4b6c5cf1d6120ee2f2883a92d3272c4a6c0f7137d238628689a288f7145423d436386c64e3a46cc3f312f11dde2c59414882b10543bb4891881a224243fc77511c1087e202821e8e5b001443f43438e5a0d0a058c94d0161118620e8460849f109c12744f58be613d200bc7eb002d20ee2e5883a8f0b10143c244558b161152457c59329b922460c088ae90db0fa49df48558be2560a3cdc5cf0c1d1b4620184051739116e201840714ad0ede2008fce861b0014522401f861a1e6c00f845b0da21dd44938bcf18ba342c86789bb21a61f0c81286cf19721f8c40283a7076d1e6e22d86d1003e179c4938bcf18ba433c22890251a16218c183899d078e494468047258a2a24da368c45b061a007c01a8fdb0da21bbe3ba8d0a8da3249c2f38fdb0c02342c62e8b6f080e1b5c22f85cf07c6510494a9275183e324c2cc83a701f6241465a46bf8b9e0f8c4634683874e275a267c50d0a22333222dc50d003d0c3600f802d8a1a336a00fc02d061a1dd400f8c6f061a007c4b690d3060e0f1c1ff925118ae2b2c5ce8c650b32133a186cc4f003f00b44b6801f06190ede2018313048e0edc217401f8eea007c5ef8b051a16116c385890326e2360c61786bd0b0f01b45c0445b8b9a17ac2018d1513be16642f0860f26ce21bc652880f075a0f7c189842e803f007c2c3845a8c4317acabb4587860e0f1c928873121a617fc2018321099e16640c58d00899f17ac72e860f02fa21944ca886d197d116e39885ff03162bd200fcaab060e0f1c92884cf060e0f1c9288945060e0f1c92890d3176a2f4c00f87a50fda4d8c58a8d8327261bec4878ba6861b336c22d830d092e33c222ecd7918210c3622d840f12da0c348698307078e4944a16845d194e161c66b445d8e6217fc0c5445b92da2f0a186caa315c60c3424b8aec861b17fc55187310315036634187511056078426980d90da21fec377872508b6224495086bf0f3500b622e830d1322188401688550b9a317242acacb080a17ac309886f101e249461b84050bd6184c4319025041605e4a2d805110ca17840b394cf0d7a31bca478e9d18ba1a0c3a8882b03c2134c06c92a10da225a463287fb0dde116a016c45d0c4210142f5830d13221584394861310c6219443790250f4a203c1058855005a110c59c4855959a110c59d47298b9e1734599402d880a17ac56288d91522173474e861328b6218c432886f204a1e94407820b2022522ca8a813300a23eec01680a30e511886186896d17391176627830d932225b4186862108a217345e7444387c640440db935e861b27e44c8896d061a110c5ef445b88ba116c42a44478b9a111a4c8c99113fa434c18383c724a22bd465c8d0102fa172ca44499193f627f420285eb0b9a184c431886510de40943d2880f041605dc4c88d35124a27fc86993c3186230fc9c99363165d26464ff89fb13fa10142f585cd0c26218c812820b02ee21bc40790730bfe1cc486989bb15821b3c15d84d3157e14049b38473132127fe4fe85cd061a27ea4fec96d179e25b45ce89fb12da179c2e6861310de203c4e78aaa93f725b44fc8c47172a17ac56185cd0c26218c81290d121a630ea4fcc96d19b6179c2e6861310c640948678bc293ef2c3c6d58ba28cbb103c32e49f58b9a172c57949d18b9a27424f9cd791b562fc24f7d4b3169927961f0936c93b70c3c55d49cf862637724b6c9cf1fb6276c3ba8c6f139e276c3ba8fdb1a16273c4ed8fdb006a1dd44f2896c8f4f183c3d389d492db25b42f385cd170230bc4ef89ed9b8627ae35e937092db100c54d8abd1b860c3c35e8d770f324d044b649e58eea179c4f0c5cd12062c144efcb812af634524edc03513b5277620189dc93b7) (ReplayFast.packedGroup 6 0x184c00288f48faf0074582801d0fae0a1c3f488f590de203c2098abb0afe2baa410c82115751fa600e87d710c622846b0871d003e0c9484b85fe8a6314c43f44287803a0a1c4e5801d0dda0a1e58287d710c6007c20b8327288a0a2c1ea88650f4a51cc912907920420a1c410cd7915311f5e2f585cd124e184a1b8c31d07c21f5a155c31b05550a1e5478aaf156e2ac41f38287281d007600f931906e223d41578371003a173400f841728e64b8451c851917be17a45b24371803e4c6447a801d000a181c5c1851906e22e5405488211783032ca1b4b95985e25b63ba8c0e86e32e0c28c85eb003a00142e6801f082e51cc90e92e112da14642f585cd0f4e2e5430792c70b321af41b88c9a92db25b45fc4b8391ea00744fe8b1994e62a6e3ba8a8a940f281c4ff80af0eea288a503ca430eea292a4fed285003d278698c801e8e4751cc970872291eb007423d88f492db073461248f5803a1bb232bc40709f917fe450902527da27c40bb926681b31074877401d803e4c6406c801d13fa17342ff82af0bd60ff492886570eea291446945ff81b200744fe8863204a0abc2f590d102324b1c6c186ff0e120ff492885e126ce078c00f841d2502224c47a8ce681b327e42ff896d01b2007400f931910de203c10f892513574e4c5d3496d93f217fc437880f01b200742f0928121a62f7c4bb8d91174d17fe06c85fe82cb05940aa80df81be038c01240d98bd605d406c85eb003a218c8128a9a81b317ac0ba80d9080a17ac00e801f10c621bc812880f0c2e0834492817701a205e439c91d30c9f2fe42bfc319278105e620e81e307f20a2c0608f3681b317ac0ba801d250227f486983fd0bc217342b0802d0afe33c44328863114240941ba85eb0b9a4fb441292ef1ac205ec0bc89ab19c60364607457f90ca20ac295870b2182155c35e84572541110e22c92a086b7193c182401d93fa007c2219319003a0abe5e1877517bd007600f93190afe0abc2028775185e00745c042afa63233c42f585cd181e2d841f480af1af21ec43db87b5204a1f643f790d127da32bc0bb873923a6321c1d7822d028a51441ad83c30df60abc35e89810ea915fe98c85eb0afe1dd428689e08aff4c6448185eb0afe195e2e6865711a515fe48185eb10c6219481287a521a215fc4a08dff196115fe4128caf01a2167a221c9fd003e15fc2218a0713f1110e2f5896d02ea17ac431886510de40943d2880f0c2e05dc2218b190f4e1ce48e9496d8bd605d45b088650f4a35e4607457f93f2007c98c857f12da2e0c10f8b1510de203c43287a507c64d8c808843302820e9c6db8bae9707007c192828b083a0fec2cf80d101c62aa41ec86cf28ba42ac82d8341049a08da4b6c57f0bff27f45e1457f93fa007c2f5896d02ea1cc400f90b50d9e17fc2f5886310ca21bc81287a5101e43442bf84050c2e24940bb8443132a34cc5a4457f805a17ac2e6857e92db17ac5e08174837f0f8c5c1896d26be1ec40df925a978317ac431886510de40943d2880f21a22f042028617041a110c068859f13292f062f58863204a43442e68caf10ca1e944318325212e2d8c2cf8dab01c632241ec9040972317a40ba4b83a0220f8c4b681c526bd2c6620289251691117622e8b6295ef17ac5cd49fda4d2007a28dc5e9064e105ca39902113fa173428d861093fb173443287a51b562e9a4ebc50d22d1271e06888e08f4f218c43290250f4a4344147478b90c6219481287a521a229a2392cdab1af22e0a310c86310ca40943d290d10b5b36ac63e45ab90ca27e22c4c0d112650f4e3f88059905e36fa00fc01f08360162128c51914a90876425879a80b3016462e8059003e31bca3985cd0bd22b2c6328599043a001452a8beb0a32094430780a9167221949638d83272620ac3cb86bd0df630dc277814927150876565947318ca16642f483f1043a23549c98b9d186e484c1e9421d959617a4a3985cd167208745ce93411b82395c2868b90843b2ce4565947318ca16642f4821d17ba2faa10ed47318ca2b2c194821d28ee30dc1e9d57318850dc6054831b1ba21e2c155405980b2172c2e6801f062351cc6804059803e106c02c42518a32029c082c147133e07bc2d685ab0f6e1ed4417883d09de2c642a5405987a60944002810518422bdc540801f28e61c94681859905120c443638bd111aa2dc47f5886d0f6a1e9435e883d10ca4bd4a6f860f0bba1bec2d58d0300b2152a082c3d3160a188400f83d304a21e9c6e594730b12007c1e982511422188400289fd28e61e9c0828faf06e104161448d7907d221b45228d150f6a041435e8147107a16ac98d94de8f4f51cc0028a11157a114c61386c7171e235459589ff0bce267a310c3d304a22a2a2c4c8d517aa16641b8c5190bce1e9a128c9d704a20f4c6854251803e106c1e9801f0c4214341288b8111aa2f7a128cb0504a2395c5ef421da6ce16cc2da90df0e1a51cc1f88329043a408439a83cf0e8e0bf4348858884a351cc6098a4507e22f0420c86011b82271c9cb91fb12b2094408d947b06e12f065e08ba898274d045ef4621803e0f4c286862128e6291258cc6bd16312f7628689d0979735e4057917e9783179caca4bb18a1a53825ccc50d2b292cb62f5956887a7007c1e98b2d000a2bd453f8c1f17322f3c46a8e8116dd2e66a398d010b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c2f2851b061a54bc59c451b8b9a17942c9861110ca1e946d58d790a360c9c914905517f1146e2f28b01061a2faa26bc00f1a32003c674800f0bd22dec0ba886310ca22843d2804b0c5e35e463480fd185103ee00780fb1a3233c4a5784d717be17342c98611003a1e2c82a89e289af52bc5ef85cd0b26184443287a5003a31bc5c083271b5648a46524461a8e6318207dc00f0b9a03ec166cce9009a2f0a0b2c1650a0103ee230800f295e164c2e6804d0a1a183443188a11aa6263c16680fb0a362e4a166c5930b9a0134286952f059a27145064461801e49a4351441b97ae53646614363842a0e4409441a1883e40ac10985b303410c362e682f78a1a058a15fc50d0e3e11520d2c0e52796090a0d1cd5324c62cba0d0c53d0a8e06641b28861025200e40fe419ba696441c9834167974651ac5de41658ad61ffa0aacac11af103ee0268d531619013620982be803f0bf46ea401d881e0afa007c00f003a2bd2007c01d003e068400f9319001e001450780fb003a05940ce815502ce0f840268d0a82cf001460f404d8bd20014190804c82ab0ff42f081e30a56059c3858db7218204442ab93530d9a1acc2a8860102aa0bda026c04d0336432a0cec407080232ea0cdc8c7074e066a0b2c00f000a03ec4fe801f07fa17840ce841d03c6195482e8d6929260a44a3190ab0a5643049a983330609003e00f93190346007c07d88fb141e0074007816518420f8417b4165803e007407d8a0f0346003c47d85e902ca0f840888b8702ce23544ce8c1882cb007407d8a0f003e23ec0d1800f02ab04644aa8bce801f23ec0d2819d001e342c2f4811119260eb419088c7009b1664680400f87fa178420e81e30a561c2c6db90c10686055444993530d9a268435881650612092c026800f06ca135a17bc1a517a232ec2f5860a84730eb447a41a5880e10145e8419d8e7210740f183f508c20cec86f91d3034a1c9c07f819d053e19ec11c802506d60a441b141a3a50203ea0cdca67063a2ffa088c3e107be2fca07dc01d003e068c08880fb0eea4c645b840fb834603ec00e8111144a0014590831d11c6007c42b8b11084618049a08217169e10042f38515219a171c7d34111803a068c00f81110eea4c646854111803a03ec00281a30c0e007c0df86ef084618048158111033642d423d852305ee3cac53f831d183d066e20d8a80822303ec00f801d034606fc37784230c02085c0cd9341000a04442e389e0822300142e78407288217a49ee8613133a167453b830d246229740888984861b24d418646ef800a28d49978b86834727f430380fb000a032c00e8b5914de30240528991286d03ee00e801f01f6068698c86ef141d03ee00e8b6f003e26fc21180e50b5e068c3008a0f003a173c0d0931919760e9c2008d6b2882340c64a80fb0b8d068650789bf003e108c07285af0342068c00e85e912ce171c4f0899d1a01259e1928966937f283c00e8b6f179e06fe1f185cf0bd610140df8611118e26fc1584a0f803a27f466d4a079b5631fa4f0c86510de1e9440793632a2a0e9c65a49d196b233746048cd70bd22c224b3c28b16d923d61d38c7291c70f841f18b2091ab218c81290d119711e6e03883a90395106e9978c20806b2c446d58ba480472ad4507932d152d0076011801d0c02007ca8e847a8047008c00e803508363f6c229cb050eea2baa20dc035003e0074300951d000a235420d94730c0e148c06585cd160a348c54c882115f6179c26987511ab61ec43db87a50f3500d6303801d0046114c4718005003e148c98c8b95006a032c74880a9140d22fe192896701720fec82c86c288a7007c00e86012a3a0014303852308362354a3980cb117e043c2e684530bd2285a45fca49151617a454189d114511e6e3ff882f10ca08c429c879a8a0f0a841a9421987460862011c01d0046238c00f850703362854997934b1531141e0028aba821f02a474840238046007c00e90b50d9e465406885e7155205d2011c50d0046238c00e85cd11ea043c56a83e115160c7445f8cca821f17340d180d115aa2a2c18e80a90a0e043a47ac02311c617342f4861310de203c47a89e107c2193441683a714d5278647a80230b9a17a4309886f101e21943d288e313c24a7c49d8994820b0f841ef8a3e8047238c23d801d00462354678801d11c6008c0828a450152196c432882b2909291646a8a72820b23540028c0e8047238c00286070196041401180a9286d008e08288e3000a032c3038a4500462c7a522c8e3000a1734a398453003e51cc002801d084617342f48a4525c22c8a522c65b10ca1e942f49473000a1734053868b0c4e267c1d98bf50f96221638e8884942f2ca484d899f184904164718a7311c600142e69473142e27fc5158a45020a2a1250bc0050b9a17a43098a1390ca1e9450949e1800a2922229c9ff1656309c229810491eb4d0400e48e3803a1804a8e801e8b8f18040f2852b0bba1c2c2e38d1d0aae533c33a86b30d99233e4378401074e37ba3f4c7a514d11f5e2f383d3919e05d2143c3d311690076143801d15550a1e4f0801d160a1f5c0028287003a007c303877513962aec57583f1082e4b84569947b045a4baa3ebc01d160a0a1c00e801f0eea49a457542878bd600742e682870fae00144e5861310de203c3f48aed142e238c55e47e98bd6) (ReplayFast.packedGroup 6 0xe9c200818105fe503412283b4861b184443287a507e60f8c0f98d95013e0c341ff8401297a087c5368cc10516039419281e527d638641ad430d87c60c32232c5e50b2611941f18b8088cb1844437880f080610cc1d38cca859b257c16685e50b26184443287a508ca10042d68b5688cb1844437880f124a231c1f18b4a859b1eac16643bb8b9a0eec19d84650bca164c308886310ca40943d294a90afe193c58b8e1f167515fe34586108a3721943d2864e88cb2df40df8bd9051b0cec20f81e528ba0a341f992030a350eee1dd85cd0bca164c30888650f4a32948e28b80877717346508b7d158636aa166cca128822df209dc01f059a007c2e683bb0b26448c38f8465027615fc36f8118853f0a7c9fa47158e1a092ca6746df82760cec00f846507761b7c2bfc5cd0b2634ec43287a522461c7c2bf828e8c170f541e5836c8aff17342c98d3b10de203c203857f0b9a164c69d88650f4a193c59443bb88ca04ec00f800f0c161e6c38a880d1006366c1dd47158e2a30a23cdc79b101a200c5c8479b8ef61c561f0871510591dee60186831649182e00f800f0c1604ec19d86df8bc23512305c60b100e1e945bd8d791851193e80881412aa1119600f800f08ca1734327859322461c7c53585cd0b26448c38f8407252a1b3c02686df176a272462146df8b9a164c69d868b90de203c4e7464f950e4a04327441b922a106a327c5e901f6330c3418b7a88cb04ec00f85cd001e11942c98d3b10de203c32781e320824a044e78a548c9f173423285931a7621bc40789cf076221fc6ff8b3888cb2a1c9408464877717341dd44658c16201c3d2955108ca2dea305c3b12a2a2dea1ddc9151a7504ee00f813b059b196c027c86f101e0ec4027413b803e003c09d82cd14c2164c1dd85cd1a7621bc40784070c9d0eee94083bb07c62d221ddc5e90b9a164c203830d8762231a166cc9f027717a44bb80fb901a200c0ba407187be0c6411682a907860d4a00fc01f19e2003c07d801f018e1734038813b07ee29cc32d88631142354c38683bb200e0b34657824b9ae21ad4819910e827701c407d801f0b9a29cc32d88650f4a27cc5b08c0f001e031c539865b015221943cb882b0b9a321c1fe8df30d7a401c86086fb28d6338a089ca431af2288a038c5cd001e03ec00f80c7077629cc32d88631142354c0388caf07f2078c19d938723ca0b3420f920304a621448f180670332030e4e98d7080e3003c07d801f018e29cc32d88631142354c65780fb003e003c063933f0b260eec539865b10ce1ebc43487a30a32182c1868c4f190e107c0f1828b28ba0d04038877b106e0a2c20f809f018604ec089827104960c2c17f43bb8b9a003c07d801f018e164c99f861110c6219445087a51aa629cc5b093a102820eecaa88cae87772d843458c86861b164c186401f81f6007c1dd46278a3217346e881cd839a309a1ddc00f077624b454592d70b9a17942c9861110ce1ebc66581810f350eee0078a8b0a320eec4ff862716fa2cac2c986de8c4f146468c85e5265a267ca398c2687772a2c28c85cd0e5a17942c9860f10d21e8c1dd8b8101fa029c0388113062a31ba1ddc8650f4a2e047658ca4812715241dd8092803f03ec303801f0c4e146470046ef829222ba313c5cd001e24b402686268d470c24449908e8c4f518451c456b8e3e4aca279c6070a463d9a00fc0fb0a1a15ac00f84f30c4e13cc0658607165202a441846278b9a17a42c9861110c622846a98865265a010490e9473180113ce2e685e90b26284c30840418f2e1e942c985cd0a52051c0f7836709be152200fc56b0b261a8c2e6801f0a3228a43b1886310ca22843d28d531b5629ac53080fd0ddd007e2b585e90b26173430688631142354c3518815003e01044ca832328ed01062f485930b9a1834432882b0f4a218c45080a70c4e0ecc3b386cf09e6519c020401f8d4615ac40a85e90b26173430688631142354c43287a5003e265405381ef2899007e351856b102a173447185e90b260fb459c94c30e3a51cc5bb81cd16920cec00f48e38bd2164c2e6860d10ca1e9405393a10d1607bc0a0955111ab51cc64d48158b9a20542f4859301fa2984aca8a28902b17a42c9860d10c622846a98a6b14525654377c3ed14aa2984a618d710e3a45e43868dd50e8e019c85646b3864646ba2b5c00f0ad51a8e2f485cd001e15ac2c9804d0c2221943d28a03001e15ac2e685e90b26184443188a11aa6013460e8bb48ad72a1c396881481f703ec2b5800f1a32164c2f285cd0a1a532430646218b2650e22b5c0fb001e17a42b58621023233a46a9871f1bb606044538c870f0e366c8218ce28cf72efc4808caa8c4315ac07d800f0c1614f42f48ce90b260c34627824303322392305c5cd0599171e19490788ad703ec00792d70b9a0464206856b25ae04641f785cd0a1a564c927893c8ad7164c38f8d248a371c348f291fd04a6067c8f144d790ca1e946d58621175103ee07d84d70a3615ac678459da7921a9a2b5c5930bca173430888650f4a10645c08dab1af2329461783eb1a4d146e26b80fb0a36164c2f285cd0c22218c4508d53195e17942c985cd0c2221943d281e516c236ac6bc830d190e303c8208c4e8aa34ad46a9451b8b2617942e6861110c622846a9851b0b9a184443287a5051e0c3482a8c428a37)) (q (ReplayFast.packedGroup 6 0x219443787a5101e4db4147430196a6179c4678174859b003c00e81670b9a2dec2f285930c22218c81294a9162909962e68b250bca14340ba885510c621bc58387f3101e4dec57c8b1d0e3a0e9c200818120a64db20b3c101003a007c00783e30b9a059c9bd82650ec6219443787a5101e35e46d5936326da2fbc86e8c0084cb09943bd80fb8bce03ea0b3c1bf0b9a059c3b188650f4a35e49b1872521ba2e220b3cac302cd0406007801f003a040418089030b9a164c2f2861110c64094a54886f101e21943cb87a505660b349bd869b068e47144ec43018b9a164c2f2861110c621bc40788650f2e1e942018925059b240c81294a90566109c12c8c9b26c62d22159cb1501262f4a0fdc42711fa1552080c5cd020207ec213937b0d3609643608b37288230d2080c90307f60b540fd81e5084e180c9bd8259121219140808eea853f109c0f2828b234a0c9407290410aaa113417f41fb96f606fc5eb401d803a03dc28c86ec83931bec4448dbe8277164c7b3401d803a007c007813b039207ec14f8bb30b9a17942c9861110ca1e94431884307ee0acc6bc937b169a06049288af9119a2d6a159c3f70b9a17942c9861110ca1e5c3d28863163e024c9288c0a853f30345d98b5d04cb2b0c6bc41fb82764e4c0fd42198bca17343de8ce283f7072409d801d003e17340078ce90bca164c308886310ca40943d28b851bc61cec4f741cb944e35e452341c9843204ea0b3cb131af22e2a09dc01f03922ecc2e6801f003a072409d81cb0bca164c30888650f2e0ff400792511b064b1c37d87090d9a1ac489081ab02ce164c0bf8efe8397003c09d8ce88393003c0e485931ef1072633f85aa82d327cc5b041018e0a2d140a48b72813344dc8ca8fcb020207ea00ec01d0132086400f85cd001e05a40638a650b26536451981e5084e180c89b93971c121a9c709416987e6007c2e6800f02d233a42f285930c22219c3d78caf030244dc7048fcb03960ea40e4814104ca0acc48842658c06109c0f293971f19072e21381e503960a2c072859c84b30fcc38687990fd61b2484141cb84b2173467485e50b26184443387af053e32bc1d481cb1f7e09947d6429f830232ba0b4c00f035605a414f81811df90a7e5d5817f1df90866981801e82a7143432e4099803a007c2e6800f02a602641fc82cd0bca164c30888670f5e0a7c5328a5b0302536410c8a3314e2109c30183d6853f17342c9829f195e53645e142cd81322a1c0b4829f81820fe489b94111f962b320b4c5cd0a1a19ea04cc5cd013217942c9861110ca1e941664153a50e007a00ec01d0e76007a09dd289003d007600e815302764a04539413b87f21aca04cc5cd158604ea00ec01f001e0a7c0a98169003a1ccc18087730d9e29cc00f85cd282200b48ca80d101310c061fa8168803b007c21085cd0b8e51841d78a2f003a29320b4c30d075e320a0a9c5cd02a617942c9861110ca1e941668b0102d1054e0078152853f007c007829f06b60ef453985cd0bca164c30888670f5e0fe4060830107eb17345e1801d189d0ef662583bb17662efa1ddc5eb114605d21dac0db1a790d6e3038b010a4611ec7ee430d96022a1a14fc01f001e4dec14f42cd990e47145b0409383be14a46ca81ef028e024a14fc5cd02a60a7c58085e50b26184443387af10ca1e941668a191b5628ba166c01d135a188214fc5e50b26184443387af10ca1e944fb801d0c4230cc0a28b3082a72a1c4fc85cd10ca1e94580813b96ba36ac64140c385220362027c5e107ea1c5200fc01f0186003c21580f7018e14640278d2881870b3409d801f0b9a003c0618153053e34642f285930c22218c433886f204a1ebc40794a9061a0d6c1da8a4b13ca29b21dac4230b260394109902b02ee16cc6e98141076207221adcb8f13ca2eda186c5e50b261844437880f297a0d341d3830c869b301c4ee8c44861b17942c9861110ce1ebc46383e1180e06049db429f885617344af8179053e031c53685e50b26225a14fc29f02f2257c2e6830d0bca164c4638611043e219c3d7824302ee4eda186c7ab198a10cc402880d204a200c69a8bd92a3a178c0ba429f82f2257c2e694bd1a3217942c988c682f30f841ef8bfa82a74a0454540c3859a04ec00f800f018605e40a9833b03c610741fa87270bc20a7a0d0c0e52a3a14f412185b30b7a0664332834c82a7030c2e68d190bca164c308886310de409440794a902a6068452589dd14ad068629e85e120ba02dc1a64179801e007c09d82cd0186173468c85e50b261844431886510de40943f6882b101e52a4545817917be03940d0830b1bb905e60bc85cd17da30e41f083ad124a417498384d30a1a10dc1de809f0282141c2774179880627744928bfa82a72e3c4ee8b9e8187173468c85e50b261844431886f204a203ca5481791516078c06190410619030e06083f91e6607ec29e815301850c364e78b9e82f334642e685e50b261844431902529520c34545817901ca2f7a186cd190b9a17942c9861110de203c9408a6308b62492166c13b003e10ac00782cd01ee14640638d2910ca1e9494f8b80859b04ec5c0813b003e003c1668d190b9a17942c9861110ca1e9409d8d79185d0b362e683bb059a34642f285930c22218c43790250fe6203ca548465061a28ac58b8b3b16ae0a2c21180e5064a) (q (ReplayFast.packedGroup 6 0x5a20bdcbd707fa4b1c6c1939324a219cc37f8c9f1a1a2bdc66191210d9e09dc5968c688277003c00e804107ea05ec2138af90e3a0acc2f2813b26f6437412c845b051e0d6c1d3840103022ddc594904307c221344078ee088b7164c2f285cd176111260c0904286b74d8c6bc8c248277164c2f28af90e3a17349bd813b169226540c0835b102104ee9bd850d0275106e621806d180904ee1f185930bca565409d8c7b12060e9c0c094f319350ace00e800f00820fd40bd8af90e3a033c36784270856031c5bd937b19860edc1d382b304b2397c61442b396f617343178c9f0f621a048398177138e15520bdc041003a003c1fa877502f614342e68855056505ee5eb8b7b0bd605ec86e873b122a34346618147074e1cfa0bdc5eb16f618bc64f87b1204a41cc30b90d102f6330c89087330a1a1b3c01584d32b2a4804280862d228a44ea1fac77508561f6c1fa85e107fa360c9b392510df6329468a81490a1a22ba1fac5e50eea17345c083f5194a437428689de87eb164c2f28b9887530eb41ef842e87170e9c0804219a04e04061f084031c69024e1d6956a808300740078093043201045d983fd258e360c08087db24a21af437d930720ba050404f81ef8b9a338c294805980b2152a020c041043217340078b6119d2303c2f285930751059634d8427019e2be489b84491aa20e2c901404187f60864049800f16c233a42f285930082109c12c8c87005a5652020c5930bca077c2e68cf124a21d446718529028e0104432860f02ca07bc27184dd12710ea66bc87a510ca0ea21dec57710c50e263d888431a3d08663c0809282cb1ec41de87b48127024c9448bc30126086494492c71b0619cc1fe81e3001e059436686b50d6233a4016817f0b2617ac2e6860f1cba218c3d383ff081e409485783db189e36ec1c4904a82cb024c10c9289001e33a42c9817f12064e4c0b28ce3190e2bdc65743a9805a183a191c3ef249d0c363838a5482cb1ccc89081650055086604992891786003c5b08ce9005a05fc2c985eb03c2173430795951cba218c64383c121ba0862180cbb11af10ace58a85930bca1734307959510c621945d387a50f2e437415941cd9762280a0b2c6cf02c904ee2e6860f10ca1e94aca8d7917f1024e049813b061a33c4007801d0602360c37d85e10b9a073428c893717be4634934814118de103c85484b0839b003c00e8301258e360c33986cd0df60404a5785cd0c1e218c4328869204a1e5c3d1939328e6135c2e68d2b1b760ffc20780d108b6543419383f5039a51ac20d430d801e007404983010276360c37d83fd0bc2173418682af21224944277430d803a003c1808d830df60ff408094af0b9a0c8c9c99473061a1d440f090910f7e1e5c1d48529254a1fea1d4c7c10fea1efc3d28c9b1122484c14743239b061bec1fe8465272651cc186cba717a651ac41c87f3242622445da430187fa178408094af0fb624b45eb939328e646349349213028231a46618301082205f41d491768277024c2f0800f003a0404a5785cd02760c3428c83231b3e24da277d3670f7e338c643879728d50c8e6c186fb0bc2367c51c93931206104c5308a83029242a2186cd830df61784186832312064d9c67286ef19110c8e1868d830df6183c4318865204a1e5c19193931206135e5d4946b17a90c8e9638d830ce61bec6958dbb07fe103c068939312061bfc22d832305160c1222dcc6728d630e2186cd830df611949c9890302d32e9c3778bd28277367c4964093801e007408094af0b9a024c22d813b02d22f7c6788b81185e35e43d887b5204a20f469583c1061a12c6a398d1482d317343a88169055e2c5450194730f621ed41de8bd282d317340f0817f21221efc3e087a50f0e12c4a3990dd02d112c63cb87510b9a12c45bb85291a3e1fec38f8dc5132a05040a49551169112c63d28d790082309209dc5cd0276183c43287a508ba28c41f892130f1504ee2e68465055e51cc09d446582fe104c72e445ba95e1f6c61483f124a234345ee8b7a8127003c00e81010a1a024a1d9c145277904062c985990fb651cc6864093a95e173422d8101055e51cc09d8b1717aa183c43188650f4a1e5c049413b8b9a2c545e9804122d104062e6817f0c1e397443188650766104c20590250f4a1194658813b01fa0402232c3fb24a230746728d9516c5116ea5787db183a183c4319025198639fc5eb413b9cba104c09d416583c217942e684d30a1a183c72e8863078241cc0b2444d8a1a55da12dc53d0a8e037412d84b104460f2405e8365033e4a4a210d06b2085106e6e88a6287eb32743138a84839b2fec0e68a4a80b3016441f43d78e3e41ba1dec83d06190d6e3fb880311a50c360ef9598860352bc5ec8d0f198a2e6c65042cf859e1e6209dc60f1cba135c2058b56820343447348d2a803f1c4c3a7401d81f6007c0808bb3001e007c00e810102761734180829510c621948128797295217841fe939324a21d6c6c188930df6128c3589121128610045d0946b175d0c062e6830107fa49446c186ff0e1209dc890841a86031cf4492939317ee277461a413b82024a0400e842b001e181c063852308f604ea14ac5e505290b3618c8b8c84cb045c82e416792d2371a04cc3f901820262080c01f02ce040400e85cd001e09941f082cd26f60c042f285930c22) (ReplayFast.packedGroup 6 0x30b468d82a7034e10945ed84050bea4c641a1867b1a2e331c5bf818327ee082a153cc2d18da0c3c144864f16fe02bc33f8cc708c62f6c8ca913715f2033c06881770e3a1cbc367913f054e1a063cc8ca28cff4dec8908e8917b5193e6168c6d061e17845d9905d260e40f432785bf258e360c5ed809f0282328c66388ef0d7a1bec06d839f1a2e4af43df82068cf7078c2f09307207a0ff42df8d830946053437a87268cbb05dc0ec414f829e0574012464f8b7e4b1c322d13f224118be890873304e61d22316c8dd0b664c343b786d911f1189e13b930c86874b6c39991210b7616cc36d86d9068603fc38490bd0ea918868ad87448b8f16d436488e90ea623e437c45ada7c235e22d5d50f2485142e2f6931289d71744269850b09d516964ed8aea8b3b17b4269850b2b0916660ef92450a52543a2bfc3e7264915de1d28a928ad7175c2ad454788060c4c1d2842e8a0f101c3d887a50d5e48420d6c1ad090113be19b88b884030d9410044dd908e1f9226bd40f0756459a25ac71f1c5912c6201839f066e251c080434b8baa02bc1a58d7688ef0c3c1cf833708ed118e8b28d78889723f4a2e4449819e2be40f2844a87670c948264011960600441d98a9928e62bec92a8ad307e21764909924915be2bfc3c083bda7fa2aaa1d9cd87076624a490f43b3a5122c149428acb15762bd49dc927d142900460088af515d62aec1d992551a9a2b4c56f8401073e0ef454c88211aee1ec418e830f204a2854565924126322aac6f18afe877b353456f925515a62aec1fe9527258e118c555889311de2b2c57f830f01d50ece55d8aeb15ea2c141d98a9924aa2b4c203808887671d4455d8af52a4e360c9638aab0e1217dc36686b5076612d456543b3aa4e2aac0f0932715f60ff492a85d9260e4924a318aff0f9a14a420e8ad102321f1c6f1426d873e09b21d1c5d5291500460088aeb1596100c189925525461c2c5698afb07560f7c2178805100e40943d2940f15324a3ca9383a3142a2aac67f8b048747549c555928f142a0fec2ec875b0d92149457a85fb04aa444c0c5435f84a61d32008c3fb08c60d7c57a8aeb160a2854203831f24aa2b4c1d583df085e201440390250f4a4a7c54c801124ae2aaa1afc3fb0bb21d6c35e80290eb21bec947828b15d62a6492a925115a62bec1d5906313060cd4462429586be23c20d6d02d035907de145841d03ed06fe54a8ae502962b3a0d6c697210a0c0a0bdc17b0152029c547417b940a02bc50441698b1a4c02049c041003a003c0b48d050b262dbc2e7817b035a109c57c871d037e0f8c65c8181074e024ca798c930473437468041bf8b9e164c6538181012631fc86e825919ae302468f93e529fd06b600e8169001e01045b7817b0b9e34142c981bf012612c41f18c93197243744d1417ba5b6178c9bd8d050e762f3c64985930b9e534caca84050059024e6d587b50f5e026c0498ca6822f0ef4307409b87460ecc6d54035835a4e4c04d8449035a0fdc01a8041003a045c2f2817b03024d9c9288af90b921c7414a886310de210c407823920861a0c66b417b822e11240d683f7006a00746538b4f07c61d8c43287a51b2a494465a4117889206b41fb8035003a003c65b8b6b19b210041d38d6b02f5026e2248035003a003c0d5809b037e3bf204dc11716d502662138603013244dc9cb91951c123f2c755809b019d11260d69303008108e65a7844916d106b601a8041003a003c26b8bb325122be438e81ad0b26179426e8c73168231fc2e783e30472225a26ecf0d169e2d640c082bb269e20420d6ccb7035a2dac648899719b1135e01a8041003a003c0d5928909ae164c0df8efe89af32dc64883a3196e2f346488cd902fa17ac1ef8784837f06040bf8bac827344dc29e919503320d9409c888a809b17145284035806a01045d9804d272600d2026c01d179e01342e5800f003a010401a8169037e0ff49ac870b19ae245c647404d801e007401a8169009a06fe1fe8cd9179a324420285eb124a2034401899d02f7494467e4169a512010201ac04126f6010439d801d16de007400785cf243a045c14a886310ca40943d28dab0069045e66c81bf1799013614a8863204a2f3ca548cda806b31fca54803480830074685801d022e0d6c020801d001e341465c85930bd2103438f81690b4a3492020c01d022e0d6c02085e107fa05ec02684d7051a1c5226bc117003a0d6c020817b009a12c420385930bd2324c4bb83df075a20344638803064234a412d847a8963007466d446584b6066c121404d803a336c2328d63179e0c840264465803a2f3c48b8c9286b71dd466d404182f6164c08b801d06b6079420f804107ee0cec6b8828d058a27447d382fd2ab2448a020c01d0082173c5b74041852a219443787a5101e01044bb8c92822f119420c84b1260e41749a59473164e4e4c4ac8723220e045c10944b1801e0074232921d1a0a2ba465c8b6f0302103438f86811cae324a162d3eb0e321ad41b582c52065119600e800f243a3414a398bcf1972340422dc41307ad0fd6848913d29fd0d6e5e78b6f0b9e0132159c8ab100611ec306428f803a2f3a0bdc01d001e34120b4cd53030215aa09dc291004901065038b58803b003c00e804107ea04ec5d9813b001e007402083f50b9a05ec1fe8d832726494437d850d10aa)))) (q (q (ReplayFast.packedGroup 6 0x15c70c86c305fe469405f80b90d32019c47486e1052a16cca4d40ad818200846e0802101824a0405080ad03660a3412493d921ba4d9c2e48449275233b4a1d8b7f07c61ecc21740c1804249640b680ad03664f6401080a1059e05b4145832501820bf486e83fb0e2e4eb4056870d26ce1e643648bdb0b9216cc0d98cc904062d7c6568ce119de05f40a385f722ee18f476988e70d55080e5bf8cc707c6080c0a081f10f624e6468d420382fa0f8c6888ed329e5030606085e10406360a17ec1f700410b3e0b680a1015a008438689031b060b3c5ed824903664f646648cc719da2dfc1f1842f100a201c81287a526de4d8c68942cf8e1a1e6436493670b661fac12a81850ed505b605080211bfe028419d80ad036600841fd870d2aa247f48f289030f32360c17e816d0d9200541298747215a0e62124cced062631b2050c02124b202820b5c00902d502866768ca3014202b41d68021120606cc0b782cf1da209245a344218326062405c42f5a3f209040a1c07d03b502b60109259015904fe99c833d111502ae17785b50b66085c10a83cf01c2222c17a813e81434a0401040518ba60fa44028807204a1e9441293ed291607c402880ab0142050a1e1c6d709ad05a60c1871f02d1074619d933b031e14f406e814f27be07421b0c36123610d4e1f2828906a50e2e2f788910e3e060421042e387ca1fb4972877e859f05bc5ba8ed080430b3c01082cb19d90b3e1678d1b004233b41f88ca3242649a4a3f947b198e31b407983a105c50b3e010928919d907d641181f485970fc4970870d059d0aa6284812a85333b3c9138f0280430084684424b85361fe20c2d0650e8d050e0a18184833f190436d88ca804310ac0568c2d07c200845bf8d79015e1ec43db87a50fe61f6440382a9033e346c3a884070496331c1d38d7702020c2c63680e508460a64651870d26ce1e642d9950d0786086c366817727f642f214cc1df07c2051414c424b985a00845bf842b015a0aa40cf8d1b080e022465183f70e1a092c3cc419f885602b46bc87a5100e1edc3ec87b10fe602bc1f0937b033e2be466383b71a2e1c741d38181070a3a14651870d07850aa66168b7f1af21e9440387b1204a2f6c2028d2b1a2e067c68d82cb26de4fb466381770e72474c0448ca2833f434c98c8cc7071631b2010cc2d07c210ac05681b30bc20ff40108bdb260e41749a58141013e067c6638d8326ce494437d8ca3220e22d412182ad18d9067e0108bdb20ba02dc9a58bb31a3610ac05681b3009e107c12d9341033e11940798d111a2e084c63686d70b1e09942a08fd080430ff42f0842b015a10142ff8d1b0042331c9b787bf1b064d9c92887ed0df6328c4878d10804310ac056840507fa17840f18c2d07c24b1c6c1936724a2224c37d8ca31a22128c0a4802118da1074393833506320ea2010c42b015a10142ff8d1b185a150401041dd851227740ee82a88bff0ff49c99251258e360c6518d11112623bc37d85d1029242a468b45c38b1e53ca2bdc5b304350ea61d690470751150e1fe91088a830c3c6164507883e15ea26bd133106a1672256c931267111c61e783d5067e0c121ecd245029650121e1c33507860fdc25687568747134c28543538dae256a1a8c22703a50d2e45a82ad85120c3c3f887d90ca20ab219cc313000d0b8e36b8f9a843308648674285864a0a2c74140ad815a34220fec325051619ea099c15703f902b60568cec81c7134c17140ad81c61d4400880ad25020fec5bf81df0baa04cc636828506260e941d58cc71946506c386828d2aa231e419d8d1723322f6c0a08d1123ca0dac2f8852908e24d343d887ff0f320b041a88f2709be3a32099c0ad25022dfc1f185d507f6101c3af828b064a170c5ed89030fd634449d68133198e0d2c68b833902b2328a1a5c1830e3e378c98093fd0f7e328c3d2870d0a8607c2142d28116fe0a1463642e38ea214a49299132850b0c4c1f185d5080e10bc40389030f4a34440f880070282328c386879923320dbc6a78f24815b101c14280ad16fd0b862038870850b30b418c905d260e4c7c04f814119460a14663865125850a16983814d11ca01e4117905c85070bbc0ec422f911a0762110c3fb07b104ce2cf8dff01a2328caa98824815b30b472f8089074a328c663833b15cd028e18c939080ef15042ff400787c6135a000c31307c617dc2038751086a141c402880710160e8c9a6902511421f4405180ad27da08349778d610266014400086d50da60b841718783000e1e443bf837f0de218d4110822f07560a1414186a500ed0a662ea80af29761ed43f79019073e0cdc1a982991aed0ce64818d1107f64ff47128d170df60f62165c4070ea230b45bf8c6d05120c3c036834b0d7a1a02071c0e319d908d61fd828b0596413421291a5046a1ba436d86d91a7216e419c467b91ee108c0d2464f829e076a316c07900490a9e91391b903b5038e153928107f6346c5bf862d034e10940718bdb198e4c6492882591a2e34449fe8ca28c5b4a045bf8d1b07f631b492881651a222f6c86787bf0f4a4d34a07814119463c0412c45c38486108c0728187031a22fa1ecc84512a508de9258083206907de212862c81c71094192828b07f6167c07183d903ee42ac11b824d0db6170a270c585130213843ad416587f607940b242a78022) (q (ReplayFast.packedGroup 6 0x31a207ccc4f0d2a0ac46348b3901622fac62e8c4318de02bc07c40b18e1a0fdc19d94b90e72520c8fe836b01621d2a158c5c51672319420287770a360ac234ac4050e1a171439d866318d23194158c58b0562060c621467fa63e162233dc04f0cf62e74627840514aa2ce440f8c5c8cf719ec40485888cf74e4c0b3832f01963a345008b6f17ca029452841078bd6041a2e2c5cf0b962cd22c4cc370bfe2b2a2b9c3f324a102ae01a8aca809f013c05585518f02313a29dcd530e3e229c3c382de8a0f2b4c00e8c9289eb162499c40ab809e02ac3c08c8682871464649413f8a2a2982001c003232e1dca055c143015504364108af48157013c2a8810d1cae02ac67840e39aa632ba055c50701e600b409f867b01562d842e781df267e13d467186d70b16058c1ad80e3195d13d636b8751267e181c3ed8cd919be498c804816309a622ac28f87fd2a9214ec29c815d201a52b47fb42df8b9e077c294858b08aa13d42b9410d8f02043211bc58b266104362a8804f19e217142e785e9046e001433f80c705be43743cc8a73195e338c35e835b08fe1c7c2c580a70c1e1e8443188651142210c3d291331a3e4e8408681770282493211bc5c502ce0b7c4b68799046e29ca2e2c781263e2d822b1d11116510b7e16f8a728aa3154472b85c48aa3013c01a8e5715d50d9e26983670ac61402261cd5315ad093e28c932c846f0a2435e886c8273164c2c58afc809f013c61b804f027208dc89b8177232a0344aa78403019e2be464f86cf0d2a1c740b2913f17f24dc41879111049e326a11bc04f0d5508ce0a0811b03a504e602784c315a5013e02782330daa1b6405587290a0e08dc09c86d3166e2ccc5978b35167617942c587750aa11b4e11b85070d821b4a36cc6d50db21b6c04c809315211b6e0208aca8db307ac0498aca8dab04fc0074139884e180c09c46d398ca31a47ca8863114231bc6a98c428cf723241f9867a8d831dd463746a58bce55f4682404f809e050e22483f70e1a1d5c42f80ce8273465489b939701ba053c0a182ee813304e404c40bd861e2ca2027c2330856013c94080bd0eea437468a83211702342c0ef81590fb617942c5850d0c1e134c4318dad0a1517162618452817b013c05e92810ca204fc11b8fa71702077c68a8d0b1a32162c29485e509a636e48d540bd809e02f428385c5250204fc11b83788b8b02f4201831307c6173c69f88d10282552432940bda50202f4146c035153102f61f1828d006a003c56f85c515fd013e215804f263e02f43ba8b950f322e04345c3e1061e0a2435e8bcb1a1502f698f80bd170202f409f88c9185e47fc4ee8d031a0e1a9440641d187c20c3c9da40bd87ee074498f868b165204fc464840307c20c3c14492630dae229c454899516f62ddc3c387e30e3e02f4170468b8b9e100c09f88c908be309461486d70d15013e215804f0d670104229404f809e194601a8b04809f19443868035001e2a64027900720ba1af404f8abb262a2bfc4ca8ec70fa519461f1845f0ca10de65b7899516f60afc5bb42e5874a332a05ecd1f06f20b92055d03d25da02f405b80aa827f04fc0ae813f032201f40e9468b8b164a52328cabb08061b5c2e785e9252a49d44d381c5276113762c594e08987024c5d98040896f1c7c6a992371a3d093e26e8d1e8467093c25b872d098619445268809051a1124a658a510466293c54d8a5704a21a2a328c24f096e130c5308809051a112432883e31451194654d872d14d62a2c2e2cd53115a203c2a344c3896e1cb412784c3186e202414684490b8a1ca4a5e8c4318de1c7c3ba87ca89871cb4261865116922ecc355cca5088e324a328c5e507c621ec65280cf0d9e23cc64944c388061cb4404828d0892130c5c08b6f016a26543ba85cd0d15130e26185cf0bca342c28c929f0f4a437443286811a29130e1f1877509861c849dd8cb8896f194452a8651049e298498f8a2914921e6425b8a7e8d171c7c3e54651849e194461b931f167210ac2e7868b018e17945f5933d0f4a219486e8c650b8a1a02345c5cf1fb624145f58c6f297a1dd49184651849e1a2c32887750d562d245d98ca48d57093c3458e8117f11a062c5860e8ca310ac3408651018e2fe45a489dd260e20340ad88030eee326a352c8030eed19467ed86508d170c5c215931f01961a2c1978b2916de1a6e0548e8c8d174c7c06587990d7a0c5c215868b065e307c84d8e8c8d170a2443646839656354c58e46818b9e0f8c4b287208cff0fcc0f2841f0676558c8f2920304a519ee3898d5d24ee1d3c3a4833f280d093e215824f15a6285456588270e1a19ec22987991b06109c12c86bd15322bd40368aba8cf7100c50a842b15ea003c4e585cd266e031c54c85e51766433458283e112f22aec38f828d15bd093e127937b0081194616f8ca48c6b173c78b424f849e17fc530424f8bfe31ec61b824f0eea382c652424f862e0e9c21b88050fba1fcc16f824f194917fe3868d8301251506475846e89af00fc01c812885fb06348c542cf880a384214ac40f24e1069620c88f723460f2c0d24007880a001a103c18327a2081a124c337048e378c0c193d08407003400481b082db047c8ca40c182364652056ced91d9a06f471740a1808e11b2005c00b1035008601083fb014203040f280ad05160c9448580e50846) (ReplayFast.packedGroup 6 0xd1c011870d02ba11ec0638347004623240bd858b09e505ee2f28fa70c2621943d2817b039629f20bdc5e51f4e184c431886510de22843d2880f02f6354c49d819482bb18040c8833d0dc20574a09836e832b117466e417b996a2d4494f8ca88227044c53740fd8846486a011c06d03f617fc07e81fb068e01b46ff81fb068e01b42ff802303ee03640bd8aaa816302c42ff81fb068e01b407ed05508a6109412c40b183f60d1c0368dff0bfe47dc011834700da07ec07e872d0bca07dc11f8d9b13ea02c4309858b10c640940ca867f155a1684550423fa3ee17940818aab0c261a544314139827224620fdc3f70e1a1d5c6c186bd01262bd455d8dc3153105ee56f8e37160902668758c8480474374011834700da05ec00792c901ca108c35980990aaa033c9bd8af9217609dc04981fb1f96249c00184b3018205b41798799214a19dc25084cb15e218d472941fb801e108c049845307ee1e649bd8555019e42ec13b81fb0cee3f2c86d836882f74e4c1a3806d0046024c0bd84532862181c0bd834700da08fc04991f7001e03a401184530a460db211fc34700da108c81582138b664d9a0bdc347280201b2081c5cf0b9a2a5a011c3f724a2008a06cc035001e2bfa011c023068e01b40bd832501ca040c007842303ca0fdc38680d907b608fc1098099200e11f4351423f868e01b401a802302f6249c19285e71f4e0b420bdc03523ee181c291817b047e1cb204ac711012908fe1a3806d01fa008c0f29041052e00d42f3830b08921c3411f8f33200e353c1618f0915f6244c2e5858b201e14a40a0886310ca21bc41d88a10f2e203c33384c30a9210dc5aa87c9111e1bf437593af074a2b8211fc0351f4e184c431886f1142203c26184370aee0f8ca5088d10cd505ee3038523006a47dc2f38035272618b2081c34700da008c17682930516108c1e583d50e1a05ec819836a80470d1c03680230206108c0f2828b07e6386407289b10d8602fc820800f053e0bfc34c86dd2406469423e881282070d1c0368023020603941fb8d710d8105ee1ea81e5299e401c2d982c50435040e011870d068e01b4072842307960f5462d900727ea19ec2bd409584ee033a011c0230e1a21aa011c03523ee003c1a3806d0c0e025407380e90a46179c08193b31fd208fc7d290f71c3e008c0bd8ea11c4e09ec74f423fa95a1342081c34700da025407481030c0e0d1c03680950a4603a4007870d09a247c47e04095868e01b42118095047e4f8c042423f8012040e38686a6812b00d48fb800f068e01b421186070206148c11f827f05fe41f404a86070a4600d48fb84cb23e23e7213fc28b0d56443c8f884cb20fa09fa11fc7110e0652b411f82ff20fa132211fc28b052608fc4b18f9c820700d430385230e1a38ac0818a148d83108c9e582128d570f541e5903721a91a9e3e7937c836f06dc43b467ba3fa4f3a335c40115c1130e2618aec8c6b162c2c88aee8c5b032c011817b1d210b7e38e82de827704ec5b641f187d2173c0f842d18c2619ac43242c587ee0b14168436d868e01b421181e5226e3cac35380cb1d2205ec3bc8ae283f70f5419d81fa844b108c0f28727044a0db22b9c32505160fcc43e400380d2000a158ca8b17024cbc617406d856201b2058c62d154d01b603685ff0162095422941959546378c56b40b1809e146c000806d0bfe4e4c5758aab153215cc57d858b032901b600085e50a36013c1fb806d27261c3433d840f0126114c2d286ab067655441b58141045618d42c58afb01624fac69f86bd03ba2a3a31ac5a50c6a2a62355c5a508a6103c54c80b107c610d44028695a04a19fe6f18ade8163114c058463588a618d4575467b81262aaa316cadb1c6e2bf2036c3f70002179428d804f27261c3439d80930eae1af4036840f0c5a082c3df866b8f4a0432316c18315bd01b65528aa3153a01b454642cb83060462000c0010596496439642cb859600022c3c5870001171e0bb8f148b8b023c19482ca88a311445c045878e1a088416544fb80fa18b2272c4e503b103fe2f4851102c502c62288aec8003146c027800101621f6c67487992726341435e8b7b00da095461440b1801e13ec20790df07ee1c349b3879902b202c43318d830e9e16e42e486bd112610a45ca866b01fe0a2435a83db066a17143ba85871a1517160f08cdb19e22d84057875107d21ee40f944fb855e1c3433140018a36013c27d80c719d22f5c68285c5036607844f480f7263e2dec8ff8c2904aa000468c45c5806a2bfa27dc51b009e13ea2d1c50d16dd13ee27d85c5001e1c342d186630642114468580db12f9075e1f18d3f138210d40a08653100a020c81294e303ad17165e79393162a47fc5c68255088e2f7a27dcbc319b61c3433184fb19e106562e781948b132f0c1878b8c8a3730dc07cc2b101f1106e38f958a85634e9416542518bd61454996404d84a2013207cc589009e19ec07c825505621b0462742b184aa34dc3948b9d0bd6313c1588b3918de106caa8814120221ec43d290251142219430b8d610c2215a4634441b988638dc63442b18bd6095469b80b116720f8c6378c5d1886261c0ba42558e1a4d9c12c87990fd616cc1e786c90b8e09543a3868d0ed503e686e804f0b1219fc5ce80f90f321af43868c4f0d822fac59c8c5d0e76198c6bc841b27c2))) (q (ReplayFast.packedGroup 6 0x309c6608d03080209161cf8a7883bb31d464e8c97191e103438f850d0f9506765a18b7916a22dcc19b83a1220102f60ce80bd0f02013ca0787a5100e1ec445081dd048a064499c9341009e0aec1a685e9256e1c746c481d904af01f444541dd809e503c3d288650eee201c1f382450d6e0eac21941a3857631044ee8c02817b1e040ce80bd04ae2d7459b8b7d08be2c9205ec19d00a21ddc431886510de22843d2880f017a15840ee81a31282277459d419d8b9603f407285e705be06741938335025e503c284932a833b0b7ca9585e711ee039407e85cb00a20b140ce837902aa2b04a07415580a205545fb43798eee0de4432840708021fa20cec5cb033a0de46838c91196e052c776437987c6172c2c587772196219418587a5291a04a216fd52b11ee0b7a1b7cb1f1b7a2cc21b6c78119c50ba62f3913702ee4654068916b05d20cec3c08b5885d3162c89b8177232a0344174833b8b161434269860d10c641cc42185052536347a174c04f08562c84174833b101907d60ef80511902302c057836d0b22333c04181f5189224cc1a980d1267632a20fac3e711ee32a46a988a50f4a07d21b6c5e50a1a058c3068c4910c623dc4508fa886d30c3c170c39f05c10cd620c81e500a20cd402742c586d233c43a885e906de0b1499d934101a233644998c4a858b01441b681df058a0de460684f517c50de64ba85e903be49143d887bb11421d944d3871d0bd21d446758ad10a4e44a2162cca718120b14623436f80a20db40ef952b19b2303405792450a1a134c3d887b70f4a1ffc4178865046214e4306436d809e54ac641436999e20db402883690ea2162c2f2836f005a058a1b7cc470b322f8a1b6c05106d21d442f2824311ee05dc25b8ca70b322ff21b4c5e5009e23dc29d8c708677200c2d1860c866b03f412180e5064e06340c3812905e7279c0ed42ed964213d459242e987ca2ccc5ac8b4f061e0e7c87342df86f22e02168c05114c10b1637b8906853f1794531853b14b10a6e2c5921b018d0a4e28a8a1e84af4d0412b427fa676063c0ec896100fa0d04445427b8a9a347a071c0e3120d09de66f8353195109162f381df009e09dc99d9341031e107c0688c4f19e21d4420886d70ece229445388a90f0e1f8c607828928d20ba419a8ce919c6091416f839c84ef179c02781df189e09ec99a83ff19e21b5c13b876684f733c462781df009609de4528c0f0dee32ba071cc0b0dee32a2025c0e3009502f699d80d116c22e04203824f11521f8c59c80bd0dae158a12bcb61009e52f45c0824f115a203c12b8259817a2ce212bc3df123a10c2127d263167108ae6a98ce883bb1a0c592410790c622846a9811881f3060c25b405184ae0d1c028800104ee008c1278259020e158402780f90b1207a49ae93eb04561af40ee8bc284ef0d1c1278259020e014400085e5009e03e4308886f101e27745e14259820e0d1c028804f1719041e1a38023263e041c12bc5c926cd041e083834700a2000407c83b50b1643745bb425181c62d8a083c34700a2000407c824f04a20ed42c5802304ae041c63c9551028252743d2880713ba338a12bc70d07ee4d9c3cc874f0b66456c3b883cf292e47f48e3410784a20d1c028800101f2093c1da858b004623241dc8107195109461a38051000209442c590dd184909461a38051076a03e2127c34700a200042b0823fa6ce16e42d987990e1a1d243a784b322b642fc44986cd0c921ad420a8740844b082c2058cae80a30d1c01188c900a1084e0f48610820f102c71b818321fe3392028c34700464c7c028409587c217ac308911b012a113c431409587c217ac30889871329014604a8051171a05ec02881071651072e605858b1819041e1a38023018601449428c0f185e30141f18107100a0e9487140efa55a4042028c09500a22c5404a8051068e008c0bd80c3039603ba0f4cbd30b162f5a0e5c21f179e0b349c840ef80a202549428bc280a305ec077805116ee0d1c01180c307c217ac2e58b81132a261c2d1861280a303bc0bd83470046030c0288cbf04263452028c3470046030c2f581b30396162c0f4821300a1030e1fb80c32aa1014620283e11326014418c843484271d442e7840507c2078408387b1100a52eca4e935f086a0a6c0a0954d066a20041e288ad0f8a35841be8616820f17ac2e789870c26101408341e982aa342a0e5c70d0b9e0f842f586112236218c432830b0f4a52746bc81412a9a182c1e794451a1503be0e58b77039605ec2e58b6117024b2420980ef1451072e2f581cb19c64b24541824f1a01072e2e7817b0bd6072c2c5825103d24b240fdc39b19b507a65458a7f150e4d9c6bc85b50b6635ea0e5c70d0b9e17ac998861110c6219481287a5293a35e40a0954d2aa2182c1e78a7f259233c465784131a4a4fb4a198de30e3a05dc429858519d105ee212870d26ce1e642d993550ee1057645b8e51170d03be28a80ee81870cec21d80c3029d018603093d2818707a4061413b84ae0c0a04ac0950426547207ec243031a061ca8e85bd11ee0394211807d05de190c09d4095868e008c07e8095232a039c074814f06de0574906874e82bb0d1c01180fd02ba465204ac7030129057607380e90c9d03f62118347004644c41a3802307ee03f419d818f087635c48868291049a053c11240fd81fa) (q (ReplayFast.packedGroup 6 0x17940e88201046e038c622423791ee332a100c00306ea080462f8bed0b9a51cc9628c51167652f41cf80af296108060d2820118221f5c610420180322e040d2820119e2201c15d41a5864e0692100c7a51af2342a0e8c00300a2013c64a8bfb00321734a398b4b191202bc32c817482f30e843b441078a5612b207fc59101fd018e1ef82e08007000c5d9806302f2041c4588d1480c7000c0bc804f020e018c5428a5324c622b440788a50faa1b5c2088751148e417404f878114e203cc0b3832f03a211bc6f2834928d105e603182370005041e100800300c6195499c892d260e050482e810702f21e0428a85290b1617a42e586070c1a21943cb854b0df6401ca36852302ce3f22100c00300c6195499c892d2676041c0bc858b0bd2172c15989b51aa626dc4d3410782f2018c001952b125a162c2f485cb05a611ec083860c82f30724031800302f224b432a933882f3018c00182370b1617942e5804f260e417432a8141013e4ceca5e8179040108de028823388460794983934b20ba0b4c1fe80c9052218ea100ca4b14ae067453641c98f0233c20bcc05102f25264865403388320fbc019934b11ca222c17e40bd9896072461d4063817a018c1b6415798220bdc6044063817a000c03180f50f0233a2031c5cb017a000c09985e70b16018c0ab878119620bdc65341578b16172c2f3878119e2354c4558803005a1832031c0bd000604cc00c80630f0230ea031c0bd000600640e483ef083200cc63784b702ee018c8c581571115072662882bf188d02f600181330032013c07a83df297a02f40e48c2717ce308c60c8c0124c61c7c4998337073e0b8445382db1899072600c820118c902f600180f5017a30a42e581330032162c11985e7026608dc00c804f260e41740a0809f039108de60382f717fd072660f850d0c1a21943f6882b039222d2119cbed17ca0afc5f040bd800602f4100801901ea31a205ec0bd040300640278133260e41740a0809f02320676144830f07be0e7c156846f116a201c37d87d526ae401a05ec133003202f2099c0190dca14f420f85b312c20f241a08200817b046463782bf18b90066a8e824301ca16cc2de818d030e0d9433281330049000e05e801900061e046054003800602f4541932f16ed006605e8019000645ac5418b77184a173c9188401197d02f600c8fdb0032109c3018003017a08cc49785e50eee218c43288430f4a503c0ce8236846702f410bc78116c102f605e80030856031c2f2858b0eee21943d28217281e4cc40288bf8842f000c21580c70eee21bc40788650a5202f42e58019042e0aec119916b163908ce15d80030856031c2f2801909fa0efc1e087fb22d6134c5a74217800610ac063877710de203c05e801900a22c6c27e840122d62cf205ec019084e180c0018051150e1ddc431886510861e9405e8625033b085c0bb827a817b000c543877710de203c43287a5017a013ca078232817b000c543877710de203c43287a50032014405e940f14c102f650f82bb0686288200cc0bd003206749978c24833b00640018a82817b2ddc00cc0030b9602f400c819d281e1e944328777125e35f449a8a72833b06742f48293046e487413b429380a235f452d827fa65e2fc213bc05104ee09fc9978bf684ff17a4028858b266214ec5f74277853e2a1a11bc051018e296c11b8bf0833b01440ce87a510ca172c13b8d7d126a29d213bc051033a1e944328777125d006605e85cb000609dc2e58051033a09143d2880710ca24d400c8a4a84ef17a413b940f0f4a219423d861284ef101c2e5805105a248c45fc424b880e1d441f181df10c6219443788a10f4a203c9d781f32a2a4f041bb824a848b0144531932f17f50676a078a631a822fea05ec19d017a000c122878104a30dbc5b142458f02288a119ca1b13ba28720cec0bd03ba013c1ef842b0b96000c2f3819d290e0b620eec403080e2cea0ceca2b1436117c50e40bd800654ac49785cb2a56179c001842305361844437880f10c622840ce933b031e02f43c08b1f14462d8c28a84550e3a0e645ac80cb05e20c6c34d40bd9652014400180bd0bce18440d1c86f101e006205ec0bd163506762e580510d06067490d8250833b02f415d8a210cae2d5a05eca1f16960a4c3264003833a000c215836c800702f40ce954f1a1a068c0ce80bd19c6069c02791372a9e000c0bb916b18ca100c2f281df197e30941cf830f09621afc3f085651b41068e5bb819d817a06743c081a7009e503c3d2880722d6553c4328777034633a20cec0bd2a9e2dec2e580bd034e0ba205ec19d017a038e20f827e817b02f40ce81dd0f02077c0278277046633940718c4884674cd41ff81912672013c11982c5073e0912162d335079e064499c85cf257e050497d825703a508ce0ef8c67184e330418784b11a7e08cc6c94277809e077c1628ce5189209dc60542c583be0b146878cbd184611dc63042c59a2a07d4122cc0108be30fa0facd53203a0aea0eec0bd16ed067605e8051084654ac07e824301ca23dc2f38177031a061c0ce85cf03ea0c9c0ee812f0252142404f8613109622020fac5cf0bce01440ee81f5197a33f46118cdf0f5609120fac5cf03ca0b1467281f519ad0b162e78051058a0b7c309850905e604aa16fc86310ca22843d28d53291630040578cb4858b) (ReplayFast.packedGroup 6 0x68e8a089ba832b0c84a778a7e821303bc021800302a628d40ca810911da25120cad319137621245cb4109946a04245e8415381de22cc021c0ef264e010a064c5cd02a5010e02180ef00a203240ca819f20ba4b1c04f86bd12de31a20cac0ef00a2067c0ca92c70d7a417404f896f18c906562f083fd0eb21bec2e685290b161ddc0ca8864833f17841fe87590e121bfc0f18343084a067c673802f260d032607780510a8652040288c92812b0eac03840438086000c42b8bdf080e13f440688030cb62f3a021c1a3018e025410080ef02b60ff438590c11226157435e809f0cea010c4b786cd019243ec3588a8b1c6e2954535841d06664d1a100c003147102560d180c7000652bc1f0821327fe03bc04a8a8b04022a0a04ad3ff03d60252109d3ff000628ec51b84070b163e3c86542098a6a318a0d1c1a3258a03ba100c75103c246a43bb41a3840203bc028930720ba198410488bb193e068c352420980f207ac10485cd042638dc117811884270f8468a858b0632446a104c321012b02543bb8d00812b218c437880f13ba342c62e81dd012908060018945295e2f7c109840707c221bc40782cd086904162028051020a218c4378987101e290421a830b0d5e0d6451e41f1880a0c7c21a41958f2e05469cd854a8227104c2078c5081df05442e781df022603bc06880510bce07c401685830c261e341e084130816218c432819520e61e940af824f18122ff426982091b9a1fec2b68c0c83f7146ca078c4883e3044c10041e783b2057609a817282a32d84089c0ef01a2044c0ae81510bd6101446f820d0f7e1e940f38d7914fd079e08981510bd603bc0688405041a409440290e311be057402883ab147d07060018b8c82bb044c077815101a2173ca2d82170a1a307a0a8c1130006079c5c6411382a217ac07780d1080a0834812880500a22d241ef80fb87564d7a077c00301f603bc4c885e702ba173c30988650f4a044c7f581fb1d9630220aec0cb14462c7c5878b5901524b62077c0fb0382000c0ae85eb0b9e11ec309886310ca40943d280ef0c2d05762e7815d0bce4e149958a2c8383054412581f1143505760ae81c08497145430385231c3907ee028827e83e3215c5144195832a2b0c66e40fb83e217ac07d824b0b9e07ec607424f9af2336a125c0fb16c108060018bc283e3000c5e180fb83e2080410b8c1f00a22fe41d580fb21c509160448d0a842f101418c81d6840301445948b4916de07d60d189f883e3000c5c68b1503cf2f3c6bc87a510ca06920eed025114225c49f6415382a6146a0e4c451167106964fc8bce82eb16245ce415f82be302ca078bf082bf35e40f88cd7029631fa0a8c003162903f600180fc821f0eac46340fd80a22e9a074d40f19c5039e0b981e70aa5000e07380fd02aa000a073c15101d2000c073822701fa057c1ae803d021e15720afc0e90006039c17c4151a32a03f2087c273019d03f63c08003021e03f4063852b00a2181c2ee870b1b6e148c23d855702be05446bf862b1e12013c19781671f9a0d3c7de4157866e0e7c880413f82b6177c89385590e1e4552087c003258a1e0407e847b0c0e148c06585e5021e04fc99689bd1d2104fe08785cf01fa11ec30385230bca04fc7b381c90c26063c4328ef50f4a15a408989791515043e00180fd08f6181c2918a29021e2d840d285dd02ae26540c786e50b7607644c4817482af07d40ab410f81962cac0878b70834b013c0d2816707be077421a88051142093c5c041c994d64cbc602413f8bca04fc0e485150b9e4cb4309886f101e0aec60741c9827e0ac40fa8a72827f173c0288245081a1c7c09f87ca834b09445114175902605440ea415780a22d220aac0cf1bee1ac49b840fd81fa44dc8ca80dd05de01f42138603272e0be400140fd81fa05540718c0482ab03f40aa800301c6055ca398cae82af038c0ab8c4323fe32e20abc00301c6547412180e50b7616cc2de818d0e16156c2ab8141044e115c80882910f6e0274417898b1971038e47b80e282ab0554071899482ab23dc4ca40fd8006055c0ba80fd02aa51cc0e88c0c82ab06942f48155073e0b1461441a5800613c459288fb05da080207ec15702ea17a40aa840d000607240ef80fd034a085c37b88a50eca1c74a04947319d1085e29b81d108c2312a0d2c8fb034a33a207ec5cf03be10342f4839f058a11dca588a790496027c62c861301ca03f415441c982ae000c27881c928e607445ae41c982ae05d42f4815500060e7c0e485410401072627881c8840313c40e88b36839323ec5bd4155800613c4028804f11f62d140aa8c9082eb055c001817503a230aa0bac00302ae085c0e4805102ae08040ba421789e22df40e8c85d020d05d602788fb1941055e00184f10bca05d416a804f03a2354c45288a9115a1e24407821704f6173c15d87811812055c36b850d052717941b3427ba8e607d458f4217800613c40ba840905aa013c19b81d11aa622943a8946903be0f941b4821683a3000c0ba82d5009e17940e88c2128e60f4c60841d1800605d40e881c985aa013c0e4827783be0e7c6cb84b083a313c45c0417583a2354c456880f02ea0aec2a88175066e354c45387f50e3e1034121817707420e120bacd531156200c45287a50bca0144027801904ee05d45f94277969208de6bc8c9283a3))))) (q (q (q (ReplayFast.packedGroup 6 0x95c0a094c7190d0306671858b19d102f602580c1005a020402580490bd6173c309886310ca40943d280bc8183240c00140bda19e07ea05ccd1502963292028c3ab1949012e02580490bd602042e780b9017a014430940bd90c6219481287a50c2e40440bb8141103902e6025804900060a2c19285eb0102173c30383fb0a3e194ca2d861301a221942cf87a52916404404f814107660b24096807900fa2db4780928a809701242028081009602042e785eb0c2621bc40790e310c640941d590cf0a3501460408653010610140018325022209441d2850d197237fc649404b80960c2c0eb404b8ca6020c202808103ae0c4c128851a8093012c5e180490096020405c808300a2465489b954f01a2037407081770bce08f2028c049009602e40718083000601441929061189e33c46748caf0dae05e205cc003064a059405c933901a2313c678893319b502e6001816501720c9404085cf01c602f40738cf08173181c001851f00a20d1c07181d103ca0fec38582832182085c15a82c305f604ac1ed80dd01c208441a8404b80060124192825d00060c940258083017203048ca91372a9e05b406e80e1046a134402395488183038c001805101020f8c192830b297a34fc21a814b100a228463292631a2902e618580c10bce02e2060c0e3076d02e60e880830102173c00194a11a7e14240a081d3031a061c26880b908ce222c095404b8006014404083250616173c303851f0ca6012c07f84030bce5282025c003064a074413f91950182037407082f88093000c02581fd00922f0a06fc539046101260258049000607dc04083e303fa06945e9886510de1e94407940f049e087c5da83a50865012613d800307f6430435e85dd0a4a1c2c041808103fa0a2c2e781a510ca21bc3d2882b101e522c808809f02820b242ae855b0092115c297852d01be0c142cf812d079e2ed42848d5d05764a845d2427b810209ec00183fb0102173c32981fd0bce184c43287a52916027c1d986bd17a62f240648bce84f7194c001828b0b9e095c2f381410af9095e1fd870b134a1572025c04b04ae2f0c12ec5e70102173c5ce8403179e143418994a084af0594001423d85f2173c66d8ce90676338a07fcc550bce0e5c63240e799a603fc674404b8102000c025834700a2039a025c0810096039e5e185cf173a2afc5ef825d291d012e073808320c2095c0718cdb19e200b404085cf0bce313c025860d047a09ec36b88a511521e241498ce88097218c450804a817b02f46244273914a22a43c4829284af020c139808110ca1e9480881412a91039e04081eb0006039c12b404b809633c2141c07d2182177438590170aae15742dd852f0722136212bc6070a3e194c13f40e7895a4ce4073853304ad09fe0798f69027a24f42c88f66847b25d462884091961039e2569335267218040e8823d0b6a170429983c707a2038407380b928e109ee2f389a70eca33ac931871f187509ce2f380810b9e000c3098509025e04c406e80bf050509762868bce84a310141d58110849f07f46ff8ba684971b5c627423d8322074a11ac2ef06f508a62f485cf12a1085e2ee894f0ab507d666e84eb19c9072666b8ca919be134c6e740c98a2e430c22c953e8103000c92c800325022d840fa8b150192000c04081f716720eec5b74081970207241ef8b6f13f2218c0409097132907d60018b6f03ea05945c041f5800607f42238b38819307d45a48b6f0192000c19280291bfe2e044ca8e3716f601dc4fd41f58006014458a4029864a10940fa91a5046a037c35e86cb08e200a481f4179866e05e2077c6a901dd081e205820684270f9c8c94089880a02220d0c1a108c9006e2fa912e8027004c00d4201924e0042089c405022507d605f857283e327d400841038126040a0e0c5610b0d015e0f2805683631cac298406d868e01b2011c347004500061a38000808306cc0204035836600d2049c1b30125065607b84d482a7102416b411187c626ca040c775130d006e00d866480a307f40274025810240c4012400380a24014001410f89ca076a084ccbf045a0e84782823d237248849ce40fd8bd65354a074051800601441f89213249e51ec7a48f1304ba09d49b54043aa92020c9d381d9026a06c2001c0030086303a077c7350e99000e0288003008603f408480ef02222f0c5e283fd0bc2173453985190c26218c43287ed02a61af43ae8c8719e2043c37d83e5066e0dfc9f4829c82a7000c02180ef021204445e280fd0b9a51e45398519110504463038345065e059c4c88e04821f4094021800314e632bc67886310c65042607780fd260e4d2c82e80b70cc201e4114800301de010c08485eb20ba027c2e6802d258e184c35e954282134b145de8bbf0b163de2082cdbf260a0a5207eccdb0087044408783df021203f420285eb0086054c437880f020a10d20a9c5cd0c261464524410590de203c08783df021203f402180ef00a2059c0cf81f1020a292a088c043183d043e028804317f10426077930720ba198403c930f0212143407780fd0212173482e93070cc201e42f5861310c6409432e8616821303bc962805101fa10142f5804302222fcc60c8c1b0b96162c08740fd8382010e07e8153008601441b881f514c103f60a980031f1e03f41d593da8087010c07788ed01de010c08488b30329) (ReplayFast.packedGroup 6 0x162c9fe80a3197104ce65f8d0101d60e7c19b80db165a0b7410340e197a607a45e780e1174d04b65ce8c430a364ff463240dd87c61b445da8bd302ea2e9c1cf8fd880cb1b442f285610256179486787c10f0e04b42c580a301ba32e460f8183061e0194aae412d984a118c680412b9f4e07a40e68bce822f179459c8b77162a162c0518b6e8223013c57c913702ca1c740bb81170222319465f82771849045e4ca82590fc103a667887510b9e077c2f2856119c60304294940f02961ec43da87a50ffe20f443285490c1e136c1ad40d981d233c462780d91786125c1ad40d981b2038c65740e981b232bc627801916c217942b0916b178600b486740d980322d842f2856101b22f0c6f1802da04a218c3df87a50b9e00b466d860f1af203044818c0e81b300645b085cf189e013c06c80e882230e24a0740e999e2077c36b835322662e5445289030f4a03a206cc56115f2033c8ca913702aa1c7436780d102ee030406c8cda821b06143aa41058406057207fc3a101fd040e19b83a107b103fe207824881f706fc4e680f9828a05245ad40e79bc6060c0f083df01d60e7c19b815281cb183c201886310de41cc3f9880f11c20e0c16d842e81c32ec4a07409b8302026a06cc50d01b103767d385e50c1e39744318865030640943d290cf187a146c5978c3f248a2f8206cc5e5022d02f691c84ea80cb13dc7374055963e08b459f4041a302120c019c0650251006600c85e1258e1af402a9289250241a48c68041013e0504019921d15be01b42838abb25fa2b2a019d2c71b0619cc02a92810d9a19242f0918d20d24a240f185610c0e4b14019814d0a6a248a02ac0550d664c9c00c805500da4a042df80bc80ab4a0400c92c5263e16fc05e8d83258e1bfc02a9307029a41742b0853503f2050404f86bd0df6181c302804f026603643ba8ccb01ba342a06cccdb19c6162c0f740bda60e0504963905d013e1af46c186fb1766191406c811901c2060c05e8c93020a146a070cb9d171a03245d340d9a85a2f0c66d80d90596041206ed3070282417404f828681b331246df858b0a524aea064c3df20ba4c1c04f8141069502f645a94031bc502ae1478aaa81471734226408181b6072200cc019258e360c33983fd084a078c9c98de903ee1bfc6739141299a4484971930680c70a1498f819e80c3134c28588290885012609f931680334b1c6c183fd0bc2010400c832303c61584303845303fe1bfc2df930700aa05341044019864600640d386b2806b0d4c55d400380064a24024402f8046141c56f8a9927fa2bea001c049005e000c01a806100c651cc5828adf01f22bea031c00301b1018690e8049806a000c5758003004600d45698003006a2bd400180350402173401783df0bd6184c437880f01f500be00180ab0092000c01780230832039c4ac4049805e0204047402f800600d455580a30092000c011800f006a0394a8e85b30b7a004c6cf8243034e108c0f183fd260e06840cd802f01920182024c0a31766000c01a80490146018c06e40a3800600d40518aaa815700d455540a38006008c01a80ab15a6000c01a8aeb017a028c0018035021a1e9440382bb26f62b7a051c003017a0a3401a8af5000600d45828abb080e028a05ec0e508460794001800f064a038405e855481c32724192842301ca0a2c17f86990d9e07940018103001e00d41fd859f017a086c100908f0b66523c860875d0df60d5a055c035000601245758003001e00d457f8003006a0f7c07081030bca02ac2d2840304024332070c16501c1039e132918b28e6066a040d289000600d4007832701010326192825b04863f2c100817704762b4c064822d1e12049482e40dd800600d4024800300da003c01a946320ba4c1c940809f028204ac57f803501fe037410085e703e2039c088860d0d7a219480387ed0df622d456f412b87fa107c3e68097258d044601a85e703e2039c30a40ff958a2b8c56c819d1569039e00780350c0e18f42c5813907be2b1c55b836915b50186111872700c2415c36690c081c3000c01a800f010303843288aff000600d408185e704022a640408af481c3000c05540638006504406e825b001e00d482e9307013e05040318ac91572067456e40638006504406e825b006a018c58240dd806a2baa031cacb0b4a018c56f40c9957a2ae45598157156102f6145859f0895020636b816304e6498a024c06d009e2a7a001c00324b2012203bcabf1739012e6718397190d012606480490bd602042e7804b005a184c43287a501ba000c05e81eb03ee01dc4a08dff195e171ca444077809217ac04085cf009600b430988631142000c05e8325212e32bc03b822a8193000c05e81f7009217ac04085cf009600b4309886510561e9406e8003017a0c940f580e119aa33940fa8cdd1282473c06440e1809217ac04085cf009600b430988631142409400180bd064a104c3e589f127da425c38e908502ee32bc2c2822a81bb01242f580810b9e012c016861310ca20ac3d280bd00060fec0fb90c10e161af406e8cdd2542115c6f0855d11b6322206ec00307f6430405e80490bd602042e7861310c6228481280dd05160c9402584130f9608a484b93ed0e3a0f3c65781770e0208ac2c2847911d1037602485eb0102173c02584cf0c2621943d28003017a0c94925828b0b9e)) (q (ReplayFast.packedGroup 6 0x101400e8775116600b40318903048a2e52031c02f0eea00a468586b300960abc00e85e7116600b40318c6f080a0d1c68a80b9281e1ec43da90250fde08340688245172a167c66588b50df60882031c775219e118c3df8b950f4a240ca078d1480970074014802f0eea03d499a81d12a5600b41ff8d15067231ba014c01d00324c644dd8fdb00021b3c014851b174e2cb46494029803a0c1c1e39251079e06c401793191fb61b444dd86cf0032000439890d30052018c0bb8117009603f46808b2d18c9012e92880dd179e2ed45e9850d0bce38941cb86fb17921d5c4608744805f012c0178c8727262d840ef801d02b22e5466d85e700d9012e017801d00324c640008c86805f028c35980a3005e240c67187eb01562d8466d801d068e14342f380c12a560a2c157940f0f624094839804b01de12ac2da85b30b6e134c06489810b02239c23986c90d761402064c177032e0892060c0a319b603041578cf1092e313a060c5e719b61434017890301562d8400e834703223c54025402f814602ac5b08cdb003a2e54017952b055e2f140f0806d9af21e9443287b7105e1eec05785cd0a1a183c0368dc313d6338a036ccf10ea201b2017c0a3172a02ac66d8b61005e0abc6bc87b1204a044c2f3820d01b6313a017c3e5003a038c0e88caf005e338a055c8b30039028e00e806302ee0c1c1e3925107fe3f6c0148b61178603f46714063860e0f3c0d883c70e6226ec27089810e121d62014c5e11b3e068a00ec0190fb6007464f800127261e640148b7b0d7a34146e18c28803b00643ed80a31a0a018c00e8afe80c7018c5bd80ab18d207dc0d3834318520adc6618dc3066e0e7c35e8d7726e20a841098d0c8157018c5bd80ab185205944818bd70b2e3432055c403061e35dc1cf8cc322d6118c5eb406380c617846c192c71b3e31a42df86fb0c8a30a40648cc2814700646744093806a01b606f8ad0805f08b4081402388520d8200cc02f24d2008c3598023005e024c04d80c321ba0064011802d00da0abc0518775080a345409f8cca8147158467880c119c632bc209841a81373e4c64340938046024c48193710d7a2e5400c802d01361dd46e18d0a8137008c049890326e21af45ca8019005a370c66d40938032008c01683e7068e00bc2f2806d055e03a43ba84051a2a04fca078ccb0f621e948128807041a03442cf80511dc22e52036c019004600b401781fd00862e52025c04b19a5010e2f2856100861dd468a8d0b00cb162c01a4043818200d466d402d97021dd45b04023805e49a4016802f0086008c0d380650c5e01b45d381f7021901b62128de126ba42ec505867d0c4d008e011850680cb010c016802f003217942b081a703ee0d0c095817b0219010e016802f084a00645a48b6126ce437439d85b316ee26543b7858b08021c740d3958b162900d62e78300805b00bc934802f034e00d42e783470bca15841a181f7005a0384021858b281e4ff43d289d7197100b60fb83430e164dc435e806500da1c740168c051b8632e2016c5e50ac2378c716802c80db07dc31094cc80cb2e346e18bce8087173c2f28561197e038461285ad1a0100d61a3802f0032069c9348b150bca2d841a18111080a2dbc2d189950e3a17342698de3030653343e18e5d0d9e1e24954402f8146010c036802f003200d428d804f1692019460e8ad3194a23545d383f517f101965698ca511aa2e9c63d841107ad00d601783f1242600bca3980190126006402180a300ca077c0178adf15962c1457d83bd1b8200d2032cb81132a2a641c58b76808700bc90e80a3005e00642b0808f06160ca4032804f243651cc2e288d507fe010c6528ba718f605a46464065868e1e0403283e728e604b4055809b05120424a0781390f6e1bec3ec94df045a41d2055cb8d176a2f4c11683370742084a051d289005d026e07f8c0480cb2ce45a4899501fe2c52017c0650032028c06c86b300da00bc9bd91210d9e141c36885cf01362b2ca698b9c8137024c0558b2d15e900be036802f120604cc07585cf1596310c04d851a81d7240c1f180eb15a62e9c63d8bf9074e0c3c16740eb9206024c0558adf0b4a03aa099c04f076e024c5658adf0b4a2aec47f8af4805f04cc049802f015504ce2e785e5009e04cc2c5940f0f4a21943078093040104ce2e78afb197e026e2c9809a81b3024c54c40a380ca00640498aea80cb03643ba806518de04cc051413f8a52162c9fe81831f262214222413380321dd45c0890326e21a2c5ca40a380ca03643ba801918de179468a858b02660abc0518d0a82673454294858b1702173c2f28561009e0d1ca07814b02721ed43d286fb107a21942a4860f08ae14242888cfb010613449d394be821b324c63d85ad17f1019606c801900ca45ac89092db0e661cec36785b3286a043437d81170266054c09f851b027231920a9d2db0b664484255868d202504fe09f81392abe2fe209fd55f184904e62c58e8a826715845e981e91d162e9a08bcb39162a2cb45b7406581b200642f280650bba4374481870b26e249440aa8893078e0f74368913f0ee21db42dd871d0ab6050408890110f621e948128807022e378c9a4820c822f2ed42a38b9c8223265458a8e2d1691019606c80190bca15847d38111022e04b4032825501c204cc6498c9b0b16028a099c5e50266) (q (ReplayFast.packedGroup 6 0x1af430f8509150629fc294947c80470ff490c842b01a60c5c963946d23b1007698383fd243210ac0f1801d1b064b1c9798022803b0ff43d48a8a8033000454480058002014a001c92b000a000c5e1905d258a4c1c0a692c7012e51b435e8d83013e4d2c1fe875f068e078c00c95210dfe49cc84f800f01e2035c01280bb02ce092c76440198ea229c453785290ba2187c284838e801f481ca5340059256000c6c78cf0800733b4000c0030c0e148c23d80011edd000e0018001800a007400c80012726026a000c005003a006400780010eea2a6c7c9802d0f32173c1f18d0b0d7a1b12000c0050002007400c82af009e108c64393670e1a1e6435985b30b6e00a43f58057051646948cc833f0dc209c418282ef05860272014c01d00322d840028cdb190e018c3cc40198002001400c8bb31355006600c87990e1a09540149355019d00a6007801d00321c3433180c70bca095486e8001025500660008005001e181c00c8ba7009e07dc28a803480030074002800f0bd600a4021802f0eea3e4c9b390dd27261c343cc80b10b92342c68a802d0d7a146494f8001014e1edc3d280c3105e2194276860f05ca14fc7a2402f800a010c014801d190e181c01793670b924374671800119b64e4c5b080a7001e1e6438683f70bd60784291806d1d222e5487882c30fd60b1c238836a8003146c0558000808700a400e8092805f007423f4029805214540174029801e181c01780292726095401ac0cb006a50da014c02f040a0014007802916920d140644029800a00a46498405103e00ba014c01d000a00bc102800f018231fc0fb834517e202a4014402f803a003c00c93930e1a0954331802f018d00a60078607052e2f0200ec01d27f2007400281c1274a08fa00ec01d0f0200145d3401d800a003c00c804d0e5a00742c581430052172c36392f70a3500a60028ae90d8e415428d401d800a235200cc005001e2982002c029003a003c00c8b95000a1f6c2f28903016a0c8405c858b0a5201443ba8d0b0a32010c307802d10ca360c3cb86fb02a10146014801d001e00645ca80050fb6240c05c85290b160c8405a85e519b611fc021802d1b064b1c37d86bd260e41740a0809f00b1010e10e940e8033007401486b3003a00a402882af052e181c1a3800f016a00640168233065e059c29185151e55006600c85e90eea077c00e802900da336a00cc0b5267a1e94403801d005201441578cf1063a0064665818f083e342c28c864701a216bc3ed89ed00850366349839880a300a40288347052e150c05a800f066616c205cc029003a338c3ba8d1480a30074014802d00a2052c05a829700520d1c0078333045a0c6c14c4051803a00a401680b5267a1e9440387b70fb202941a380510eea338c9b886bd055501466788051080a350a05ac029003a024e0078b1880cb4874602404d87e2003c801404b82922dda014c00f12564a14014800f009651cc3c08b770b9602d459c8b1516de1b1c6e5858b0e5a2ca2025c029003a003c0ef85cf28e61e0406c80b90296503c3d887b50f4a20f443280650ea217a40268b8d179e012c396404da81e1ec481285cf121a01340498bea80cb503c3d288650b9e03740328b8f000a1cb4a57868081bb503c3d890250b9e24340268bed0127024c39640b9803a197c6328d011d961ec481280b881b303647408b9c81b34cf43d89025001e243406c830d1049036600e8c6e817346f45e94029801e24ac00e800f28e603643c094ab145202e482a80dd14fe032c057860708f6148c6af80288173003c00e8781147228a4a3980d9281e1e9443287b5107a1ec40a594cb03c252ac05c8a7f01ba1cb4049804b0ea2284206ec00f149102e6007801d0f0251cc06c940f0f624094a5589af017229fa06cc00f150502e63a880288157162c3634019873e0062025c58b0a52565c307401da512003c303801d263207dc1a280c7019611ec291802f1d2200d684d8b6f014a307a017c5e5001e29245148a7f1b8600d435e858b26e22a0a00ec00f251203647ed80c7019e1b3c57c871d26f6109c30181e5017200bc1a38df70d7211ec025894d003a02aa06cc0b90193003c30388bc817300bc1ef9289001e02e49bd8a6b066e0e7c0078fdb018e17949bd8a6b1766532c06786cf15f21c7452a8155150629fc23d858b01c902e60078a390bd6003c0178a552512433c812886301721cb44818a83064211ec34040b994aa433c812880508060f7c0b38a49085e55741cf86cf224229aa017d289068e02e400780c11fb6031c9bd8bb3084e033c57c860303ca37dc0aa86b9005e012e1fd945d05ce0d52017c5e5005e012a060c515001e181c291819481734a240078a72815730144ca8e811885028e02d81a88127179426e940e80cb14645e7402f8ac22644017404b98922cc45f18065188d00be4a585e7005e183c2c581cb1d022d6a017c86510d21e943d1815f163e27545ac401d8fc245cc2f2839f00321f8440285a70ace1e3a00cc3df27ad003e017800f005e007400c808f06520c9c0008879054e3f8c04181270ca60e52017c01d00320fc404792130b8a0ca4a3d8c29193e08b478283a1198500a61f485cd015e07cc3db882f0f76077c049401d803a00bc3ba802900963e4c9c9879902b200b468580638d7a370c5ca404b805e00a4359804b055e) (ReplayFast.packedGroup 6 0x4954607800f004201341d59377149101960118c0f0092003c199925500a1008e0328c2900922ca4007927d1492008c6178093074213ba011c00f0bf64c0c6a6923f004630149fe8c24816b02d4049d2550041012661485f1001e02f460783ef25e601249098c2f1576301405d871f184a122c6cd8092817b30a405e80031576003c9938c25015e495404940af8b1e02ba05ec00f1852187c024851d1576305c0bf859508ea3bdc90b8f5c8093003c61480030bb6187c30e851d0b76307c0248c17184a1b9c2c6847508b23f9c2df84808177003c1f792f3242630bc22d8c0480ff25ac03f40b5965202d40078b8d0176175c94e8c2f08264b4c61494d30baa307a05dcb29001e02d45c68145068e06cc0b78c251db2503c2c7859b0f6230a460b9025017630149b78d8f185d02ee6a68739185e4fb40bb9157015a260425d912a81730ebcab040b5801e02e405d80b5184a166c8798c16817717f491f8781017202ec93d80c68177163c61240b9965205141a381b31db205bc00780b58bfa48fa058c115021d02be1d68149112902ae9248a86815305fc0c08bb4813713146a4402d89f23d82010c02d0bb200846b98ba68043026c5308021190e495c04d8a610042321c0498b490d0e1efa04dc021190e10140498b49005a026c56980a9193e17c40bf8d2b0f7e1f0c3e087a50f121e1c9b18c9b0bae187c30e851d0bf632346498ca508ea16542ce85790ec23de2054cad3169200b49698c9b02de051c016861f1db214742cd8c8c813700846438093005a49ec0284021805a008c93e8a608003000401040118002004204bc0011a11008e01192891949008e0498b490826025c64f8df90f7e1e9411b8bf907da41540114097800249ec65140938002328c2ed924901262b4c64f817f07fa494464d858f03363bda049c0011946024c0008ca303c21d442fb8097193e4b1482e92c71926326c04f86bd09a61744294861f0a1247aa04bc001233a328a049d2f31949008e9098023186d01ee924805080db176430c406387c6459c9b140618bb212aa02cc4252409014e2f685290b1a4b3a01fcf43249200fc30f851d1fe2120475a84ff1e7501460008021009b363c014c0170bb2255c30f861d0a1214742dd85e300ae014402680291a3232946858d1519f6166423a8da08053187c28e875100522f5c5e78bd30b322e9a014c0291a0a33dc68680af017a35e2014c05319e600a468040538ea2077c2ea8d790f6202241d18c9a809b2e043a88b7b162a2dbc5b38b7703c2134c22c84750a5217442c68fe7110e018485082a4802f01340ef80170bb2187c30e85090a3a16ec2f1805700b230ac6508d0719f2343c1fd86290baa1164a07875b1b3a014a02cc7510bb2187c30e85bb0a3a015c2f1850903be30a464f8d0519ee34341fd86290baa1164a07875b00a73d3c3d887b70d7a13a2028d2170906460449f404f8246509200bc04d0bb2187c30e851d0b76015c00b8d15185e342c0278cfa802f176430f851d0c3a16ec02b805103be1d440298017183e17542698c250a16110202bc70b245e4dc200bc61f0a3a14242ec895712060fec3ad86bd002e015c19281ad00b22f3c25a8cb880b31d440ef85d500b217543a881df00c611d4030842d09de32fa031ccf527fa32ca02bc75100ae2f3c62e80e71971015e0ef85d50ea2134c02b856f00b1015e62a806118c9005e2ec83fb0eb61af425586410c3e1474481862925461fac284895704a6005c1af84830d260bd41cc917908420b24192812700ae235c67940578baa1d440ef84d300ae01665e4806117a5015e2b788d718a9014e30f851d00a2014c60b84751eca120441986910e99014e30f851d0a1217644ab890307f6014c3ad86bd00ae2f245e98bcf03be1754030405784da3de465f858d1965014e2ec84ab0c82187c95183fb0fd6094c1af869305ea0e648bc84210592049c791405199262fe464689031936013e31484590b1a3d3a026c95716f62c540f085d90c3e142428e8b8116522dbc5b3875107f6240c3ad8b770d7a17440304043806a000c49685e12492007201ac003125a4674002402fa68a0402001c00325ee0092014c58d27cd009601280190006417496391410caa4fcc44983330275006600c92730216421c03d85db095612f41e64025803249cc0128003083a45041998380804b042c80d85a901760054012400f800230b2001c02f2616000c0078c368047083c63d400f925600bc4ab802f25e6176c985802307f2406c01a843907f2176c0f18819258e025c0074023805217bc011802f00061044985905d0c3e027c2848167174e1c1c8a140358bb6042c0c981d900ba0e6439b84aa8053008c01792f32616000c5d480291911008e01792f32616000c53192c512ae41743a88a5f145e4b1c30f809f0a521af40118a5c805f0004001802d018a0072016c0011945000e0018957000a000c4ab801c805310142f8842b01a60c5c014809f203650aa014c0d3062e1e548a1401d80022a22001c003173a00749798c6f0ea20ff490c809f258a4b1c35e8c650a52187c62e80238a1217441c7401d800231b2001c3fd000610ac00c9219003a008c3af8029062e4b1ca369521213e03c455f87071d9100a600e8a388047000c00c801d25e62f7a00ec3fd2432027c96281e10be2008c00e8751258e)))) (q (q (ReplayFast.packedGroup 6 0x47c048809700620a04747851d09be2f2400d8c5480630c9431c915f023e04940938e231c5200c427380891c8d025e25484a51c8502468af8e451d263afc04884a71ee102468af803109ce3dec044c2c11ade0982033c02d064a3da40938125023e14740b68e491d2e3b0403384a71ee5019e01884e71f020b04787825f04f23c7c3428f7c8063314c06d8bc6805b0c94079802701123d4c018802d1ed2049c04b402d9e8636cc1928297005a39241348f1f25be019c1c3838d215a0af488f402d81ee048408d802c8063009c19280f31ea6022414b8ef91e8603dc0dd8e49024e048408d8f69005b3a5c760803109c60244059879d102e40ec7be91b5005902ae1258cf0814b3dcc72481bd1df1025e5798f72804f187c28e81270112009c024843d008e11b4337874e804f14748508125024e02249478027012e405c235846d0bae19e430e85bb0ab6347446c83f306d5025e02381ae8113009c008407f838e3bda024c0ad009206d40e18ef68093390c0dc8e32804f00048798325009a01240008025065201fc6718cd308b24a3c5b08c4f011221e48a68caf048e025c01080271e31025e0a580971dca3b9c71890b3095e3ba204bc77d1e310226026804900020094194807f19c6334c22c928f19d2163404481db03b204d40b980450efa3e7c73682751fa5022622c80271fa639b4134828104ea3ec47f7917b1f3d01fe000928f00e101ee33c866880e3176492a807a8097313c5e1804b19d101965e1802509a62d842ea8ce9189e33c43ca856e809733c41078cae809301340258161000207640bb815b064a0ca414b80570a12147402485d7253a00940329249002d01966788c4f17861b5c2f984d300c901262eb804880cb036c936829480af187c000404b809a076a024d26b020e43e40b6804b0092313c6698ce919e20f0c6574053977633746238cd9041e329a026ce95000100fe03c807d024604744b984fa804b00a466d803f1a1600941f5804d1a0a012c5e79213087e32e420b820f18b9013693d8096804b00a466d80250022025c026817729d62f3c0bf817d1a0a32e42ec92f50bf21ce4427806d016a455a026c021007e342c0148cdb004a00440258bcf009a2dbc1f393ed0f7e1e946ca8310809b00a466d83f1012e1764010803f1a16009400892d72492494465c8d0507163402025c0290f02336a014c04d1a0a00a45b780250022025c0258bcf24aa4c9c01080af1a01013604b8029233a2dba014c09724f600a2021d2550bb214ac03f402980862f3c20280288087013468584070053341401280110086001c04b92550042014c60f80a5063a00a2029c09724aa0084012801112064a8c68086fb0b1e3a2a026cd0507c600940088043000e025c6a68af919721c741d381810b8634042eb804d00421f8418e8949183d01361f180250022025c6a68cb9074e34140c085c30471012ea938096808700fc685809700962f3c9208c5d0dae03cc021851d19e600940088f730b3616540268d008097025c021851d19e600fc68585f3080e0094008804b1a0a014c680859b00ae2dbc0a393630f621ed481287af219e43441058c5d197205dc39c91d30172008202bc03f1a16025c021851d009646746824053807e342c04b80430a3a012c026d2d31a09012e67985f3004a004404b817f295211d42ca87c10f0e014c2ba85d91a02149c02b4043812e010c2eb90f9179e01b404b85d7004a00442dd85f91a0a52a43df87d50fda240c385937124aa307c2ad86bd004205041d680708087009400880971a02010c2fc85fd1a0a2f3c0578092808701b404b403f9b1e025a012c09701260d1c012809724f6336c01f921d197100fe682803f0f022f3a01fc09724fa000c5b793fd0621009601083ab004900a61f181ec804b025c2ec92491a0a025c4ab8bcf0096336c20280430042363c0128b6f0052001c92b87bf204a1e94402940f1a8634044818c1e804b17646c780250b7e4a0482e9307258e423c01f404b812e255c5e7804300424874944927b1972342c2778d048087495404b401d80960082003c01d0bb2001c6b98a38800f007493d801d0bb22a1c0039473003a02ec50a929d15161d442f88043145201340f08a83281e14a43dd8ad114fd010e2ed80030155001e00e85d9009a0194545800714d629cc1cf84ef0155001e0218a2914e601340038a83120629240448a7e800f00742ec804314520194545804d281e1ec481293ed02ee02f40218a2914e60134a7a8006817b12ac29286410e6e03641af40438176010c50a406594e6013400e80bd150e353498c8a6b073e030400e8307078e4c6452a85fb0bb201b43ad85250a12019205ec0bd14e503065248a730432295205ec0bb142a000c514801d0bf601346a68a6b1c5a4ff438e8a830ede0f1c92840bb809a02ec53983ad07be030454382cf017a0feca7a40c1a4f6007205ec0bb14e601340579251150502ee05d8a87009a51cc9448a8b07e22a0c1c5921314d502ee00e85f90176548451440bb803a17e49448a8b0bee176497a804d28e62a0c036940f0f6240949f690d102ee29ac8ab8739109e02d63a684b90d09019600e85fb0d9229fc263818a809b008492a801c809313c40e8924b0099008e92a932702e1003e007802312ae2e32011c00f0092008c05a8aba80470124011800f00ca) (q (ReplayFast.packedGroup 6 0xeb40db902527da328203dc00b00eb02c40448ce8808f0014879800b011234340048061008e01d4721406795a2009202ad2d30009011e00481b3000a048405f80c4806301a488581ae80373b540188f5c801703240028047012a002c058800900ce06cc0b7807b0126104c00285d9003603d43ef81050b1e3b8c02a85d320de505c8544105875e320207ac07b0126104c0058095001205fc2f880b1020a163c07a410580ce45da07ac00b0162338a049c0050bb24a7400580b119e1002e04a807b0012006c185811300160b3a03dc07b0126025600292e720b9024e0388b1480f7032403880b1178601c403d8bd303d600240878021000a024c35e85d90ba60024185889f080e0eb49b187b50fde1edc3ec83e300e2006c00280f5012a147430d8b8e8127174c00480050bb2467c3ad86fb07ba4c8c42087bb1b2901ee0028047a1e6024a004c0050022041409580270a3a049c08f914d0012011a036c0bb202e0492023c0b100da00146c7804710ea012405d4047883a011c05d846d022e01ea023c83322fa485c82840098012120c05d8047008904ae01380050162147408f944300da10746a6923b05d60c2412686850d5a19b48cf4125824a04ac06e80e11cf104ae73980cf1ff901269158048824b39f480580df1ffd0416002927b020a004208dc14d1131045e1e590570611041600280710192187c8798127024a48ac0ec804520ba0412074c97f044e03a208ac01b0112003a089c3e307c22ca2087cbd3028e0524585410d9c86037471f40e59c8a0394721410b80b6390a084d1f312fe04c2083c0c9004102e635e80b881cb039471e410381aa2f0a080ce3f01a638f2001c003125903fe151800e81fb0c7c18d8c0e81f7011c43940538a3a0012016c02d00a5025e04b8e3a81f3176c0019249125903d603080750f5903ce769854481df03bc7af8f7101a63d42078c0bd1eb903be07780dd01ca3d2a077cf5d01ae3d3a075cebd1d72034c75b40e9807a11ac2eb944a805316dc0144019894e0062073c4a900310396252801881c7165400c40e1893a006206fc49b0031037624c801881b7125400c40d98926006206bc4910031034e247801881a3123400c40cf895e006200fd0f3003d032e092913480874c9c02140c9a4aa0012062c5db113200e44304015802a05aa061c689222d02aea3980c6811349ec0024081893e0062039c33703c243440a487bf05c60ea2036c32b00360cc2035cd8f000901862cd8018803f04d4030806d039e01aca05801f17d101b63a7892109121d32035d461233a4b5c0d54061a50a1aa404780610659016e039801880af144c00c4053a142472c9ad854f0e3611b44c49034809f001434f806b0bf241fa00bc31f062a313a005c3ad0041000602b800b023a048c000801b00b601b400b85fd1136107c1b1401787f6494402d800b00da369400080571b1e0fec28e80c5023a048c05880190a124a3c044801b052e030c2de898d0eb6032403c803f029e04dc027801707a20a2c055897b213e0e4c029808108b23f547e282631f650326000805b251e49540b7406d80020224924405b800249ec064800100ae002c6c783fb0a3a031405880190a124a3c044801b052e1d6c30e85bd0bfa016c01f81d5031201b414582b91222427c00b80ab00a6020422c8fd51f8a09bc7d04081989202045de406d8016015c000808907f61d6c00d9255009d016e02d91190021016e00080570016022430e85fd0a3a016c03640c98002015c00583fb0a3a031408e80890ab21f9c4cd85c1007e00440489118818b00f403d409180b64e0c44e81a880170fec9288001251e0fec06185fd008a002c92a81e7012101160ed81af0021002e00d80450016135a061c0010112187201ac1d3006902fe0068015011501de03b817f1279002e00d80bf2146002a03dd01700f611b2060c5d9000902f623a801880cf06cc033407580ea006205dc609003102ce22c80198166006205cc0a7285d02d693980048167001430f885b0a41006600c8cd2816349f40024019800a363c00c40af9186001200cccfb00320012049d22b000901c64ab8004804f187c00240198bb2009c00892490031009e915809312ae33d493d8bc9015e33da00cc75f004e4b1c6c1801911261bfc82e861f24e6048c1178cb30e8200ac38f8cf6804f17646b980b100e2009c5e440b18ebe02cc2ec8d7301622ee2059c08f1b0e541c90e92730036224c38486ad0de502c69158cf524e6187c5b381df0162503c04940b18bee1d443d887bb204a4fb40bb9215199a451c6684027804e001a024c4691d6602c201ac049002100a62de861c804f495421580f7005200840598035264e004467a80af004d02ce92a802107be10149928b66804f009c063403581ee00d2013c521004d0066947801881631c248cf40ad8bf20012016c51d005900160028001000d025e77881bd1e7d0246008816f035d00b60168083016204ba044c5d9000101b6344808a80cf03ec07c8b3e803b00840a2801c8063071479d402d8106147409840278bf201b200dc001064a006c01680270c3e049c28e813d0bb20fec030875b11ae1a44160862304c100b600d86cf0c961cbc030401b8f2a009c192801b1ea63d3431c81270a3a457c71e8f5105023ce200dc61f004a019c28e802d02da0c9431c8127024a) (ReplayFast.packedGroup 6 0x248200ac0130022013400e927f01920004008801322324c9c00a855e802700e401a8013000201cc00880ad018e16cc2dd801b0186369438991a10e9e001c25f80e30215006e00080ad00e616ecaa381af0982015a009c03500e600e405686890022004c38991170035004e00080ad00e616ec0578da50026216200dc00100e602b404c801b0076542401e81c509f23ad201ec4f91d5900ee76b8f66806b00e405680730d12436c00881af015a01cc01a403981924c9c0cd403780020324993891a806b00048ea80a2802f005c000800680670024008400d801a00dc058402f80020232002c0ef000a03ec07786e30e9d001600080c7000a0042016c1030013009c0478009243a024c1f88d59087e105c6fe809b04d50026016802f01120022017c02f00661d240ed81d9003e460c02340338e860252017c02f0972009a017c6910112121c0ec402d83b6007c0ec400b801624b200ec001012e007401684bb00de02dc055402d80263cf200ec0010169006600e8e8680131d343a78833009601b2000c02700a60124004802d0002014c017400980020144029806a800300040298048800b038c0784001800a0024000802c801301440298032800b002434e8053210a18dc0008005003200b423480a108da027c01e8034805b014c077401980a6002484280010d3a18dc00c846901dd00660299085000a027c01c807b00e6014c08e821500c60244006846d0fcd0026004802d003204740664019800218dc029801900730114036401980a2002431b805300820004029801908d202846db402d800200b4028800900a600140448040805b0004029802d023a01548508260805b0024181801100a2014c01680390076010c020403b80120c0c31b8001004a014c2348c6501663fbc7d882671f8500e6008805300c2038c632804318d100b600483030002014c01680e3135231a2016c0010d42002418180530e6a31a405e8ffb1f6a099c7e34001805a1a4c347869100fe014c0048039023a360418180010022033462783b1018a01840718c65013e31a201cc02d0c6e014c02280530d22011a016c00900a2014c356866f005a04a48f08046805b014c356866d001201444cc86710cde00e4a7391b5023a014c01d80510012000405f802d28be03fa016c0b117d2033401640458142011201cc00900a601c4356866f00ca002418180530d5a19b402889990ce219bc01d812900ba014402980090002022c01c82a30aba03cc612406580a60474023405180ca01440918053008e42740ec805900210196028812300ab014c00c405180a6015409180510246014c8f780551c8a3dc406f8f5e80ab47cc02a895c80c736941c88039083e06643c940578d12021a01ac689006900660728019019e039c7a740199ee200647a84051821a033c0708f5c8097460c0ed402d81e63192015c057000d004e012850f000d0016000804900d9000601380790106000405684830b7a16cc2dd807d1372048c0158005005a18fc05d80ee800b048c03e808313720014009402d80560004a728079010602b4241807300ea16cc004806500a200b4077402b8002539403e8083137202b403980750b7a002401780d10d5a1a4c3478303013a012c004830300c6033401582e518d21c7c62140d18cda12cc3a4409d824601f404189b922f20e6404e818909f503167eb8fd301ae3f7c01d8fe11d460092002c11b000900be0178004817703a4002400b80160012024c049000902de53d8004805b00b4002401f803e0012058c0c5000902460488004815f15ac002404380860012032c0650009027e8008004812b541c00240939b0e0012040d2a3000901fe42d800480f7175c00240758bf60012039c5fd000900a630e80048003020c03e802900023cec03a8f3e80030014014808300fa00240008f5d00e644547b3810901a23d3a039c009137201cc6c08f2c80e7001475e8f5d01de00bc27f8f72807701cc86c40018052020c03e800900f600ec794807f01de00048e3826f1e0d01fe7948d8104fa3d7a01dc07d010626e4004803b01ba034c03f8d81214209bc785407f800a03bc075802f09fe3d4a03dc00500124454084807b1eb6034c7a6407b81b602047a54029a36a0014041861f000a0024842802921c1018e79f806300eb03740698f39231e3d02039c001112501c6348908506e60c0a037cf3f1de2159c79d406d899a02ea02cc04d00b101ae34b8033a11a002402f803280c7460479d40599c66473404b404d80de025c0dd807e8047001407b80f925624c1c9a5905d2926008a009c01309f500fe94b9447035100ee06f80dd01a638e47978d811e4d00be34686ad247612cc0174029890a18dc8c0805f0076482c120808b067a00a401f4047808e390c7a780d91eb9011e080801901be3d2a017c64b00b218e2005c00b2a4e2f5a005c0c9001649f467485db1b3e30a41f092f31a3217dc20993271a1a1d440d98021075a417498383fd28c6360c96385bf013e1bec35e84a300e600bc35a811918d210743e6400b95fe4174983934b016e053427d90f3258e16fc35e848121b201b2004c047015e0024038800b0112025403d879f022a0c2c5bd8d770049002603d8009075a041a023c00b00ea01ac00580891a1a0224038800b0f3e011c00481b306160324026816f17ae2dec9b180630f62))) (q (ReplayFast.packedGroup 4 0xe0128001000a01cc006807517be1d440648021015a000c58a8bc3000e031c2f180a7253e003c3db8bd3105e02e49b8400f83be14a42d5400d800202b4002800300ea00340038cf1170210141f19325004900360008007001a00140398011005a36c438e800f286a338a007c001082600146fc87bf0f4a02b4063800316c2350400740118022000405680c70a52104c3a88012801f032400780210102503c37d87b103ba3a2a009c1e10bc637e43e380668023000400680ad000a000c0088b7710ae240c5944011820e104c2bf8024801b03542098df90f861e8c00680fd015a003c6f88024801b000406a84131bf21efc3d287c30f12003405680050006031c03985e30b66032425587eb2afe1b2401080250d5250fc765835f0ec204445b0400d800202b406385e3017a00ac28184d3004900160068005015a16cc2dd80112a0a270a008c005002202b4039803100b100360648011001a05bc88c8005015a01a4244921720fe1aa43a6400d8022004c0d78001000a017c006808480270004002804f002202b40398075123e51948859197090603b4963934b20ba009c06584bb0606029403b80171ddd00160088013002a03240028d83003705bc88c40058192004c00a8011223205bc00080ad018e004c2b887430022446400a8005006e) (q (ReplayFast.packedGroup 2 0x32400d40058002001c001803300120014071805b005e390a002c00328e600040018023015a00cc0048073000a06ac00f803f24264b5401283ed21360062002c003004e023c011830b0a1200cc00480730bc64464026816f07d64b54002843f0b1e0ffc6968bd2800b01cc0018009015a06ac01980a91ded) (ReplayFast.packedGroup 1 0x20304014400180060fc4909800100e6000c00480ad0356001400580330156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36683 : (runProg 6 (evenMask 217) (s36683,get4 s36683 0) p36683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h80 h92 h102 h103 h108 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36683 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R Z7798 u108 108),(R u1 Z7 1)⟩,⟨(R Z721 u80 80),(R (R Z4719 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),Z5447,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6554,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨(R u20 Z1009 20),(R Z4875 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1812 u103 103),Z5601,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z360,Z4136,Z360,Z360⟩,⟨Z1196,Z5046,Z1196,Z1196⟩,⟨(R u39 Z1998 39),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2975 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z522,(R (R Z4454 u56 56) u120 120),Z522,Z522⟩,⟨Z1381,(R (R Z5189 u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6198,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3324,(R (R Z7479 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4756,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5480 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6713,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z255,Z3880,Z255,Z255⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨Z1830,Z5642,Z1830,Z1830⟩,⟨Z2626,(R Z6984 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z391,Z4186,Z391,Z391⟩,⟨(R Z1225 u56 56),(R Z5093 u102 102),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z5954,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R (R Z7421 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨(R u20 Z1415 20),Z5235,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2268 u60 60),(R (R Z6315 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3393,Z7527,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4801,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5526,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z4023,Z287,Z287⟩,⟨Z1134,Z4967,Z1134,Z1134⟩,⟨Z1857,Z5692,Z1857,Z1857⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7078 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨(R u93 Z1292 93),(R Z5118 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z3051,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3051,Z3051⟩⟩,⟨⟨Z579,(R (R Z4576 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1476 29),Z5263,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7637 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z993 20),(R (R Z4834 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6818 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨Z1164,Z5001,Z1164,Z1164⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7204 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z501,(R (R Z4356 u56 56) u120 120),Z501,Z501⟩,⟨Z1343,(R (R Z5144 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2189,(R Z6074 u108 108),Z2189,Z2189⟩,⟨Z3216,(R (R Z7457 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4659 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6470,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3539,(R (R Z7713 u92 92) u108 108),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7814 u128 128),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4736,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5455 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2447,Z6578,Z2447,Z2447⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z4894 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5607,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z369,(R Z4155 u102 102),Z369,Z369⟩,⟨Z1200,Z5059,Z1200,Z1200⟩,⟨Z2030,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2030,Z2030⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7403 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z541,Z4475,Z541,Z541⟩,⟨Z1401,Z5215,Z1401,Z1401⟩,⟨Z2241,(R (R Z6234 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3335,(R (R Z7486 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4764 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R (R Z5495 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2493 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1117,Z4931,Z1117,Z1117⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u124 Z2662 124),(R Z7015 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4203,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,(R (R Z5098 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u45 Z2084 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z560,Z4531,Z560,Z560⟩,⟨(R u20 Z1421 20),Z5246,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2300 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3422,Z7572,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,(R (R Z4809 u56 56) u120 120),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5535,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4034 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1142,Z4973,Z1142,Z1142⟩,⟨(R Z1866 u108 108),Z5701,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2769 126),Z7114,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z475,Z4326,Z475,Z475⟩,⟨Z1309,(R (R Z5123 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2158,Z6030,Z2158,Z2158⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R (R (R Z7443 u16 16) u80 80) u92 92) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4596 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,⟨Z3493,(R Z7660 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z997 20),Z4842,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1759 u102 102),(R (R Z5573 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2532 49),(R Z6833 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,⟨Z1174,Z5007,Z1174,Z1174⟩,⟨Z1945,(R (R Z5739 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2893,Z7221,Z2893,Z2893⟩⟩,⟨⟨Z505,(R (R Z4405 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1354 u92 92),(R Z5158 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2199,(R Z6098 u128 128),Z2199,Z2199⟩,⟨Z3237,(R (R Z7464 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4677 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5426,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z6494 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3551,(R Z7741 u108 108),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,Z4744,Z767,Z767⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2458 u16 16),Z6606,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4907,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,(R Z5619 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4164,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1204,(R Z5064 u102 102),Z1204,Z1204⟩,⟨(R u39 Z2035 39),(R (R Z5843 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2987 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨Z1406,Z5222,Z1406,Z1406⟩,⟨Z2247,(R (R Z6302 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4772,Z908,Z908⟩,⟨Z1628,Z5509,Z1628,Z1628⟩,⟨(R u49 Z2500 49),Z6751,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z269,Z3975,Z269,Z269⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨Z1840,Z5662,Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4227,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5104,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),(R Z5986 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z564,(R (R Z4540 u56 56) u120 120),Z564,Z564⟩,⟨(R u20 Z1430 20),Z5252,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2312 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,(R Z7590 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z983 u84 84),(R Z4817 u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6795 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z4050,Z300,Z300⟩,⟨Z1146,Z4984,Z1146,Z1146⟩,⟨(R Z1870 u108 108),Z5711,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2801 39),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z489,(R Z4336 u102 102),Z489,Z489⟩,⟨Z1323,Z5131,Z1323,Z1323⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7447 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4607 u56 56) u102 102) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1490 93),(R Z5284 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3512,(R Z7669 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3765,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1001 20),Z4852,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1763 u102 102),Z5587,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2552 113),(R Z6849 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4104,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1180,Z5015,Z1180,Z1180⟩,⟨Z1949,(R (R Z5749 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u49 Z2908 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z509,Z4422,Z509,Z509⟩,⟨Z1358,(R Z5164 u102 102),Z1358,Z1358⟩,⟨Z2209,Z6122,Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4690,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5432,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2395 45),(R Z6510 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3568,(R Z7749 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4751,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5474 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6654,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z4917 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1826,Z5633,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z4171,Z383,Z383⟩,⟨(R u20 Z1212 20),Z5088,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2045,(R (R Z5859 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u126 Z2991 126),(R (R Z7413 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z550,(R (R Z4500 u56 56) u120 120),Z550,Z550⟩,⟨(R Z1410 u92 92),Z5229,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2255,(R (R Z6309 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3359,(R Z7516 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R (R Z4780 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1632 u16 16),Z5520,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2507 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z4006,Z276,Z276⟩,⟨Z1128,Z4960,Z1128,Z1128⟩,⟨Z1850,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,(R (R Z5111 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2138,(R Z6002 u108 108),Z2138,Z2138⟩,⟨(R u124 Z3035 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z569,(R Z4556 u102 102),Z569,Z569⟩,⟨(R u29 Z1471 29),Z5258,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R Z7614 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z4826,Z988,Z988⟩,⟨Z1723,(R Z5553 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R Z6807 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4065,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1152,(R Z4993 u102 102),Z1152,Z1152⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5719 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2828,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z497,Z4348,Z497,Z497⟩,⟨Z1332,(R Z5139 u102 102),Z1332,Z1332⟩,⟨(R Z2184 u108 108),Z6066,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4651,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6450 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3531,(R (R Z7705 u92 92) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z172,Z3794,Z172,Z172⟩,⟨(R u20 Z1005 20),Z4861,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R Z6864 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z4119,Z354,Z354⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨(R u39 Z1984 39),Z5778,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2942 u125 125),(R (R Z7303 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z513,Z4443,Z513,Z513⟩,⟨Z1368,Z5177,Z1368,Z1368⟩,⟨Z2214,Z6154,Z2214,Z2214⟩,⟨Z3318,(R (R (R (R Z7473 u16 16) u80 80) u108 108) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z715,(R (R Z4695 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6538,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7799 u108 108),(R u1 Z11 1)⟩,⟨Z722,(R (R Z4720 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R Z6567 u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,⟨(R u20 Z1010 20),(R (R Z4885 u56 56) u120 120),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1813 u103 103),Z5602,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6889,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z363,Z4151,Z363,Z363⟩,⟨Z1197,(R (R Z5047 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u39 Z1999 39),(R Z5801 u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2976 124),(R (R Z7399 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,(R (R Z4455 u56 56) u120 120),Z531,Z531⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨(R Z2238 u108 108),Z6202,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3325,(R (R Z7481 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4757,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨Z1111,Z4926,Z1111,Z1111⟩,⟨Z1831,(R (R Z5643 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2628,(R (R Z6985 u92 92) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z392,Z4187,Z392,Z392⟩,⟨Z1229,Z5095,Z1229,Z1229⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5958,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R Z3022 u60 60),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨Z1416,Z5236,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R Z6317 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,(R Z7532 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4802,Z934,Z934⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5528 u56 56) u120 120),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2512 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z4026,Z290,Z290⟩,⟨Z1137,Z4968,Z1137,Z1137⟩,⟨Z1860,(R (R Z5694 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2757 u56 56),(R (R Z7080 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,Z4314,Z466,Z466⟩,⟨(R u93 Z1293 93),Z5120,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨(R u124 Z3080 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z580,Z4587,Z580,Z580⟩,⟨(R u29 Z1477 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R Z7645 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z994 20),Z4837,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6821,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,Z4082,Z332,Z332⟩,⟨Z1167,(R Z5003 u102 102),Z1167,Z1167⟩,⟨Z1937,(R (R Z5734 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7208 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4376,Z502,Z502⟩,⟨Z1350,Z5147,Z1350,Z1350⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨Z3232,(R (R Z7459 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4660 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6474,Z2382,Z2382⟩,⟨Z3540,(R (R (R Z7717 u92 92) u108 108) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7818 u108 108),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4738,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5457,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2452,Z6586,Z2452,Z2452⟩⟩,⟨⟨(R Z191 u84 84),Z3843,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z4900 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,(R Z4156 u102 102),Z372,Z372⟩,⟨Z1201,Z5060,Z1201,Z1201⟩,⟨(R u39 Z2031 39),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z542,(R Z4479 u102 102),Z542,Z542⟩,⟨Z1402,Z5216,Z1402,Z1402⟩,⟨Z2243,(R Z6250 u92 92),Z2243,Z2243⟩,⟨Z3337,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4767,Z883,Z883⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z6736,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,⟨Z1118,(R (R Z4933 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1835,Z5657,Z1835,Z1835⟩,⟨(R u124 Z2668 124),(R Z7017 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4207,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5101,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z561,(R (R Z4537 u56 56) u120 120),Z561,Z561⟩,⟨(R u20 Z1424 20),Z5247,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2302 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,(R Z7580 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4812,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4035 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1143,(R (R Z4975 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1867,(R (R Z5704 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u126 Z2778 126),(R Z7124 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z478,Z4331,Z478,Z478⟩,⟨Z1310,Z5126,Z1310,Z1310⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7444 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4599 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5278 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,Z7661,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z998 20),(R (R Z4845 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1760 u102 102),Z5576,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2549 113),Z6840,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z4096,Z347,Z347⟩,⟨Z1175,(R (R Z5008 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1946,Z5742,Z1946,Z1946⟩,⟨(R u49 Z2895 49),(R (R Z7247 u92 92) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z506,(R (R Z4406 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1355 u92 92),(R Z5159 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7465 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z671,(R (R Z4678 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z6498 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3559,Z7742,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4745,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5464 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2459 u16 16),Z6610,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1083 93),Z4909,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4166,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1206 20),Z5067,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2037 39),Z5846,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2988 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z546,(R (R Z4497 u56 56) u120 120),Z546,Z546⟩,⟨(R Z1407 u92 92),Z5223,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2249,(R (R Z6303 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3352,(R Z7512 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨(R Z1629 u16 16),Z5510,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2502 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z270,Z3976,Z270,Z270⟩,⟨Z1122,Z4955,Z1122,Z1122⟩,⟨Z1845,(R (R Z5668 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5106 u102 102),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5253,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,Z7593,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3730,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),Z4819,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5542 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6799 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,⟨Z1147,(R (R Z4987 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5713 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2802,(R (R Z7192 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z491,Z4343,Z491,Z491⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨(R u126 Z3201 126),(R (R Z7449 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4608 u56 56) u102 102) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3527,(R (R Z7690 u92 92) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3767,Z159,Z159⟩,⟨(R u20 Z1002 20),(R (R Z4855 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1765,(R Z5589 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4106 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1181,(R Z5022 u102 102),Z1181,Z1181⟩,⟨Z1950,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4424,Z510,Z510⟩,⟨(R Z1359 u92 92),Z5172,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2210,(R Z6126 u92 92),Z2210,Z2210⟩,⟨(R Z3263 u125 125),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z695 u16 16),Z4691,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5434 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6518 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3572,(R Z7750 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z4753,Z776,Z776⟩,⟨(R u93 Z1583 93),(R Z5475 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6671 u128 128),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z4920,Z1098,Z1098⟩,⟨Z1827,(R (R Z5634 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,(R (R Z4174 u56 56) u120 120),Z385,Z385⟩,⟨(R u20 Z1213 20),Z5089,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2048,(R (R Z5865 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2992,(R (R Z7415 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨(R Z1411 u92 92),Z5230,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2257,(R (R Z6310 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3373,(R Z7518 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4783,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5521,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z4007,Z281,Z281⟩,⟨Z1131,(R (R Z4962 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1851,(R Z5679 u102 102),Z1851,Z1851⟩,⟨(R Z2731 u125 125),(R (R Z7074 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4239 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5114,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2139,Z6006,Z2139,Z2139⟩,⟨Z3037,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z573,Z4564,Z573,Z573⟩,⟨(R u29 Z1472 29),(R Z5259 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R Z7629 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z4827,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1729,(R Z5554 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6810,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4068,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1154,Z4995,Z1154,Z1154⟩,⟨Z1925,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1925,Z1925⟩,⟨Z2831,(R (R Z7198 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z498,Z4350,Z498,Z498⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨(R Z2185 u108 108),Z6069,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7453 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4652,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5303 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),Z6454,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3533,(R Z7706 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨(R u20 Z1006 20),(R (R Z4864 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1800,(R (R Z5594 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6865 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z4120,Z356,Z356⟩,⟨Z1190,(R (R Z5038 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u39 Z1987 39),(R (R Z5785 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,(R (R Z7305 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z517,Z4444,Z517,Z517⟩,⟨Z1369,(R (R Z5179 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2215,(R (R Z6174 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3319,(R (R Z7474 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4696 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5442,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2411 109),(R Z6541 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3591,(R Z7776 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7801 u108 108),(R u1 Z16 1)⟩,⟨Z724,Z4733,Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2433 u103 103),Z6570,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z188 u84 84),Z3817,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1011 20),Z4888,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1814 u103 103),Z5603,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6893,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z4152,Z365,Z365⟩,⟨Z1198,(R (R Z5053 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u39 Z2001 39),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u126 Z2978 126),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z536,(R (R Z4456 u56 56) u120 120),Z536,Z536⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R Z6206 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3328,(R (R Z7484 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4759 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6719,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1114,(R Z4928 u102 102),Z1114,Z1114⟩,⟨Z1832,(R (R Z5649 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u20 Z2644 20),(R Z6994 u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z395,Z4188,Z395,Z395⟩,⟨Z1230,Z5096,Z1230,Z1230⟩,⟨(R (R Z2082 u102 102) u120 120),Z5962,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3023 u60 60),(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z558,Z4528,Z558,Z558⟩,⟨(R u20 Z1418 20),(R Z5238 u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2298 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3397,(R Z7546 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z4804 u102 102),Z936,Z936⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5531,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z4027,Z294,Z294⟩,⟨Z1139,(R Z4970 u102 102),Z1139,Z1139⟩,⟨Z1863,Z5697,Z1863,Z1863⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z471,Z4316,Z471,Z471⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨Z2156,(R Z6026 u128 128),Z2156,Z2156⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R (R Z7441 u16 16) u80 80) u92 92),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z581,(R Z4594 u102 102),Z581,Z581⟩,⟨(R u29 Z1483 29),Z5267,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7648,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z995 20),Z4838,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1737,(R (R Z5568 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6823,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,⟨Z1170,Z5005,Z1170,Z1170⟩,⟨Z1940,Z5737,Z1940,Z1940⟩,⟨(R (R Z2838 u103 103) u120 120),Z7217,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z503,Z4378,Z503,Z503⟩,⟨Z1352,(R Z5148 u102 102),Z1352,Z1352⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨Z3234,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4671,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5422 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6477,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,Z7733,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7850 u128 128),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z5458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2456,(R Z6599 u128 128),Z2456,Z2456⟩⟩,⟨⟨(R Z192 u84 84),Z3845,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),Z4904,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4162,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1202 20),Z5061,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2032 39),(R (R Z5839 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7406 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z543,Z4487,Z543,Z543⟩,⟨Z1403,(R (R Z5218 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2244,(R (R Z6294 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3339,(R Z7490 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z894 20),Z4769,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1624,(R (R Z5499 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u49 Z2496 49),Z6740,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z265,Z3886,Z265,Z265⟩,⟨Z1119,Z4936,Z1119,Z1119⟩,⟨Z1836,Z5658,Z1836,Z1836⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7038 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z402,Z4215,Z402,Z402⟩,⟨(R (R Z1250 u84 84) u120 120),Z5102,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z5978,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z562,(R (R Z4538 u56 56) u120 120),Z562,Z562⟩,⟨Z1425,(R Z5249 u102 102),Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,(R (R Z7581 u92 92) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z4813,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4036 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1144,Z4978,Z1144,Z1144⟩,⟨(R Z1868 u108 108),(R Z5708 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z486,(R Z4333 u102 102),Z486,Z486⟩,⟨Z1321,Z5127,Z1321,Z1321⟩,⟨Z2161,(R (R Z6042 u16 16) u80 80),Z2161,Z2161⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R Z7445 u16 16) u80 80),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4603 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5279 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z6406 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,Z7664,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u20 Z999 20),Z4848,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1761 u102 102),(R (R Z5577 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2550 113),(R Z6841 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4098,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1177,Z5011,Z1177,Z1177⟩,⟨Z1947,(R (R Z5743 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u49 Z2901 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z507,(R (R Z4407 u56 56) u120 120),Z507,Z507⟩,⟨(R Z1356 u92 92),(R Z5160 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7466 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4679 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5430,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6502 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3564,(R Z7747 u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R Z4747 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5467,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2460 u16 16),(R Z6638 u108 108),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z4910,Z1091,Z1091⟩,⟨Z1823,(R Z5624 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,Z4167,Z380,Z380⟩,⟨(R u20 Z1207 20),(R (R Z5069 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2039 39),(R (R Z5849 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u126 Z2989 126),(R (R Z7411 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z547,(R (R Z4498 u56 56) u120 120),Z547,Z547⟩,⟨(R Z1408 u92 92),Z5224,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2251,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2251,Z2251⟩,⟨Z3355,(R Z7513 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R Z4775 u102 102),Z927,Z927⟩,⟨(R Z1630 u16 16),Z5515,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2505 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z273,Z3990,Z273,Z273⟩,⟨Z1125,(R Z4957 u102 102),Z1125,Z1125⟩,⟨Z1847,(R Z5673 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5108,Z1254,Z1254⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨(R u124 Z3033 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z567,Z4551,Z567,Z567⟩,⟨(R u29 Z1469 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R Z7598 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R (R Z4822 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4055,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1148,Z4990,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5716,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2805,(R (R Z7193 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z492,Z4344,Z492,Z492⟩,⟨Z1329,(R (R Z5134 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2182,(R Z6058 u92 92),Z2182,Z2182⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7450 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4618 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3528,(R Z7693 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3773,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1003 20),Z4858,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u39 Z1770 39),Z5591,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4107 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1183,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1183,Z1183⟩,⟨(R u39 Z1978 39),(R (R Z5770 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2928 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,Z4431,Z511,Z511⟩,⟨Z1360,Z5173,Z1360,Z1360⟩,⟨Z2211,Z6130,Z2211,Z2211⟩,⟨Z3274,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z696,Z4692,Z696,Z696⟩,⟨(R u93 Z1532 93),Z5436,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6530 u92 92) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3575,(R (R Z7753 u108 108) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4754,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5476 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6674,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨Z1828,Z5637,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6948 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,(R (R Z4175 u56 56) u120 120),Z386,Z386⟩,⟨Z1215,Z5090,Z1215,Z1215⟩,⟨Z2074,Z5875,Z2074,Z2074⟩,⟨Z2999,(R (R Z7417 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z554,(R Z4518 u102 102),Z554,Z554⟩,⟨Z1412,(R (R Z5231 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2260,(R (R Z6311 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3375,(R Z7519 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4799,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5523 u102 102),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z284,(R Z4015 u102 102),Z284,Z284⟩,⟨Z1132,Z4965,Z1132,Z1132⟩,⟨Z1854,Z5687,Z1854,Z1854⟩,⟨Z2734,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4240 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5115,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z6010,Z2145,Z2145⟩,⟨Z3042,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3042,Z3042⟩⟩,⟨⟨Z574,Z4566,Z574,Z574⟩,⟨(R u29 Z1473 29),Z5261,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7635 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z991 20),(R Z4829 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1730,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2525 49),(R Z6811 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z4071,Z328,Z328⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z1928,(R Z5724 u102 102),Z1928,Z1928⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7199 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4354 u56 56) u120 120),Z499,Z499⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z618,Z4655,Z618,Z618⟩,⟨Z1500,Z5306,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6458,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3536,(R (R Z7711 u92 92) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,⟨(R u20 Z1007 20),(R Z4869 u102 102),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1801,Z5597,Z1801,Z1801⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z4123,Z357,Z357⟩,⟨Z1193,Z5041,Z1193,Z1193⟩,⟨(R u39 Z1989 39),(R Z5796 u102 102),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7306 u16 16) u80 80) u128 128),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z518,Z4447,Z518,Z518⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3320,(R (R Z7475 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z719 u80 80),Z4707,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5443,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,(R Z7777 u108 108),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7811 u128 128),(R u1 Z18 1)⟩,⟨(R Z745 u16 16),Z4734,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z5453,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z6574 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z1042,(R (R Z4890 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1815,(R (R Z5604 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,(R Z4154 u102 102),Z366,Z366⟩,⟨Z1199,Z5058,Z1199,Z1199⟩,⟨(R u39 Z2002 39),(R Z5806 u102 102),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u126 Z2979 126),(R (R Z7402 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z539,Z4466,Z539,Z539⟩,⟨Z1400,(R Z5213 u102 102),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6218,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3333,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4761,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6723,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1116,Z4930,Z1116,Z1116⟩,⟨Z1833,(R Z5654 u102 102),Z1833,Z1833⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7009 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z398,Z4196,Z398,Z398⟩,⟨Z1235,Z5097,Z1235,Z1235⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R Z3024 u60 60),(R (R Z7424 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z559,Z4530,Z559,Z559⟩,⟨Z1419,(R (R Z5243 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R (R Z6319 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R Z7567 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z941 20),Z4806,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4030,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1140,Z4972,Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R (R Z5698 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7110,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z472,Z4320,Z472,Z472⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z2157,(R Z6027 u128 128),Z2157,Z2157⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R (R Z7442 u16 16) u80 80) u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z585,(R Z4595 u102 102),Z585,Z585⟩,⟨(R u93 Z1484 93),(R Z5268 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6382,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3467,(R Z7653 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z996 20),(R Z4840 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1753,Z5571,Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z6831 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,(R Z4087 u102 102),Z340,Z340⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R Z7220 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z504,Z4396,Z504,Z504⟩,⟨Z1353,(R (R Z5153 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2198,Z6086,Z2198,Z2198⟩,⟨Z3235,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4672,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5424,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6478,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3543,(R Z7734 u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R Z4742 u102 102),Z750,Z750⟩,⟨(R u29 Z1567 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R Z6602 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z193 u84 84),Z3847,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),Z4906,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,(R Z5618 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4163,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1203,Z5062,Z1203,Z1203⟩,⟨(R u39 Z2034 39),Z5842,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2986 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z544,Z4488,Z544,Z544⟩,⟨Z1405,Z5221,Z1405,Z1405⟩,⟨Z2246,(R (R Z6298 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3341,(R Z7494 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z898 20),Z4771,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1627 u16 16),(R (R Z5505 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3974,Z267,Z267⟩,⟨Z1120,Z4953,Z1120,Z1120⟩,⟨Z1838,(R (R Z5659 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4219 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1251 u120 120),Z5103,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),Z5982,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z563,(R (R Z4539 u56 56) u120 120),Z563,Z563⟩,⟨(R u20 Z1427 20),Z5251,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2306 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R Z7582 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,Z4814,Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4047,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1145,Z4980,Z1145,Z1145⟩,⟨(R Z1869 u108 108),Z5710,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z7190 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z488,(R Z4334 u102 102),Z488,Z488⟩,⟨Z1322,(R Z5129 u102 102),Z1322,Z1322⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z593,(R (R (R Z4606 u56 56) u102 102) u120 120),Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3503,(R Z7666 u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u20 Z1000 20),(R Z4850 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1762,(R (R Z5583 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4099,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1179,Z5014,Z1179,Z1179⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨(R u49 Z2907 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z508,Z4418,Z508,Z508⟩,⟨(R Z1357 u92 92),(R (R (R Z5161 u56 56) u102 102) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R (R Z7467 u16 16) u80 80) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4680 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5431,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),(R (R Z6506 u92 92) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3566,(R Z7748 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4750,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2461 u16 16),(R (R Z6651 u108 108) u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z4912 u102 102),Z1095,Z1095⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z4168,Z382,Z382⟩,⟨Z1209,Z5072,Z1209,Z1209⟩,⟨Z2041,(R (R Z5853 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u126 Z2990 126),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z548,(R (R Z4499 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1409 u92 92),(R Z5226 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2253,(R (R (R Z6307 u16 16) u80 80) u92 92),Z2253,Z2253⟩,⟨Z3357,(R (R Z7515 u92 92) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z4777,Z928,Z928⟩,⟨(R Z1631 u16 16),(R (R Z5517 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2506 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3994,Z275,Z275⟩,⟨Z1127,Z4959,Z1127,Z1127⟩,⟨Z1848,(R Z5674 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5109,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u124 Z3034 124),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z568,(R Z4555 u102 102),Z568,Z568⟩,⟨(R u29 Z1470 29),Z5257,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7612 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4825,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5552 u102 102),Z1712,Z1712⟩,⟨Z2522,Z6806,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z310 39),Z4062,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1149,Z4991,Z1149,Z1149⟩,⟨(R u109 Z1917 109),(R Z5718 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2807 39),(R (R Z7194 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z496,Z4347,Z496,Z496⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z6062,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7451 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4619 u102 102),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3530,(R (R Z7698 u92 92) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3793,Z163,Z163⟩,⟨(R u20 Z1004 20),(R Z4859 u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1789,Z5592,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6863 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R (R Z4108 u56 56) u120 120),Z353,Z353⟩,⟨Z1184,(R Z5028 u102 102),Z1184,Z1184⟩,⟨(R u39 Z1983 39),(R (R Z5775 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R Z4435 u102 102),Z512,Z512⟩,⟨Z1364,(R (R Z5174 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨Z3317,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R Z4694 u56 56) u120 120),Z714,Z714⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5437,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2398 45),Z6534,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3578,(R Z7765 u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4755,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6694,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1107,Z4924,Z1107,Z1107⟩,⟨Z1829,(R (R Z5639 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2617 113),Z6974,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,(R (R Z4176 u56 56) u120 120),Z389,Z389⟩,⟨(R u20 Z1218 20),Z5091,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5919,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3018,(R (R Z7419 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4519 u102 102),Z555,Z555⟩,⟨Z1414,Z5234,Z1414,Z1414⟩,⟨(R Z2266 u60 60),(R (R Z6314 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3378,(R Z7524 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4800,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5525,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z4022,Z285,Z285⟩,⟨Z1133,Z4966,Z1133,Z1133⟩,⟨Z1856,(R (R Z5689 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2753,(R (R Z7076 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z455,Z4251,Z455,Z455⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6014,Z2150,Z2150⟩,⟨Z3044,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z575,(R (R Z4575 u56 56) u120 120),Z575,Z575⟩,⟨(R u29 Z1475 29),Z5262,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z6358 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R (R Z7636 u92 92) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z992 20),Z4831,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1734,(R Z5558 u102 102),Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z329,Z4075,Z329,Z329⟩,⟨Z1158,(R (R Z4998 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R Z2835 u120 120),(R (R Z7200 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z500,(R (R Z4355 u56 56) u120 120),Z500,Z500⟩,⟨Z1342,Z5143,Z1342,Z1342⟩,⟨(R Z2188 u108 108),Z6071,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R (R Z7455 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4658 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6462,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3538,(R (R Z7712 u92 92) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R u20 Z1008 20),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1811,(R Z5599 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z6884,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z4130,Z359,Z359⟩,⟨Z1195,(R (R Z5043 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z1996 39),(R Z5797 u102 102),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7382 u108 108) u128 128),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z519,Z4448,Z519,Z519⟩,⟨Z1376,(R (R Z5183 u56 56) u120 120),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z6190 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3323,(R (R Z7477 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4718 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R Z5445 u102 102),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6550,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3595,Z7782,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36683 ok36683)
