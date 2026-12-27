import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9076473705580984451092) (lf 57349)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 8264952087519248678956) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 882795697320525860) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 9445795897723312766998) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 9371720687753653223440) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 117659824472116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 1153059505665212472) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219409) (lf 3252619) (lf 9076861030542101807152) (lf 5436219409)) (node (lf 1369121227842879504) (lf 7527055294175667142684) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854107422429315212) (lf 129752774959212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 1153059509691744372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1543675913) (lf 92369916772382) (lf 9445795942803289505896) (lf 1543675913)) (node (lf 135802102669491) (lf 9371864810638310735902) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 738675560569667598) (lf 16577650887) (lf 16577650887)) (node (lf 2007225) (lf 8781695088973470040072) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1335443) (lf 3162391) (lf 1044943975134068756) (lf 1335443)) (node (lf 56628540203047) (lf 13691805772) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 882796796832153638) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293082253) (lf 3539277) (lf 8707745998485074772004) (lf 95118293082253)) (node (lf 130304007577771) (lf 100065222246416) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 123157516910646) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 114362498113616) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248239752) (lf 3473791) (lf 8781587028970692018232) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 7527172387765978988572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388905489) (lf 882790748243132424) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 6789068426640514777096) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 1008901985317683246) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 1130533258372415502) (lf 1843401) (lf 1843401)) (node (lf 68727329366077) (lf 7674584201973245181964) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 7231862349700968775702) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575993) (lf 7527136368864564609070) (lf 8657575993) (lf 8657575993)) (node (lf 1876163) (lf 828759092217905179) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3359067) (lf 6789194543922755797030) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 117657408552976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1062963871671484496) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371454885892) (lf 900809545336029200) (lf 1107994373138595908) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 819747501761806366) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1153006725885853704) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 9445408580458776805384) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 855771350710796430) (lf 117660831776854) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516147) (lf 900825489865244736) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130517865612050452) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186634616894) (lf 6124994650483552600078) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 8560172038198548529174) (lf 92918464454791)) (node (lf 128104447385737) (lf 783718703803252752) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734412161093) (lf 9298167915131978907694) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130537658700693552) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3228009) (lf 9002839867066505691184) (lf 44531361898509)) (node (lf 131403384971431) (lf 9297870667660967264284) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 138552156323916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 1071986464089030764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327059) (lf 878296495806578716) (lf 1062977068696698984) (lf 30238650327059)) (node (lf 134702322458773) (lf 7084369466302363254814) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 108862054170636) (lf 14295802005) (lf 14295802005)) (node (lf 9372058511608756486326) (lf 7674728314962298044424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 532509) (lf 878307492130979886) (lf 532509) (lf 532509)) (node (lf 2056363) (lf 13691584588) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 108862054252566) (lf 6241755165) (lf 6241755165)) (node (lf 17249067261) (lf 891820487888896014) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 7674584206371291693076) (lf 548869)) (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 138001998184484) (lf 1040479) (lf 1040479))) (node (node (lf 42333143965709) (lf 3522881) (lf 7674593222366639472676) (lf 42333143965709)) (node (lf 59926403964965) (lf 7895990169053459496976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 139650057355316) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 936856485035114564) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 3219847) (lf 891820490707468344) (lf 97316511015049)) (node (lf 106114751783085) (lf 7084369465202851627036) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747471) (lf 1130481580922486792) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 6493884492663606050824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825393673) (lf 819744752982736926) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1130500273023090702) (lf 135804116164759) (lf 135804116164759)) (node (lf 1908921) (lf 9076861008551869251592) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1107994369917370388) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 15033720928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 936839992360697894) (lf 17248821457) (lf 17248821457))) (node (node (lf 774704907479523466) (lf 3539279) (lf 1071965573972082724) (lf 774704907479523466)) (node (lf 103915728511141) (lf 7822284257551779889168) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 129755660902508) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 8781695115361749106744) (lf 10134659219)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 936833943771676680) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781667380) (lf 8559955857719852957704) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 85837127663780156267462668) (lf 94569275613228) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405158271937331252) (lf 864790095776448564) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778323) (lf 1107970730014720014) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 891813890684813324) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 9076536757075279380502) (lf 10134560903)) (node (lf 128104447402149) (lf 6346391609265000529936) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305118384) (lf 9298023799943902789678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130511270421233712) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3490139) (lf 1062958374851543078) (lf 96217938911371)) (node (lf 26941189316623) (lf 138548129792016) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 9372081002112122585152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130537660848177232) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 954852740864573456) (lf 9445669822222513602628) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 1144006674933071902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 698140415009931276) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975162423) (lf 891809492369801224) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8191210140077751713934) (lf 1597608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 12886278208) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130533258775068692) (lf 1728667) (lf 1728667)) (node (lf 141304358887647) (lf 6125057700878335901710) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 92368641532038) (lf 3473717) (lf 1044943975268286486) (lf 92368641532038)) (node (lf 128105521160329) (lf 900812294115098640) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 882806692436803640) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473615) (lf 3195245) (lf 7674728336952530599984) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 819747501627588636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 9371954912317672259668) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1108015258624950299) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 864780749122306076) (lf 1153049061244272744) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 9371765731446508404766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 936857583271673864) (lf 16577896633) (lf 16577896633))) (node (node (lf 6510092317) (lf 11678277678) (lf 6510092317) (lf 6510092317)) (node (lf 4362575925) (lf 1135023665605214292) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1044920335768289302) (lf 16980386013) (lf 16980386013)) (node (lf 17249067201) (lf 9445669792535699652622) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 7674674278363839266836) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 1135012670153392192) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697043081) (lf 3441021) (lf 936857586492899384) (lf 114908697043081)) (node (lf 106114751783057) (lf 100066027552796) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 8707493781512778776584) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 466953) (lf 918841536971112478) (lf 466953) (lf 466953)) (node (lf 135801968320663) (lf 918828893258481708) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150857) (lf 108862054187022) (lf 14430150857) (lf 14430150857)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 9002947938064399990804) (lf 4630618117)) (node (lf 127005338443943) (lf 17046986878) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 3424597) (lf 8560226089090658467876) (lf 1171471)) (node (lf 130304007577741) (lf 9371810759746200797200) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 112163071557696) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059760200) (lf 134153707413620) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 92369916657680) (lf 9445795916415010439224) (lf 14161207443)) (node (lf 12282388627) (lf 9371900838335818137628) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734800) (lf 1062934733338279944) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662517) (lf 7231799291609604079624) (lf 16443662517) (lf 16443662517))) (node (node (lf 990878240020267148) (lf 107214062026798) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526455) (lf 12080971828) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 1130494775867523092) (lf 614427) (lf 614427)) (node (lf 9445872513900345000124) (lf 936857583540109324) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 8560081966206000955414) (lf 11208351879)) (node (lf 101716168335497) (lf 7084261372214724771856) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231119024) (lf 112161863598126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1130517867491098672) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 3473761) (lf 8707908129171172032550) (lf 783705509597364358)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248530) (lf 13087408144) (lf 9445795923012080205892) (lf 954862087519248530)) (node (lf 99517816152213) (lf 6715398556030482104350) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 747682759690207244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783987) (lf 7231952413996934955016) (lf 17114783987) (lf 17114783987))) (node (node (lf 6509813789) (lf 878307491996762156) (lf 6509813789) (lf 6509813789)) (node (lf 1564851) (lf 954873083440300104) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 738675561106538518) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 7674584203072756809742) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 109962438246537) (lf 3424567) (lf 1153030366325374998) (lf 109962438246537)) (node (lf 8560118005452542083208) (lf 11275468816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 7822284277342989189172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1130517868027969592) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3285391) (lf 1044943977013116976) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 954855490448949276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1153051255569743899) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 918841536836894748) (lf 1153052359779156078) (lf 118209782210711)) (node (lf 31339772698647) (lf 8265006123018195828766) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 1071941932861472780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023657) (lf 1098987169857306632) (lf 2023657) (lf 2023657))) (node (node (lf 6510092305) (lf 12080930868) (lf 6510092305) (lf 6510092305)) (node (lf 4094074909) (lf 15033761888) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997)) (node (lf 141304224555201) (lf 9445804900524521013262) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 7674728321559367811092) (lf 1597575)) (node (lf 1026915284316102818) (lf 13423370312) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8523358271) (lf 112161729380396) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1153059504323035172) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743115) (lf 3375437) (lf 8707691955289546227748) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 98965710602256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 1130537660042870852) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 3359103) (lf 1107994372333289528) (lf 936828446616682632)) (node (lf 106114751733905) (lf 7896071240443822080028) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223433) (lf 792718755695558664) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 9445372551661757775880) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 9076626847213796245654) (lf 864786797241565230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761481) (lf 1044920335231418382) (lf 1761481) (lf 1761481)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3260709) (lf 9445804903823055896596) (lf 1105927)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 7896026214343152943150) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1130537658029604902) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239499) (lf 3408215) (lf 8707908128071660404772) (lf 3154239499)) (node (lf 130304812884109) (lf 9298077826646756917264) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 9371900858127027437632) (lf 14027399305) (lf 14027399305)) (node (lf 15638257833) (lf 140750777180288) (lf 15638257833) (lf 15638257833))) (node (node (lf 3557007381) (lf 878297594512916496) (lf 1044943978355294276) (lf 3557007381)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1098963530357309448) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 8707538817509052563464) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 109964250382408) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 1008906383364194358) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 882790749048438804) (lf 2056413) (lf 2056413)) (node (lf 70927023792239) (lf 8707908114877520871436) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 8707691947592964833302) (lf 13356032135)) (node (lf 97318121808009) (lf 86871082516496) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130533260654116912) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3195235) (lf 891813893100732464) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 7526983236581629083676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 117661435084876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1130537662458789992) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838659603) (lf 878288799225069596) (lf 1071971073811923024) (lf 5838659603)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 828747552983023628) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 8707691939896383438856) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362330129) (lf 11544059948) (lf 4362330129) (lf 4362330129)) (node (lf 1466539) (lf 1135017068535447624) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130500273559961622) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841345) (lf 891809492772454414) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11476770955) (lf 3359035) (lf 8707908120375079010326) (lf 11476770955)) (node (lf 3154485291) (lf 7084324422609508073488) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276964839618) (lf 109963242962996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 1130534360702631992) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 3228021) (lf 8707800048277673082928) (lf 44533509398541)) (node (lf 26941189365777) (lf 7895981168451274506268) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 9372081019704308629600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1108016360619688046) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 9003074071839315427408) (lf 963870385950048390)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 1130538755796418572) (lf 16577650899) (lf 16577650899)) (node (lf 2105589) (lf 8781587002582412951560) (lf 2105589) (lf 2105589))) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 17047027838) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 747687708499165220) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7674521155976508391444) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 9445408587055846572052) (lf 90117)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 108862657298459) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3350935) (lf 9076870023447705403414) (lf 1155085)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 123157382692916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 108864805756996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3277175) (lf 9445795912016963928112) (lf 79724190736521)) (node (lf 1369129474381430800) (lf 95667980976156) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8707854109071898083468) (lf 698134917183275016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 1153059509825962102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393685) (lf 774708756708950046) (lf 9076870070726705397868) (lf 3825393685)) (node (lf 135802505339063) (lf 116558836432926) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 747682759824424974) (lf 14430036119) (lf 14430036119)) (node (lf 2105577) (lf 9003056017858387312648) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1062958373643583508) (lf 1597587)) (node (lf 10846928735012479320070) (lf 963886879429279828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1130511269750145062) (lf 17248821471) (lf 17248821471))) (node (node (lf 112710479126669) (lf 3359055) (lf 936857585150722084) (lf 112710479126669)) (node (lf 95119232770189) (lf 9297978747454954586128) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 138002669551696) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3506559) (lf 9002947957855609290808) (lf 1204243)) (node (lf 864788446912512144) (lf 109961632350236) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12396644407632368042000) (lf 1130511267736879112) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329415253) (lf 7231790284410349322248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946329101) (lf 1135014319085289502) (lf 1946329101) (lf 1946329101)) (node (lf 3825655861) (lf 11678318638) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344712) (lf 1071941932995690510) (lf 123159665344712) (lf 123159665344712)) (node (lf 114852675792889672658419772) (lf 6789194529629104635916) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 891802896239460374) (lf 2617368583)) (node (lf 97318121824421) (lf 85771570872336) (lf 97318121824421) (lf 97318121824421)) (node (lf 8657575985) (lf 7822284274044454305838) (lf 8657575985) (lf 8657575985)) (node (lf 1876131) (lf 828759096714264624) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3391835) (lf 7674638259462424887334) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 123154966773776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 9371954901322555981888) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 1130533262801600592) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 1153030369412382788) (lf 99516339626131)) (node (lf 64325255864357) (lf 864783498035593246) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1153059502443986952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 891802895299936264) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 123156577935456) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 918839888374759488) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1044920335634071572) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186097745982) (lf 6493929531958414721038) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110510650499207) (lf 3375413) (lf 8707745990788493377558) (lf 110510650499207)) (node (lf 101716705222793) (lf 810740301567524880) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115943860034904130) (lf 9371954891426951331886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1107982275759226928) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973577) (lf 3260777) (lf 9076626843361478115376) (lf 1140973577)) (node (lf 131403384971407) (lf 9371657643955939688476) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 139651667968076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1130534364192292972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371463) (lf 783715955829489692) (lf 1071984267951456360) (lf 47830836371463)) (node (lf 6936804533563976614036) (lf 7527091324072197799966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 138001997987852) (lf 16443416725) (lf 16443416725)) (node (lf 17249001717) (lf 8707745983091911983112) (lf 17249001717) (lf 17249001717))) (node (node (lf 794653) (lf 900827139535339566) (lf 794653) (lf 794653)) (node (lf 2056347) (lf 1135019267558703180) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 138001998069782) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002337) (lf 1062958373240930318) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 6789194534027151147028) (lf 548871)) (node (lf 10773348927598900822020) (lf 1008913531800387648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 1044925283906158628) (lf 778271) (lf 778271))) (node (node (lf 42334217707533) (lf 3547567) (lf 8781397866791225835556) (lf 42334217707533)) (node (lf 26941055082509) (lf 8264925050528321617936) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 7379562420672666271798) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 3375485) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 97318524526737) (lf 7527091322972686172188) (lf 97318524526737) (lf 97318524526737)) (node (lf 1504262754990161994) (lf 698139315229851656) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 131407344877742) (lf 6789032397843495747592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 172041) (lf 864780749256523806) (lf 172041) (lf 172041)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 828747553117241358) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 9445795890026731372552) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 8560226080294565445652) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 7084360467899201519662) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918820095555379338) (lf 3244369) (lf 1098987171736354852) (lf 918820095555379338)) (node (lf 97318390243469) (lf 8265006115321614434320) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 7822338327135587500096) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059760200) (lf 138004548599916) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 8781713129760258621496) (lf 12013707411)) (node (lf 12282405043) (lf 9371864809538799108124) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 1130517864806744072) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724904574675183108148) (lf 8707529810309797806088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 103914386137229) (lf 107213927809068) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 900818892795478068) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 698140415546802196) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 7674674273965792755724) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 6494001593950499291158) (lf 11208302727)) (node (lf 101716705222823) (lf 6420178585559972954128) (lf 101716705222823) (lf 101716705222823)) (node (lf 9445602264933595545776) (lf 109962840309806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 108863463579696) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3318163) (lf 1107994371125329958) (lf 96217938911367)) (node (lf 61026184060967) (lf 139647641436176) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1130538760359821392) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966516703378) (lf 1008895936393117712) (lf 8707908145663846449220) (lf 98966516703378)) (node (lf 93091568025198314593337364) (lf 7084324430306089467934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130485979237498892) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 7674638242969750470664) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253981) (lf 139651064332414) (lf 253981) (lf 253981)) (node (lf 1548459) (lf 1135012670488936512) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130534358286712852) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 6789140487533087719438) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 109960827576454) (lf 3506485) (lf 1062958373777801238) (lf 109960827576454)) (node (lf 6789194545579406164104) (lf 918826692624613392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130511270958104632) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957263) (lf 3244397) (lf 8707746005082144538672) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 864783497901375516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 138552693194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1108015261108060268) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 878307490923020316) (lf 1071986466974711916) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 7527136360068471586846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 1044943974328762376) (lf 17249001705) (lf 17249001705))) (node (node (lf 532497) (lf 13087653934) (lf 532497) (lf 532497)) (node (lf 4362575917) (lf 1008923975550238806) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130531059885998102) (lf 15101304989) (lf 15101304989)) (node (lf 141304358772929) (lf 8707908115977032499214) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8707691946493453205524) (lf 1138823)) (node (lf 125906229502117) (lf 1135014321366990912) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7527172396562072010796) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1130537657895387172) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 7084360451406527102992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1477237857281671176) (lf 9371810780636921724982) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040927463) (lf 1130533261996294212) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559501) (lf 3473789) (lf 1044943977549987896) (lf 114910844559501)) (node (lf 106114751766697) (lf 7379562406379015110684) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448841) (lf 738675560167014408) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 6493893499862860808200) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 954852741804097566) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1008900885806055468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761493) (lf 138001998004238) (lf 1761493) (lf 1761493)) (node (lf 2072827) (lf 8707502790911056789516) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325175) (lf 7084369475098456277038) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 1130533259983028262) (lf 876647) (lf 876647))) (node (node (lf 25840603766799) (lf 3473749) (lf 8781587017975575740452) (lf 25840603766799)) (node (lf 103915460010125) (lf 109960827043856) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 9298077853035035983936) (lf 13490495625) (lf 13490495625)) (node (lf 197919140266056) (lf 138005085470836) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7748434236364146507923) (lf 774708755769425936) (lf 9003083065844430651448) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 123159329702032) (lf 1130533257969762312) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576213) (lf 891795198718427144) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 107214598897718) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639145) (lf 864791195288076342) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608356753915930) (lf 792718756500865044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 1062958373106712588) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 8781442895090918227990) (lf 13355835527)) (node (lf 128105521160359) (lf 7379409277394614468624) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620096901296) (lf 9298077843139431333934) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 1044931880975925296) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 3490145) (lf 9076861025044543668262) (lf 783713206245908618)) (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 138551887888456) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1071984265065775208) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 116560313417877) (lf 1134996725959720976) (lf 9445804930211334963268) (lf 116560313417877)) (node (lf 134702322573461) (lf 7379481342685233922078) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 1130494775330652172) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 891813890416377864) (lf 16577880247) (lf 16577880247))) (node (node (lf 253969) (lf 900827139401121836) (lf 253969) (lf 253969)) (node (lf 1564843) (lf 963880282695057480) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 747682760361295894) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 8560027918612425900046) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1138699) (lf 3473719) (lf 8560226081394077073430) (lf 1138699)) (node (lf 8560118009301034123400) (lf 1134999474738790416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 954875284611965122) (lf 8265006135112823734324) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15638241477) (lf 1130531062167699512) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3482023) (lf 1062958375522631728) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 11275567132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 139652339056726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1153051255569866860) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 819742003734659206) (lf 954852741669879836) (lf 1108019662040252532) (lf 819742003734659206)) (node (lf 65424767508519) (lf 105563719991326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1540295949585891350) (lf 1130534357749841932) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16577798329) (lf 1107994369112064008) (lf 16577798329) (lf 16577798329))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 1135030262674980960) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1107970730551590934) (lf 16980353229) (lf 16980353229)) (node (lf 17248821441) (lf 6789077440436839301140) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 8560172037099036901396) (lf 1204363)) (node (lf 1026919682362613922) (lf 1135017070347386952) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 792724804284579878) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3391821) (lf 9076626836764408348708) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 7084369458605781860368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 112162400469046) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130538759554515012) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 1153030368607076408) (lf 7674638247921714299016)) (node (lf 7084346957107568115856) (lf 8265006121918684200988) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5436416017) (lf 1130500272620437512) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 5534689829625983565832) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 900815594260594734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 1130531059349127182) (lf 15101239497) (lf 15101239497)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 9445831925420820168724) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 7379400270195359711248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1107976778201088038) (lf 1892581) (lf 1892581))) (node (node (lf 3154370575) (lf 3424599) (lf 8781695104366632828964) (lf 3154370575)) (node (lf 6936768500368374268044) (lf 8265096187314162008080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 117660629778496) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 140754334302336) (lf 15638241449) (lf 15638241449))) (node (node (lf 5704491029) (lf 810737552788455440) (lf 1062958376864809028) (lf 5704491029)) (node (lf 31339638579237) (lf 139648446742556) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8781325793804024987656) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563215) (lf 112161460944931) (lf 2080563215) (lf 2080563215)) (node (lf 12953526441) (lf 12215189558) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 108862054236180) (lf 1810587) (lf 1810587)) (node (lf 69826975227999) (lf 8781713105571002810380) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1122313) (lf 3522863) (lf 8781478923887937257494) (lf 1122313)) (node (lf 128104984289445) (lf 9297870661063897497616) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1071953478740197424) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3342691) (lf 7674674293757002055728) (lf 9346855575561)) (node (lf 97318524510351) (lf 7895918118056491204636) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 123158993305676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 1130538761970434152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691241495) (lf 92369916755996) (lf 1098992671576195152) (lf 3691241495)) (node (lf 134702591025317) (lf 6715425577628246376478) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 1130504670935449612) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 8781478916191355863048) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509813777) (lf 13087637548) (lf 6509813777) (lf 6509813777)) (node (lf 1466523) (lf 1144024267790205000) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1130504671606538262) (lf 6241820749) (lf 6241820749)) (node (lf 70927023611969) (lf 7674638246268285353998) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13624254603) (lf 3391803) (lf 8781695096670051434518) (lf 13624254603)) (node (lf 11745468587) (lf 7379472327789397770256) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1130537659237564472) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473609) (lf 3309941) (lf 8781587024572645507120) (lf 3288473609)) (node (lf 35737416622097) (lf 94568469331996) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 139654889193596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 1130538762373087342) (lf 8523735147) (lf 8523735147))) (node (node (lf 963870386419851398) (lf 13087506460) (lf 9076861048134287851600) (lf 963870386419851398)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 1153059502712422412) (lf 14430134423) (lf 14430134423)) (node (lf 17248985273) (lf 9002947931467330224136) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351843) (lf 900825489529700416) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 1144052855092527228) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 792723704772952100) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 8559964871516177481748) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 6493992585651732906004) (lf 155653)) (node (lf 10773132750418740527108) (lf 954870336271843392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 108862658273316) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957888523) (lf 3375425) (lf 9445804904922567524374) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 7379481334988652527632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 108864805494852) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 3449251) (lf 9445804919216218685488) (lf 97316511015053)) (node (lf 1369129474381414416) (lf 7084360458003596869660) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5436432399) (lf 1130480481410842632) (lf 5436432399) (lf 5436432399)) (node (lf 140203773452463) (lf 5239505895649074839560) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188425) (lf 878296495940796446) (lf 9445804952201567518828) (lf 188425)) (node (lf 101717107859607) (lf 117658348077086) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 1130494775464869902) (lf 16577650839) (lf 16577650839)) (node (lf 17248886969) (lf 8781713103371979554824) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 873787397950750854) (lf 3473693) (lf 1071965572898340884) (lf 873787397950750854)) (node (lf 10847144912193109418018) (lf 14228676692) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341855) (lf 9371954890327439704108) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 108862792491046) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3408207) (lf 1044943976207810596) (lf 112711552868493)) (node (lf 130303739125925) (lf 7379562399781945344016) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 138550679928886) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 127556637646952) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 3539327) (lf 9445669815625443835960) (lf 3422740499)) (node (lf 864788446778294416) (lf 7822338307344378200092) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085556937) (lf 108862054137864) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 891794099206782984) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4093878285) (lf 1144021518340046878) (lf 4093878285) (lf 4093878285)) (node (lf 4362543159) (lf 1144009974139043886) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 114852675792889672658288700) (lf 891809492638236684) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 7674584207470803320854) (lf 2617434119)) (node (lf 101716168335525) (lf 9371648630159615164432) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288241712) (lf 8265006131814288850990) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 1130504673351368752) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387271) (lf 3440987) (lf 9445525690541763067942) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 9298167898639304491024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1071971070926241872) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 918813493921341456) (lf 8707800059272789360708) (lf 117108525670547)) (node (lf 64325255864341) (lf 900812295054622750) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 7674584199774221926408) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459926) (lf 1376291) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 954868685393788992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1130531059751780372) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 891795199121080334) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261111943) (lf 3391797) (lf 8781532967083465801750) (lf 110512261111943)) (node (lf 128105521225897) (lf 819747500822282256) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926090784102505085681668) (lf 138550143057966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1130538758212337712) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 3309929) (lf 9445561724836340236336) (lf 26939175854089)) (node (lf 131404458746023) (lf 783718704608559132) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 117661971955796) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 878297595318222876) (lf 1099005865715728488) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 936833944040112140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 8781532959386884407304) (lf 16577896681) (lf 16577896681))) (node (node (lf 4362313745) (lf 918829992434565166) (lf 4362313745) (lf 4362313745)) (node (lf 9224227824150015983770) (lf 1144026466813460556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002305) (lf 1107994369514717198) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 8707655917696434176020) (lf 155659)) (node (lf 99517413531813) (lf 12886237248) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1062939682415673380) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3178821) (lf 6789194542823244169252) (lf 42334217805837)) (node (lf 59926672416805) (lf 95667175669776) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559503) (lf 3391869) (lf 8560172056890246201400) (lf 114910844559503)) (node (lf 106114751783081) (lf 7822239228152575868956) (lf 106114751783081) (lf 106114751783081)) (node (lf 1504253957957566478) (lf 1130484879457419272) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 139654017663150) (lf 891789701160206344) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 466965) (lf 878307491057238046) (lf 466965) (lf 466965)) (node (lf 135801968418967) (lf 783720904437121068) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 882790748645785614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 9003083039456151584776) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 8707800032884510294036) (lf 4630585349)) (node (lf 100617059377319) (lf 16912769148) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114341567) (lf 7527082325669036064814) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1044926383417786406) (lf 843877) (lf 843877))) (node (node (lf 918828891648401546) (lf 3375445) (lf 1107994370991112228) (lf 918828891648401546)) (node (lf 130304007577765) (lf 105562780467216) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 7896125303430559924288) (lf 128107132035269) (lf 128107132035269)) (node (lf 197919140266084) (lf 130855172530286) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 14161191059) (lf 734173610343907344) (lf 9003074058645175894072) (lf 14161191059)) (node (lf 12148170899) (lf 7896161312436369653788) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 1044920334828765192) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101521842143284) (lf 8781316786604770230280) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 121508719730837) (lf 95668786282531) (lf 121508719730837) (lf 121508719730837)) (node (lf 12416639157) (lf 954862088324022324) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 738675560972320788) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 8707691942095406694412) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 8781397859094644441110) (lf 13355786375)) (node (lf 97318121824393) (lf 6641539514444890226704) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151800) (lf 7822338317239982850094) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 138001998282800) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 8707800042780114944038) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 9372080975723843518480) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 116561655005256) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1153059507275825232) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558702747794) (lf 1008913528579162128) (lf 9003074065242245660740) (lf 116558702747794)) (node (lf 101716973740197) (lf 7527046288075924013086) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 738675560435449868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798732086116386390070) (lf 8707655911099364409352) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 2080612369) (lf 783720904101576748) (lf 2080612369) (lf 2080612369)) (node (lf 1548443) (lf 1144019869743693888) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 7231862345302922264590) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 900812294115631238) (lf 3359031) (lf 1071965573032558614) (lf 900812294115631238)) (node (lf 8560118009301034123428) (lf 954855489643642896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 100067638165556) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 108864000450616) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3309933) (lf 8781532981377116962864) (lf 44533509398543)) (node (lf 8781442908838841073806) (lf 900812294920405020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 139652204838996) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1108015258960576620) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985488007) (lf 900809546141335580) (lf 1108015263993741420) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 7822284265248361283614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540295950055694418) (lf 1062934733606715404) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2105591) (lf 1062958372838277128) (lf 2105591) (lf 2105591))) (node (node (lf 794641) (lf 819754099167117364) (lf 794641) (lf 794641)) (node (lf 8389140541) (lf 14362673238) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1062934734277804054) (lf 14832804045) (lf 14832804045)) (node (lf 17249050849) (lf 8781713106670514438158) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8781478922788425629716) (lf 1204359)) (node (lf 810742502202319010) (lf 1144021520621748288) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1107975678689460260) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 891813892295426084) (lf 81000834017453136398098436)) (node (lf 90673421184014633310388236) (lf 7527082309176361648144) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12101532530700077006856) (lf 109963377180726) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 1071964473856475204) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559497) (lf 3506557) (lf 1062958376059502648) (lf 114910844559497)) (node (lf 97318390276241) (lf 7527136358968959959068) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510223437) (lf 747682759421771784) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 7674485120582419595272) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 954870333990141982) (lf 237595) (lf 237595)) (node (lf 9076653869361651925158) (lf 11544100908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255881) (lf 936833944174329870) (lf 15101255881) (lf 15101255881)) (node (lf 2089211) (lf 8781289767206029213708) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 9076861015148939018260) (lf 4630683653)) (node (lf 127005875314855) (lf 5829873768000938803216) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 1071947981182058534) (lf 942183) (lf 942183))) (node (node (lf 2080514063) (lf 3490133) (lf 9002947946860493013028) (lf 2080514063)) (node (lf 130304812884133) (lf 7822338300747308433424) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 197919140249672) (lf 135253219041398) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1220629) (lf 774698305241579536) (lf 9076870042139403075640) (lf 1220629)) (node (lf 16308920467) (lf 9298122869240100470812) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229187940496) (lf 1071941932593037320) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549861) (lf 7674521149379438624776) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651873420) (lf 105564391891008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 900819992307105846) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 1130500273425743892) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1107994369380499468) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 891813891355901974) (lf 11208417415)) (node (lf 128104447402121) (lf 7526983229984559317008) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130531061630828592) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908614) (lf 3514795) (lf 9445804913718660546598) (lf 783713206245908614)) (node (lf 91276186993368266130636814) (lf 6715326497336932417564) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625468997) (lf 139651399532616) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478765) (lf 1130534363923857512) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 1044949476047650896) (lf 1237015)) (node (lf 103916265447589) (lf 7527055295275178770462) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416787) (lf 792718755963994124) (lf 16443416787) (lf 16443416787)) (node (lf 17114783975) (lf 7674674271766769500168) (lf 17114783975) (lf 17114783975))) (node (node (lf 532511) (lf 918828892922937388) (lf 532511) (lf 532511)) (node (lf 1564827) (lf 1008916278968844360) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 2105473) (lf 9002749776382260445198) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006739467) (lf 3506487) (lf 8707800033984021921814) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 1144006673993547792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026932878649893058) (lf 105565196386356) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 1062950677531951160) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473613) (lf 3178869) (lf 1107994371796418608) (lf 3288473613)) (node (lf 1450033) (lf 1134999475544096796) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 138553498501216) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1153059509154873452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963857191810515078) (lf 1008895937198424092) (lf 1153056757825667190) (lf 963857191810515078)) (node (lf 65424767508503) (lf 9298023791147809767454) (lf 65424767508503) (lf 65424767508503)) (node (lf 1540295950055694358) (lf 1130537656284774412) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 2023609) (lf 1153030365385850888) (lf 2023609) (lf 2023609))) (node (node (lf 319523) (lf 900819991971561526) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 1144037461929738336) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130538756467507222) (lf 14832738461) (lf 14832738461)) (node (lf 1157564759124213952) (lf 7231799298206673846292) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 8781532965983954173972) (lf 1335435)) (node (lf 1026919682631049378) (lf 1008918479804039244) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 8265096202707324796972) (lf 4228309023) (lf 4228309023)) (node (lf 8657838161) (lf 1130500274633703462) (lf 8657838161) (lf 8657838161))) (node (node (lf 95118293049483) (lf 3457357) (lf 891820489365291044) (lf 95118293049483)) (node (lf 97318390292645) (lf 7527091316375616405520) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1153029265336860699) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845489248256140) (lf 3408255) (lf 8560226100085774745656) (lf 936845489248256140)) (node (lf 864788446912544936) (lf 105563585773596) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223377) (lf 828747552714588168) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 6051198663690790535176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 918829992770109486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 1062927584632987662) (lf 1843413) (lf 1843413)) (node (lf 70926889558125) (lf 6789140486433576091660) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 6125057705276382412822) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 7526974222785304559632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 100067235512366) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 9076861023945032040484) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 116557896908816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 9298122889031309770816) (lf 15638012041) (lf 15638012041)) (node (lf 15638012073) (lf 1044949473161969744) (lf 15638012073) (lf 15638012073))) (node (node (lf 5704687637) (lf 864780748316999696) (lf 1071965576119566404) (lf 5704687637)) (node (lf 64325255864371) (lf 774711505488019486) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 1107970729612066824) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 9002686722688942260232) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572064459407374) (lf 112161461657676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992488) (lf 1135007172930797622) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 138001998053396) (lf 1827027) (lf 1827027)) (node (lf 69826975227967) (lf 9076861010750892507148) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4899086345) (lf 3178801) (lf 891820488425766934) (lf 4899086345)) (node (lf 101716168319113) (lf 9371657637358869921808) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130534360165761072) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973581) (lf 3178857) (lf 8707691961886615994416) (lf 1140973581)) (node (lf 97318524477583) (lf 8264852999531353325596) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 9298167931624653324364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 1153059508886437992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5838725143) (lf 107213659275292) (lf 1107999870830952528) (lf 5838725143)) (node (lf 134702591025301) (lf 7084360459103108497438) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 882790748511567884) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 9445561702846107680776) (lf 16577650871) (lf 16577650871))) (node (node (lf 6510092319) (lf 819750800632234030) (lf 6510092319) (lf 6510092319)) (node (lf 2056371) (lf 963882481718313036) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 882790749182656534) (lf 8389369941) (lf 8389369941)) (node (lf 70926889394241) (lf 8781442890692871716878) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11476787339) (lf 3473723) (lf 8781713111068560949270) (lf 11476787339)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 112162266251316) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 1130538758749208632) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957257) (lf 3342709) (lf 9445669811227397324848) (lf 5435957257)) (node (lf 35737416605713) (lf 9371720694350722990108) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 107762542403652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291503) (lf 1153059509289091182) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026205551422750854) (lf 1135014318951071772) (lf 9445795929609149972560) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 112160789856286) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 698140415144149006) (lf 14967038151) (lf 14967038151)) (node (lf 2007273) (lf 9445669789237164769288) (lf 2007273) (lf 2007273))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130500274499485732) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 8707538824106122330132) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 891802896105242644) (lf 286725)) (node (lf 10773348927599370608674) (lf 963877535526600768) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 108862658011172) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957921293) (lf 3408193) (lf 891803996690628644) (lf 24740957921293)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 138001998446660) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 3187075) (lf 9445840948013237714992) (lf 114908697059469)) (node (lf 97318524526761) (lf 98966515908636) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376005647) (lf 698136016694919176) (lf 6376005647) (lf 6376005647)) (node (lf 139654017663206) (lf 5460866824533992112136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 466967) (lf 878297595452440606) (lf 9076897092324469669996) (lf 466967)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 792718756098211854) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105529) (lf 9003074032256896827400) (lf 2105529) (lf 2105529)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1098987170662613012) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1135023667417153620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 138001998200870) (lf 17248821469) (lf 17248821469))) (node (node (lf 112711552966797) (lf 3457359) (lf 1062958374717325348) (lf 112711552966797)) (node (lf 130303739125901) (lf 7527136352371890192400) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 139650191573046) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 138004280164456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570224147) (lf 3178881) (lf 8707908139066776682552) (lf 5570224147)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 138001997955080) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 7674512142180183867400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6241361933) (lf 94569274638371) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 819754099502661684) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 1098963530759962638) (lf 761883) (lf 761883)) (node (lf 114852675792889672121417788) (lf 7674638245168773726220) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 8560027923010472411158) (lf 9597689991)) (node (lf 92919941079177) (lf 756691608480759824) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 105564793733166) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 882802294390292528) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 3473755) (lf 8707691956389057855526) (lf 96217938927759)) (node (lf 1433647) (lf 9371954874934276915216) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130534362313244752) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 918823943845543952) (lf 8781587035567761784900) (lf 117110136283283)) (node (lf 64324987297813) (lf 11275583518) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1130484879725854732) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975260727) (lf 6789194527430081380360) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459918) (lf 1376419) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 1008911880922333248) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1062934734143586324) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 8781325797102559870990) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 110512261177481) (lf 3424565) (lf 936857584211197974) (lf 110512261177481)) (node (lf 128104984289417) (lf 864783497096069136) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 139649654702126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1153059505128341552) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3342697) (lf 891820490170597424) (lf 44531361898505)) (node (lf 131403384938639) (lf 810740302372831260) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 123159530176596) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546408279781031942) (lf 810737553593761820) (lf 1108013064970485864) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 9297978755151535980574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1130517865075179532) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 9002893888271801679880) (lf 2023669) (lf 2023669))) (node (node (lf 6509797393) (lf 1008913530592428078) (lf 6509797393) (lf 6509797393)) (node (lf 1548349) (lf 14228455508) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 8781587005880947834894) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 891813891221684244) (lf 548875)) (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 105564659515436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 891809494248849444) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 9371729694952907980816) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316510998665) (lf 3416479) (lf 8707746009480191049784) (lf 97316510998665)) (node (lf 97318524493969) (lf 7896026204447548293148) (lf 97318524493969) (lf 97318524493969)) (node (lf 12322920488879407054862) (lf 698140414741495816) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017630382) (lf 7674476113383164837896) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825377289) (lf 918823944785068062) (lf 3825377289) (lf 3825377289)) (node (lf 105015642742935) (lf 864785697729937452) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 1130511268139532302) (lf 15101255893) (lf 15101255893)) (node (lf 1024123) (lf 6493893502061884063756) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 8781587009179482718228) (lf 2483134469)) (node (lf 96218610196615) (lf 16913031292) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1130531060959739942) (lf 942181) (lf 942181))) (node (node (lf 918828892453707914) (lf 3391829) (lf 1153030367264899108) (lf 918828892453707914)) (node (lf 103915728511117) (lf 9298023783451228373008) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 138004682817646) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 878288798419763216) (lf 9076861034940148318264) (lf 12013723795)) (node (lf 16308936883) (lf 116558702215196) (lf 16308936883) (lf 16308936883)) (node (lf 114912656949392) (lf 1130531058946473992) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549875) (lf 6789077433839769534472) (lf 16980549875) (lf 16980549875))) (node (node (lf 846763051944411276) (lf 95668787241006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 1008905283852566580) (lf 106115288719529) (lf 106115288719529)) (node (lf 679963) (lf 1130493676355878932) (lf 679963) (lf 679963)) (node (lf 9445872513900345131196) (lf 8707745985290935238668) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 891809493309325334) (lf 10134610055)) (node (lf 128104984289447) (lf 6715326490739862650896) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 8265060175009817395246) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 936845489918836784) (lf 1925315) (lf 1925315))) (node (node (lf 711647915559436422) (lf 3408225) (lf 8781587019075087368230) (lf 711647915559436422)) (node (lf 25841409253391) (lf 756691609286066204) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 117661166649416) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 116560313360530) (lf 10939924496) (lf 9076861041537218084932) (lf 116560313360530)) (node (lf 101716973740181) (lf 94568603549726) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 1130493675819008012) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798700558169410289718) (lf 9445525674049088651272) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 4362330141) (lf 864785697394393132) (lf 4362330141) (lf 4362330141)) (node (lf 2056381) (lf 918844286421270600) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1153059503249293332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 891802895702589454) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 109962438189190) (lf 3408183) (lf 1107994370051588118) (lf 109962438189190)) (node (lf 8560081976655523119240) (lf 1008898685172187152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 7527136372163099492404) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 138001998348344) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957193) (lf 3162479) (lf 936857585956028464) (lf 1140957193)) (node (lf 8781505959783715651726) (lf 918826693429919772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 1130538762238869612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532423) (lf 900827138327379996) (lf 1153051260267528300) (lf 118208171532423)) (node (lf 1499191) (lf 7896071241543333707806) (lf 1499191) (lf 1499191)) (node (lf 1540282755446358038) (lf 1130533258238197772) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 17249001657) (lf 1071965572093034504) (lf 17249001657) (lf 17249001657))) (node (node (lf 794689) (lf 954862087988478004) (lf 794689) (lf 794689)) (node (lf 4094074925) (lf 1135024765116842070) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1130533258909286422) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 9076861011850404134926) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 891820488291549204) (lf 1335431)) (node (lf 8412526040113757855906) (lf 918844288233209928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 8265060173910305767468) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130538757407031332) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720907) (lf 3457353) (lf 7674674287159932289060) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 8264952072126085890064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 7896125297933001785398) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1130534361507938372) (lf 15638257863) (lf 15638257863))) (node (node (lf 792713258540826760) (lf 3539325) (lf 1071965575314260024) (lf 792713258540826760)) (node (lf 106114751766673) (lf 7822284264148849655836) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 1130494775062216712) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 8707502788712033533960) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 963859941058854942) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 819750800967778350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843415) (lf 1130517865209397262) (lf 1843415) (lf 1843415)) (node (lf 2056435) (lf 5534689831825006821388) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 9445795896623801139220) (lf 4630814725)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 7527091332868290822190) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 1130534359494672422) (lf 843843) (lf 843843))) (node (node (lf 3154255887) (lf 3359063) (lf 9076734923155465437220) (lf 3154255887)) (node (lf 130303739076749) (lf 112159850332176) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 116561118134336) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 138005219688566) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 783715955024183312) (lf 936857587298205764) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 8559964864919107715080) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414155484147122316) (lf 109962438402120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 918834390816620598) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 1130504671472320532) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 7674674279463350894614) (lf 13355901063)) (node (lf 101716705222821) (lf 8264852992934283558928) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1062946279485440048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 3162467) (lf 7231952435987167510576) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 7084261378811794538524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 116561923440716) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1099005862830047336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080563219) (lf 734173611149213724) (lf 1062963874557165648) (lf 2080563219)) (node (lf 103916265447573) (lf 95668115193886) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 1130500272888872972) (lf 14295916693) (lf 14295916693)) (node (lf 17114783959) (lf 8560117987306438590472) (lf 17114783959) (lf 17114783959))) (node (node (lf 794655) (lf 918841537910636588) (lf 794655) (lf 794655)) (node (lf 2056383) (lf 13423149128) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 792718756635082774) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841377) (lf 9445480641351349747726) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597722763) (lf 3277113) (lf 8781587010278994346006) (lf 9597722763)) (node (lf 1400875) (lf 6420241635954756255760) (lf 1400875) (lf 1400875)) (node (lf 1026937276696404162) (lf 9371810779537410097204) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 1130533261190987832) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957261) (lf 3195253) (lf 1153030368070205488) (lf 5435957261)) (node (lf 35737416622125) (lf 7084324429206577840156) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 139653010145376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386419851410) (lf 1008913529384468508) (lf 8707908152260916215888) (lf 963870386419851410)) (node (lf 65424633258023) (lf 9371810767442782191646) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134471) (lf 1107970729880502284) (lf 14430134471) (lf 14430134471)) (node (lf 17248985321) (lf 8707800026287440527368) (lf 17248985321) (lf 17248985321))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 16912810108) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1153059503383511062) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 891795199523733524) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 936857584076980244) (lf 1597579)) (node (lf 1368103) (lf 13691543628) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 116559775957036) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450695248) (lf 1130504672680280102) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 112710479093899) (lf 3490125) (lf 7674728330355460833316) (lf 112710479093899)) (node (lf 97318390292621) (lf 8264961079325340647440) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 117659958689846) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1153059506470518852) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256136) (lf 3441023) (lf 8707800052675719594040) (lf 936845489248256136)) (node (lf 797232803100295312) (lf 9371810766343270563868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395977) (lf 1130504670667014152) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 6493920521460625080328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 13087522846) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 963865989043896366) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 1062934733740933134) (lf 1745097) (lf 1745097)) (node (lf 70926889558109) (lf 891802895568371724) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 6789140491931134230550) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 7822122127965194256400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 70922862534705) (lf 9371765740242601426990) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 1153059504457252902) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3490135) (lf 9445804912619148918820) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 8265105194513416765456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 123158187999296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 1130531063778312272) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801187861) (lf 878307490117713936) (lf 1098987173883838532) (lf 46732801187861)) (node (lf 64324987412517) (lf 783718704742776862) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 9076473698983914684424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014031999119) (lf 112163273637964) (lf 105014031999119) (lf 105014031999119)) (node (lf 499755) (lf 1144014372185554998) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 936833944576983060) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634747966) (lf 9445804899425009385484) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205138888510980100) (lf 3211569) (lf 7674728322658879438870) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 774711504548495376) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1098975076504469552) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 3211625) (lf 8781478938181588418608) (lf 26939175854093)) (node (lf 131403519221927) (lf 86871887822876) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1071986461069115419) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 774708756574732316) (lf 1153035867104739408) (lf 5838921751)) (node (lf 103915996881045) (lf 98966650126366) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 1130511268005314572) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421687) (lf 891820487486242824) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 237585) (lf 864786796906020910) (lf 237585) (lf 237585)) (node (lf 1400987) (lf 1008918477992099916) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1130511268676403222) (lf 8389369933) (lf 8389369933)) (node (lf 1729453183732547648) (lf 9445525677347623534606) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 13624270987) (lf 3506491) (lf 9076861016248450646038) (lf 13624270987)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 116560312827956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 1153022670079524920) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 3162487) (lf 8707908134668730171440) (lf 44533509398537)) (node (lf 11215908654132681342992) (lf 7084333436405832597532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 138002668584987) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1130538762775740532) (lf 8523735087) (lf 8523735087))) (node (node (lf 188437) (lf 1144021518205829148) (lf 9076861061328427384936) (lf 188437)) (node (lf 101717107957911) (lf 9298077834343338311710) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 1130485979371716622) (lf 14967038103) (lf 14967038103)) (node (lf 16443580601) (lf 8707908112678497615880) (lf 16443580601) (lf 16443580601))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1130504672546062372) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 8781325800401094754324) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c47386ac9f4300ac0138fa0a5db232c40852eb809201ba1cdc6a1009a12121ccc39907a20e6a974c103256d49660f99258a5c707d497152e783ea0dcc11492810d6520760fa82c9044e02f4421890110394b962c18484a5c71a2c0228228a5c3116423f436d80a6120a1b4c36d07920da28f1c05923c54b7e2c0847e980b0fb41f483eb18094b7696e87dd0fb62fea96ecbf30fb22fd296dc06902f7004c056417782f600540bb52398eb248e296cc6890cba1c4c35588dd120e23fc3a6421583f6085296bc12902951bde00d809f23491bce37b863d0de54b561e783c70fc61f42969c78f0bbe022c92786d725a30a5c967c913109f23cc42752cd836204a48d248539116214a965c27905b14b26340821ca58f15642e7438380ee02a20e3c3cd078e184c0e3438187060e041f24241886210d412052c5885e0e4a961c65500494b060948174a57f1e5406a519b85b21e448cd52bd9106239a104c1f3005e0a4410441c5833610ac8c981c5257704a40a752b980ee034295bc077015946ce0cd91b30b9d4aae0a292aaa56b074c0f68b86a5671a8c12044e38852138a958c1eb03a62dca956c3bb08a124960f692ac910324941e2888b11014abe1bd891f10e3241443852ad83a6077c56e52ab8be206ca954c1d303da07ac5b852a783be07ac58e41b5833206d23fec1ed0ff94a9603b80aaa547067c0cc80aaa543237c47bc90911ed4a7e03b80cea53b1f1c383427d83fe09f4012529b86e608a294cc42908914a5e163870aa52b0b7c3855293879a0f7c15d529183fa1a7c32b528f8e1a202a946c1310af6150a945c2510d3e012c11e47c98f920352944c05f106b20d4943c90910194a16470886192022182941c6af044e4a0638688dca4ff241c42e527d802a006c067527b8922349a93cc27b05d1373673d83411b9949de48888b1920a22c293ac457096611da939c6570f2e1c6c2e75265a4ca49260ef9248a4e31054222526f87da1e8a233c45508cd49b62dd85cd09f549ae1b98bb4a4d332a40ea8b78a4cf07cc10447a38f1e1e8a932caad24c70784521526181de03f407d8fa6a4bf062c0c281911fe536ae174870a9a1736ac687817f1a1536ae0c581851b551c5e3cb8716a4bb115432f848b08cd496e40c88368e2f1c5c2e7525986821984019820aa4af04a40a65255a49a10e421a80d4a4a7186421c87d0a4a310b43ca87510fd21f3a927c3f70dae1e9a926c19b03891ece3ca842d0c221fac3e7869b080217a43d986c300191696308924c89c709ec18482ee89bb13742d284e2a49b1e543f5924b885a1f42924c1d315bd491e65f8cf70fb233d23fec1df03d62c6a229c5f30f6500363c987b10f661c5433b8656800b003400284d10121114622983c708a11fee00887fd0ff5491636484c8890f015c2435243923223328e1c3092385121e22c858b0d42121a920c67308e148fe33a82490d7d48f60fe838504a608fa91dc6610411485622c9214a47310cc3e652378b02121291ac1fd0d32093c11e52338d0e1aca918c32b072948be00d8174a45b04a40bc47d38f2a1f4a43bc8f110ed486e22c921aa457127c907522988ae489e0fd802491f7488c35848ef920e23ba3ffc7ff11f548966d28da30b9d488e90e88dea4431a0423a521f9196224a90ec9091069486e2c1849f0901486625092178d2e483a90ac583093e1212909c12b07c920f60948361029d2006400883c8103067c040521188b21202907c4590905483634e920b8d4a0baa900c459240148262869207900a20ba8cfc67b0de1229e8cf88a6a40b1b0c38352038f2a090434f86a30fa548063528482a3ff07f412051fd825205ca413c5eb104d47ee0a28024a3f31a848fbc459090d47d622c86a5090d477e0cc91dea3e707f43528240a3e30ffc22751ef912220664808818a3bb06648ee48a39236228a40fc8f1103d23ae48088eaa3db179c27d51eb8bd247a620391e78f261eca8f2c909111d478e352823e916f246c45b51cda39a22da402c805114d2136487884c917f235445f4803900622ea8f0c8bf11aa21d28e8c19923a1477e2fa91dd87fe06d28edc893119620ea8ecc5f30a01462e2fa918aa31b18e48c6888ca3a317dc8e847cd8f2a1f32005c00b0002197c23391d78d624756447890911bd474e0cd819f019d474620681b4a39f1b0c377486790ce241448851cd9236218a8e5c27b05d54726323864d0e0d471e31d863d0e0d471648c890aa3870ff422451c1819204a40658024a37f07fc10083e4a37b09ec16051bb898e173a8d0c78f2341468e20991a29047243c41151b9a35211128dbc20d08060aea8dac0cb038d46ce09881c490cb243c43251b188b611742e751af8a7215428d6c5390ae146ae13d840307c946a6486888694a702ec52951a783c207ac51d51a5836a06c4202814ea3470ca41bd51a18bc61e9246bc67d08ed1c3e419870d920e20fa06ac70d0c8a1c3a069c0d300260352444c925088a2026404888890b7202442d47f98ff2235c31c519ba3361f0a8cfc8f31241467616c919b9242215e479885690ab246c42a5199825200928cbc19b038d2436487890c9057246c4155195924620c646a88309233246c48c5193876a46461fd8448a31f100c15e518d920e235a8c5c199014e209e20481b4900f201c41341b3833206ca8c4c4c509f1) (ReplayFast.packedGroup 6 0x1a74970436d88b20db2120c1fd04814b260fd92c8a51707f494542098cce0822946c45d25194b5630892d4a48b116c92244538f26114a8e1c4292385492e3ca924aa437015c90d524188ae490290ac057242948fe34c923e904f06644134133833a04ca38fc7970e3d0a160ff82848f971e543e547cf8f2a1f3a3e8c7950fa108f60fe823c8993116c26441af833206ba0d8c199036106de0cc81b6843b07ec10e421b83f6086a10bc1fb042d08660fd8218847707f411d447388ae11ca23cc45708f11b3e3cc86ce8f631e4c3d847af8f261eba3d6c7930f59121622c8484866f080419b454388ba150a0e1c19b038507260cd81c88383066c0e047b58f261ed28d0c3f9234111d622b847488e3115c23853678d424d9a91ec05524790a860ff82a0a67f014499f52538f2a494a8f9c05923e5488622b9220a16313c423a50a387b20f4c1ca447788ee428a822c2630903043c0344477a162116423b90450092160c24050b7817e0092858c4a708ed08a634581f51e8a08a2162c04b03fa093416e823c857f0afc1e582c4a08b11dc822804b21461a9484fc4a7241d422624e920ea08b411484f908885c316cc1e282e11191427e23b90a321621a2c1cd90b706f2427c97792e2a703006c054537f809a4df634e920ea6f71a247a292f08737129c22c858107354cd636186ec85cb19e499a42e191aa21fa11fc251009607f4945869f05c20b9411f537982524de285ac339029d427e23b90b10cba197c85a92f3213d11fe025825108fd21264418848a6f30e440bc53298252495c01280a30bea0df626384fe847f08fc1be83e4819f0424067528383ea0b2c941532589664baa98fc65d0d55425e03f80d0a1231a6c3618656a0134a6c7a2d2810d61239e3b68450902307f412081c08def17d437b447f83fa4c7a23bcf452162232c247909f08ae428c24488112122425c804856108ee196431d867d216a11fc2b585810b0642dc822868911ce4b7e389874f120623c447186aca0133d1485888cb091e427c85184892012160c22b9378a0133d14804818120894b1e35092de915f243c45750b380ae47d27e8c7170b9e04c42a1490580b247d22b2c565258d232e7a290a3264a232a473c36f06f24224125934e9197428c40890911e8a425c465803f120a092c84448cba12e428c7a290b11fa2411446590b70d124ca402b90b1245a0dbc1c2908903ea239c11448cba1463f448228057212e3d141c488ca88d3115423448e79092220c47386b10cba42ca9a1c1f504514ace0fa868b26850a8636382a0a3c703bc02f50b38f0242d27e8c1851e8923fe06d805e911f01540fe8391256520fe0fe91e290233d14858888f2146116484b87750f02241485b90b50d12197438986ad11ba241c41f88ff1fa242cc40884850ad6160c3a7904506de0de49a790889023122424c8811213d42ce352869d211242cc97dc1f525f54de602b84809fa342c402c805321124ddc7e84905807e4de40fe9088917716cc45d890511894de601f803d211241148f1c38523c54dde345930aa6eb01ec2e7537380a647da9b8c65f0d0e1aba84bcf450322425a9b1c0f100bd4c7e351931ea53b1b0c94e488f9e8a42c417a86a904de09d43ba8781076642d4851845900b21a949b180590d4a42c485b86890cba1ab444793258b064c92447c45911be242444790b10cba121424c909f08aa00b4234854b2012204401e922d2089232e0bc81292651204601688e51196204407d805ea57b204c95e86aea6df4af4409536d909218e444188daa6d7122490752e580ae4b929b4c5570b9d4d9e22c80570b1612129b2c697090711640268482a6c7122424153618d261afa9afc2670d7d23a648488e8a6bb19a42a5872a9037241c40d535b851e199426b9340a6b349fc180534783ea4d1a987c673261d4c66308862aa61f15849874879923621e41e250b1a1624c648518789009a3d1402b90450312425a985c1f526154d5e3379320a6ab193438553538d7a01aa98cd3191e8a42c4851935188b21a5c2548482a69f07f48f1534d88ae11da9a5c5f103614d2631e870aa68f089c181927fa4fe20fa9a2c3cb05d120864838820a6334c64858534386e208a299ac45726690d5e16d83e4869f0d5c1a783e4a633064498c529b83ea4a6a9a0c6c10db94636360918ca5cb1a5c22c84a525c94cfe16e9234a67b19243258024a6770dfc1f25339a45e033a99bc4590cde126c99ac4f708e913d627a84eb0b9d48de22c8695094a48da150c2db054201f414253338d861c1c998c7510cad4cbe24d86be91b3242446c8638912707f411f47ff8ffe224a996c90711fd4cae3dc8700a653062c804532780ee04140685325830a4112991c1f5007e4a6e348929aa6431b0c378531f870e08fa98ec455005a11a298dc6c30e154c663c49096a62f0a1c378530f88ae4c3a98ac28307c94a1e943888ea62707d4348837904514c4634b8459094a120a91ec69924794c3e2588476a61b158492b530b8592089a984c2c701ad4c1e1318070a60b2374357530388724c0630c924ca5df4bbc42452ff8ac20532157c2af053e0f9297ec5bf09f115fe32d86b08af715fc2bd85ce87070abc0d58382a5f70b2c11352f988b2127423b52f780b2480297ac7150cfa195a979c67d0abe49d246bc45711ad4bc61bc92e2a5df)) (q (ReplayFast.packedGroup 6 0x4f4c3e441a78856113a0d2c69326350566332807500620a3c04991ef08cd001623b8005210e013484540058f9212f400287c90912129c84786b52149049e267925c824b129c7e540058f9212f49e180051f9d02e621983e4800b4f0c05c87c908ee12cc8438043278a12248528e031c0e42740759281212a120482181bb0a0a141c0ac810f1f3e01d49ca9049111a224409381251036206405e800505a20b3c0d281a705c10566244904301d6197c8578abf02b241247cf86ab11c222ac29184cb099e4b6c15890a6a093115402181f520912afe2d08abe89034274852865f278a012424091f91f3d4a0632f86b111be23748f29281272a01242408f9ea7b747243b053d98bd21eb29bdc3cb03694a06021870d2566410a8fcd1d7272942ee1bf8178a1370114959509391be1aaa7eac69d23ed3f2632f937a81731f2435e87c908ee02e47e44fd3876605da7e5c4b3213902e605c8fcb0f913f3694093769f9712242538fcf210e423c35ac6b526ed02e63e4847701723f268528fd300ca42ea05cc0b904c61f2424490931f923f2c02283710452197432f8fd525e63f32849c0b90f9211dc849908700ca422a849d3db27b2098c849865f00ca12249bd909b23f242529ecc04109124f629edc2630912127484a804127b31ad495940b98f9202e49e9c4a71f9d4f2e8f2903d91be1aca05cc7c90172410c1318065091212748fc903c81731f24032848927864f2c8529087278a010c05c817906de4f4c9a140b98086048c09493d30172089a9ebc43927ab18648cb40b9808607d484e900708aa197c01a86b111be02e43fd53d38e1a23749ce909ca79712cc3e453c3894e1f229dec5e709f1422e28491f70d3a422a9d1c8e50d651ad638686b4a17714248fb869d2175412603a803120911f269e587c8828f051c099539580624e52855c66908d11f263e490ab27464f0c9d993bca78709a49d993c2a7474e8c9da8fcea7a315849a653a3a7464ed485587c9277b410c9e893bd27a54e8e9da90ab0f924f5423b904301d6429484393a3211e1a2c0dd8f9f00ea20729ead3b50f92098c9e153d397a605745a253d197a6057c5da53cf8cbe246a9e6c04b04aa01ba855d0ab2797012c3e4806f04a246d49e1d3c321294f1e1e3839ca15742ac3c493c6a79319cc23a53c7a76a42549da87c9278542ae9da90870f924f0c8559094a74316fc31550af8c3a42ba855d3c508ee4e8497990ab0f92410c852865d0d5a237438692f10eea42b29e2c68b21494f0e0c39042a7830ffc0d953bf885607029dec43103814eee1968132a74b17d40d85049a74a4e52823c62d08cd4106126804b250540fe4558890a07b411c81f9041209240f432f8043121d1ad646e86b38d6a18b435953b98c26070a9dbc56711ad4ed60269210a76701348d253b184aa1a6435f53af8c3207229d6c4c701014eae7028e090b9d4ea62688466a74f19bc35f53a580222232940d28127394e86852848b21391f2602487c924224e84037826921294e8602493a100dd4e8e8528fcf210e423c34593770e1a2374357939d0cb6427417290a6a743012490887c900d64254131825101b248448478fcf214a421c345804305924d1c22190af8f0e42ba9bbc04326ed4e7e3458226a73b197c357539b8d3a12129ccc2d318954e5e46e86aca72b134492e538d8cba1ad2973c67908e94b4e35d87710efa1c7c32b47c98f924baa480c6930d7e1f9c8e347c9809211dc969825524224b9c9088fcf073e168c28490a90d3e06348038129258224042b1817904821e2c11687c9232d4d7e04b8024a5a74b4c23b8049073e09b4908908f087a4d7c9c692e7a5ce04a49608179272710c49c8c613232d4e3e3f98450a71b1e0c2288cbea6bf18743c190aea5a70124133935f270e0c3c08792d2a5eb17ac20281b4a5a7484423b9087214a4b4c34580d525ea18449738129258205e49c5c431232d4bd67cf85a325ea42749c4c4d10062197c8eb925ca70f012403553798bd606c29afc2670092484423b806b061e4b4c06a8477214a122c84e92f50b4611cc30887e70bce18aa97ac56125cf063480352d39f9e4b3628490a8a5070b7c927c69f047948ee32d86aca4071ddc22851b58d4a12128d2c69709093f468d88fd0903b010c40e51a38d164b9a858c199259940260cc91a492371a2c941490f8d164022408c19b102124261fb92d2920f07f4901490388ae42c2480c05526f123ce01d937691e31a4c9af48db807e4c2a1c1c1050705235622b92f491a707cc91d48c98f1e493a3d9c7b30b491ea63c787a8840f07cc103420583e60812105c1f3041506a60ca81a888c71154231446588aa1192463c3a1234506f60cb81bc845707d4115422383ea088a113c1f5044d08960fa8224911710d48da47bf8f221efa3e2c7910f891f063c887c08f4b1e3c3d247a78f1e1e9a3e1c7910f8520a6445882890ff235443f48b591aa234a44fc8d51169220e46a889e9027220c409489d91e6227244bc8f3112d21f6487887c8fef243c3fb489b921e226a460c91b118121b648d886c918b23c448148ab920222aa40bc909102d004648380108c73236c31c45b3918a16ca461c8c70b65230646085b290ff23242d9487d918616ca1e2c87f078921ee43e83c48fef21ec1e240118fee00429c2c64d0ddd4d2e0cc934aa707) (q (ReplayFast.packedGroup 6 0x59e9b4907f2166059c7de9183278645fc34382c51f12478c01c803f21a645b49fd917b2712453c2c1849923694fee3529214a3c742cc1628f8902ce3ef401391e286af42cc8c193c306ae45fa9a3c25706b6086a993c0270d0e03cc95ed2bd00bd42ce859936920fd42ce9e1917f058a3e24248934722f515f62be85770b9d059e9e1917f058a3e240b384890922123c8bd916d229e13c4a0784730c76158490a93ff20693bbe16e93268707132c2334167a78645fc0b390bd0cc2460c3438eef257a0e0a777d16d058a3e2401e803f20fe434c410c58321650e0e9fd82c51f12017c1628f89070603f48bd4383a2da0b147c48185243641fa0b3c16728050d5e97688e52465059e0fd93fb22da11648c193c322fe1a1c1628f8928123fbc03b8053004a04a483f803d06ae017c97688e502ce4e74357914f0cba50348c34167858a3e248b6845903f650247f7805300ee0094094907f007a4fec1ab805f101620843868123278645fc94f80d1070606e4163856b273e059c0c490d306de44bc122934e8707014c06891f7058e1a94a05435788b207ec0298077004a04ac1628f891dde3bac06c929f01a210d407d910107060d5aa04d3fb282650248805413858a3e2401d9183278645fc34382cd01ca017c40792ed10c22394180939d0d5e0a1c8a7865d25920d848c35409858a3e2401d93fb2812038c02f5409858a3e2401d93c322fe460c40592ed0e1a2394a0490d328230b4c9cf53fba30645b41628f89005a453c01590bd0d02503c8bd8029206a14247f7807700a648a40c293faa81f125c481540d8d02159c1b08479014a0872a05d39f21a550268c193c322fe1a1c15582430432196435854078ac211caa02c6810956240aa01d035058a062c7c4540189be230e44e88c2a7ff060483f53fd831e44ba9fdc12920fd4fe62b591f6a5f71a3c97d53f7a5ca4f4a9fac25f0cea4fce1ac821aa7e31a3c46d53ed86864fb290bc057242d4fbe3368466a7bf1a5c9ef53e38d1e009c06d93e2a7db19ac10553a98cda4ea2367c4c50d9d4fae1958396a7cf1a5c1b653c3a7ce4f0a9f4d12f27cf0b140c88f88a7cb1a3c01f80e727c70b4c9f0c05f251e089a9efc4a106d94f7634b86bea7a7061483f53c5893611d29e1c789225d4e66352823ca6d30b140c28f88a6cb012c03753518f1245fa9a3d21b22d94b368eb8466a13b011c081806a858b0b148bf84bd21394296017828b24cd3f2e022837126850b1616291011f96434c345916d009a129c96686ad11ba1c34852804520fe4ca62c193b4a59b197c32e914f25e6461a852c68b044e0b2c85245b38aa222c42d952b38cfe086a7e5c04b1f9648048b6528586024a14359528b8c76483a940c0a509f947e633a8218a3eb010c164868b268d47be278917aa16b1a0410d50af82ae00427e7c3fd08920f4c16042c5858a45b2703c68104310b167e790d3049a0b1408a84a300e10b161628fef22f63f3c703508b855608627e7cfcb21163f3c81a90af022a043c8bd8fbd216a44bc131817f20fe4c948a784fd216f13445e750b59f9e063481a50af80e24c1c897908b1f9e40d4133825922fe42f434592590cc223ea854c26700e142969be9182a13b4d948b6508ba11612248b69095809a01ba845cfcf206a099c131825922fe44bc85e868b0cc24964843d21d2093237c3564fcf858a3fbc8b68459009a129c035806f022a043c133824d04c609648bd8fbd22fe434c89790bd0086198401790490916453c9db8561230e49d423983430c864ca41058fcf20fd41268b6804d094e01bc131912f049a434c035830f058a3fbc9cc91832736160c0c3907ea00f01349a84e07a1a641042849182858b0424023806b1c0e453c24482c49c0f381c24e916c9f9f1c3c9594e07808e042403542c58212011c034826722fe0b147de824d21a61a2c803917b272a479446f8fce858b0424803917b058a093412c90d3217a1a2c703914f0916410a703c04722da127403542c58212011c03682c50966453a162d049217a011c084806d0912401c8bd8e072086434c34282c4a093011c084806d0912401c8bd8077055602b410c863b08da0b148a78e0721a5401e0848047200e01aa821c0370cc21abc46f91e5243a119c93384cb050e4ba2803c4a322d914d627885349f9f096485e8fcd8cc21ac2703c68b1c0e040c0368fcb894e45b2703d3891f79380e01b84690416151485a486f8d163f32281c86f06f513f627e85b70a052afe173869f23fd238e09490b725811f26173924e8abb10c41cb40738aba4da2002c005009601cc8fa8fce8a0f1cbc32b45058b3e053a153c2a709031b1c283447f86560d8a181c6a304790ae61418656847f159c23c41258c8a1bb2039c7c9024a141424093c31c12381423b865f01da001402584890606094423f90ad0d121aac46f88dd23ca206c9ca8f9f11c61a7c945823f11260b1c1c29043008206ec05e80730006497426584cf02fe429c80382b9035602ba471d2cd08ed0c0e7048e0501da012c24490950d6610f446f88e111c647944308877272a0c0c1828f9f058e0b3414390a90d3e47fc1b783a9030e063419c9043200e4b5c1c7838b03560f94365850780f20a12282c4a7097a4292240c0050096120423b80050a0a012c94193c325991416025824d090347d48474005800a) (ReplayFast.packedGroup 6 0xedc228844d021a044c215842d230e2e2467d80d5167246648bf808d1f290f162cb852923de0a641fd88c11fba1bcc1db8451089a0434089842b085a461c06a8f93078a307c62c86d723990f161e285df0f1e4d4436b8c091842130c304932ea6a3177c3c783c5098618248e68c3d18b64cbe29c88bb1141473637f8fed1f7602ec9a84f93971630a46338b3b01763e4a8bfc6ff18c93f761fd8edf8e721ec214cc29908021fc42f487b10f0211442268113063210ac8c393f69b3b1cdc3d8488191021f12460c311113310a4227485388520bba26cc5550b9d0a668f785292846136414c8c9b18fa338467183290fe650b444c885310c622dc2ce8cd71142165c66c48a18c121d2c29c856c91331c9c2ce8cd690a70fbca14834b165204d4412c5eb27810a6626c94230a521bcc8f784c3053232946438cfb06520fbc4128b390bd60ffc0da81b3020e044c09a885310c61fcc1f78cfb089e1144214842b073e319406a8b8906921bfc05d8fdd051a3fb2429c41f0f221fcc2278429085631945c48279032e21e2412c52b0a220684412859d19d515263a587c08533130c26c94230a221e3c2ef86d707ee0a64644860910a62c1c0ca808d09be2264450889d118220a448981a90f5215242ce8c7e90a7508c26c82990dae177c26185290de614442f583ff036a020c083811309be227448988c90faa113c214842b265e2d7a14cc4c30a521bcc295851105322094261885307ee1b5c2ef808d09be228441481390351214e2ce8b2e878b06540cb8ade85330fdc36b85df0f1e14442f583ff036a020c083811309be228444e888310a6244c3d488c90faa113c2288411085203541e283c3067e0a621e2d17f04f20f1414b8edf059a36728bfc3bb17451366a12842d0c221fac3e787430b4a1a6ca1185290de647bc29585110eae4b842ce91cd09b233ac36b917f222a0eec5f344d98986176c4128c79160e321c6408461032a1e3c36b86030a72230c26c48258bb60fbc41286d70e4e1ea44898915113a201c26c813f08c22c8a412c5db19a62ce4230808d027e209426d517f8a5610b430887eb0f9e169434d92e1073e1144086831906224e445fb8b4722fe1b5c7f1413f87de176c046813f0351473664d8b2918fa338466c83290c0650b466b87270a7250a48e6856ca85b0e7c228831917c150ae0639390a8530fd409c834aa84f0c6422854258fd610b42f583ff036a044c2275423972a4ab618c87f3255922a68e3936090b7216c4544825913a2092a0dc8bf12454ff64418914a7ef2bcc0e58b46a7d313242e753d3814206d29e1c2bb276709fc37653698c9a1bb28c8c427075646428f7d1ef26ab0ec49c75351969e023456f532f81aa32246188c03190e02ec37f86d71fd94a5e11682e8a3df109c086831927222d1c08991870632072c5795199817631928c3c5eb23b93e4e04686d71f2545fe05d8ba2a2f717ac0da516d80ae4842852c66d214912a625493b2a29f19cc997514d8ce219cc8a6512f809e4662170c53905c1434e85280f1251142f60958336a1574bb4472931ea0ff014455f487b8cc200ac406880b243a1c34469820b273e0fbc13c887aa06b00ac078928928193fbe30b924c90f71a2c01f939f26860ca420d82d910ae21ea7dec68b1f993e2626592cc9ddb18443e7416780a64df2071c0e302ce45b434e937d0b3247da535c12114d50b162a590aa81c70b147c480e3009e4f4a3e4c0510f910b4634586b081c70b441628f891fde00ec071914f005a45ec02f92ed11ca3bb49e1939d22fd3bb69f4936921a61a2c9a84ee982c21fea168c0e3229e0b147c4916d091e4fdc8bf40e381c64da486982c51f123fbc01d8ee91dda40d47de930f0ac245fc83f90bd00560b3ca0d805f091212448f78472859f1984015868b00762034405921d0e1a234c10588f3273e4d0c19483ef059e0b44880c87910960a5a83fc0e30d024f448b65035a06a45fc071907f276e461c32e936921a61a2c1628f891fde036c03a803b02ce15849a684730c7618f434084cb217a44044209297044d44061628f89004e205c90e80910416068419c8152a0ff4da486982c51f1240d48bf868b1fde122447f880b0e1a00ec9a192ed11ca41fc880912ea68f191c9aa507fa6d2434c34580e306e241fc35881290cb2198432e90bd230e0d842b3821d2816462c0a85101a6d2434c1628f891fde40d48bf868b11fe202c38688db268e440281ad30f01c70b147c4903501c64ff2a0ec4910d65038e0719034a2f7506c7f740e3858a3e247f780e322f514d62558534a2f71e248bf941d22024da4869868b058a3e240148fef007645ec02f9347a5da239435886590cc2197485e9347230d5086340934ca83f160c8fb517b858a3e248bd8166a83b4da486982c51f1200a47f7803b02ce03949bb884725da017c8bdc181092241fc8bd916d0d3a4852a0dc2c501c63e22701c66d1c05506630b9196a82f092410d47198e320cdaa0ac055070a224a9e8c49927a1504e02f92ed11ca4e72a06c6612149502e3408478a81301ec92253a3a5da4e8aa01c86106014af633092bca7ff0a141f253fb8d960a129b4c1670d3e45b4859c0592165478e2e79183825a150a859d1f70b32483a47dc6610d0e23ec85248ff804e00ec47f435782520d640a7416786ae059a41fc245107d)))) (q (q (ReplayFast.packedGroup 6 0x1224a7d550f83f607f40cc950f04de26dc4d4895b010e023449885271379543e0cd84b916f14b0e0ce819f0ca64b0aa86c6790956542e2778474aa0b541c7298d55095e0f7c0ce83cd033e542c01281fb03fa190c32882bb1bf6386c01786610d165414a8686af11be4874105950f122a1264725550f8ac2157c6d983471cbd5436321933d09124d347258593090954162e685bb2a09542e72795071ca635542e681990b76066c22b8e4709f613444b88991272a224445584d1091603dca84c1d10a45541e0ce819f29ae12bc33783df079a16ec0fd865105761bbca7ec77d29f9541627d86f093db0dcc4f6533d833a067c99e54d38ea2534c38f55038c8a1bd2a80c03d00bd53fe36192d30d7d53f63c187b0a9f7483c72554f983362de2a7bc07501be024aa7ac69d245553ce1c28e6ca9e34e8c47f54ef891212440b38ea4a9db1e2413554eb88ce4a1c02f54e9833e066c17380d682b3135c0ac48ed91da487c23354e7a43a217aa72c4891ac21a941b654e390c210f418254e193aa045aa66c19f03365332a6fc2cd01be0c02a67c581072d532ea65802493af275c16682c91c69275e2e685c30b7617246c182cb244927560cf819b01ad12be1e683df058217340ce85bb033e275c72b8d5529be37ec14884af0a02115c01281fd0c9626a4a678e4a895f37ec148819d033e275426984d71c9e391c22b802503fa190c23a84af095a09bc4d454df833a067c0fd94d7804a116472554d19c420b246c654c5833a067ca6b49d7a9a206740cf89d7051a0a3c6a681fb004a0a3ca6254dd87be0f546d554db833e066c06b91d3058e03649f054d9a51e017aa6bc21903f6190401249d7879a0f7c160898293ab06740cf89d513ae00924c1c19d0332067c0cd896192be00944c281cb12c1257e0cc819b1306072c4af54d58216474aa68c19d033e35b4a65802503f6383414594d0a9a71ddc3e754d1879a0f7c16089d8a99f483c24e849b04dd533608580cca997116475454c9851a276aa63c025298b11646b0421786b6085aa61c7990d92173aa60c1ff03fa0ba2a5fc5f100fe01dc2e783cf036952f60b5816f004918561b08614a977115c22d84f8a9731754a3454b584f202dca5a54b78862185c0b8924c8a1b143440288bca96b0be41dfc4230dfe466a14dc43102da070214ac29b077e0a52a59c48d1ea552c62f887ed0e6e49a2a57c5dd0e4e1ea493b91aea95b1b142645269881a1ec22bcc5790b9d2de65bc9268a9531f9c3e8546f8bee51baa4ec5f7293923261f582f7295121fe43f88c88c2b19fc10e42f18eae18543e742ed85e20f4c17654ab8baa50c446454a984f20a5a43fc4c310fd529e1168398a14708b485182eaa94b18443f394a3886e1f42a50c0a323a1527e2f486110fc618aaa4ec40d0365526e20691d109e6114aa4cc0bb0dfe0b620d8c0a30361525e44e882ea91317a4a44519d8dfe46743e2490984f20be448454958fde11323b4c7eb080217a43b487b0a92710048f3547f8c1a10943a5947ea923014411d5461a8c22442a47c4250c1a1f0a19dc33b10f1523621687e50899522e21483110891216e33d821890530b6442d850e827f0fd409f87271052245ca3854898fe2479aa43c2f5089d521609694838e36150aa12c5eb284a4c6285ec71d217952061fd844ca8ff05943e2919503794c663f5931896f32de4a3f87f303ae3342a3fcb7903a62acca138bd6a8fb0edc226547b80aa08eaa13c3bb284d51e64188858a8ef08b417547c787960f1c1e4822d05d61f1c1ca547587fe1132403c851100e06a2a39c67f0cf61ed2431c0a323bd16be1a5886310d621e444f85af0aa151c636b85df0f5151be20691e6a8db177c464546b8e4e511aa34c4c309bd519e307862aa8cb1fb476f54638cee4c82a30c8b10aa1517e11b92c48f8310643e0545d8a524fa2a2dc923116a516628a861ea8af0fcc39387a4a8ab506c2b85453875e112204cc099004951461958366a89f16fc27f544d89f6245633c934c90ff21fc48a544b888a46a43d3544988161fb42f487b0a88f0fcc43387a4a88b17ac0d9544188125102a21c53d026551062f593d2a85b182ca16543f8cf6086a3b4c42d0c2211343b487cea87b47442fb82b123cd50ee1fc85e30da21e9aa1cc20d06c922661fe8309113150de05091d0a86b130c28753698c7e4da2a19c04701ad50c648a88b50c3d50be12e806ea85b02ec0de542b885a50a63f4844ea40f481c28753db8d364f6aa11c42707621122967d2cf052522063c8874b065222029a8c427076211328f7c4011181473621a942aa3331a8497050838c12130c8e642998c4a1fcc14c4fdd8dfe1f0a14cc29907fa4f4c18b919923de14a428888c11fba113c208908319c6329c6338b8b098602ec9a8859719e54d463058165241206f2841c3fd23320354228859702ee420c0e5877526a1420e0bb8b6516ae2e1437f874b02be1dd4841535196223e54599815b0e96420a433c86706954cbe37f8ba2a39b1f0c453850ea33310b43f5844e9f271fcc7c942998fe60a628bfc14903653f76215844f021a4e4214cc59d0c4a0a627cac6ff16050f1636b8b3885330a641fd88c123de14a42cb83c51936314466b8cd90836180c1db844d085a338c37f88a10e96506c3e24f93876e11421e2c29907f623047ee83c5184e) (ReplayFast.packedGroup 6 0x11542338ead0c6219a497d8eb11c4a18541248dbb15de021409b4a6ba9ae12dca8b81f3126a3a942e6819d0b76067c01f8e251c0a48a412484fb14d51196a6b828b050e07cc49a8ea508ca00fc7128e0504925312232d4d7004e12dca8b805e826f47943fd813708c924d692d8934a6431cbc3d84abf891a2afa3bfc66f07b6172436186570efe1dcc38f531180be4a3c97d50d39c5212347104d779d8a123474a4935a62224d253dc02714f638a47108df9157f42948ed93a894f7009c01f805f101a202c90e870d25f638448528e94926b12dc0f994d707be06741e6819f1ad234b475e8e2d004e03c401f89351da629ec74692290576382c137828b14be046ca7790d30c5a536a53dc03f01e2009c268848d00be203440591e50e1a119c31688db044e547c6cc4935807e03c4013819d033e0b2c97d8843108e2184976830100be0a2c2468e0b24523a3225bc1f329ae24d425b8d691da634b401380f1157e496c716803f25f6211c976805f091229ec6cc933d1aed496e22c819d033e482a6bbd36b11fd2bde08b8a60957f07cc25b8ea4927306740cc8359029512de1ef83cd157e0aec6bb84b7079a0f7c55f82bb126a535c57b923f13ae4c841ea82ef03f606740cf8025022e24e290cc2eb13a942be33783cd0b761afc322877d0f061ec43764fa1804e00b46ae4af7879a0f7c55f82bb126a067c1ef83d50336035c17584b7247d2afea6b8fa101f624d42578fa1215e2afc33794d707be0f540cd921905d60bbc34c923f27be1afc129925b0f06474c2948b790332066ca728e05051639fc6068af703a22d2a73fc43d088639fa92dc3cd07aa112290cc93529ae496ca7089d5079a0f5490c525b93aa535c08b94f2957f535c1ef83d50a4e2afc177932124b653ce5468aad262f0bdc53f525ba9ae4c841ef83d505de0f3490cca8d13ae1a6411e8253089142be2578a490de53e8690c8d249df3496c0494abf8a4e474a524c3cd0b7653f24f9c02b004e353249ac1f3126a53d475249358ee212bc36185c307aa1ccc3c187ce8e671a4c38342e786e610fc4f941f3895e0f7c0ce83cd033e0b9c55f81f30e6648a415d8e148e6712249be8d25091e3be20f9c4af157e1b0c173848929ae0f7c0ce83cd07b617240cf94e908ae19e491482bb03e6340c6898d29051600bca0680f9106e349440c869d02ce4e6c683811b0b0253dc49984cb0cae11c437a87330e3d07ce1e683df033e067417394e924520aec55f848929ae066c24895171aca3e8423b8ea103e60a2ca068167273620cc08d8d950b0624d45248075007642bc6f24abf85ce06740cf8abf262e48a4a74d4e9091e124474454e99a52122c6905317957e0b9ca6b819f03364c5c6818d351a2634a4145940d01f220dc43094df0602341c163812101994c5e0ce819f091e1244a8b8e891aca3b1423b84570516503441b886106020b2c714920b83fa00926dfc1811b7d2afe173848929ae12bc55f920b091e4c5ca858d5ca62f38ec98b950b1d294c5e53d950d1c023634145940d29ce537a71dc5cd0b8616ec2e493ab1c763ab2905cabf29ae340c69a8d131c771a1c330908728192afe1738abf1aef546c6924abf833e067491481fb091e548c7414a7b87be0f540cf819b01ae482c1b642e7a9ae38ec55f951d05ce4c5c1738e3b1aee0f7c1ea819f0336127c53d920f0d4a0bac06b8116a62f03c4013819f033a48a40cd8ead1d064dc432f88df11ca4794976846900be151401f803d2a2638946f08dbb02e6063ca7942e79aee2afc71d94d72a3a0b9c25752018e1a23ca173c19f033a48a477c865f0d8603c4013867b29ea5454342868b0e16389416382e71b2223fc406880f23ca2184233830109964c5a77cd4f51d05385633c8e14957f35dca6b8e3b0d523be455f849f17ae48041374ef99a9a19840158d6129ea35c453d868701b21abc9b795189aef535c71d951729d23584a8e8d4d0cc200aca8c92ed11ca1abc34286891df235daa74d4e92a42067c0ce94e903f6548e22c8024aa3f0b1c4ea54e9a9ae38eca8b8abf2a3e535c71d8abf08ee53a470886872712380424c94f8a9d3535c23b8e3b2a2e2afca74880d23ca4e5470084991566059c08d4abf8d5217342e185bb0b924eac81a88fb007e00ec01e8ead1c4a36446f087c9157e0e1413a55218d5217340ce85bb033e48a427d84bf1d063a840fd819d033e134450b8024a9d3009c47f805f007e00f4a828dd329d235f2a8fc28b281a40d441b803b007a218418082c72a0a27546be551980be00f4a8c551d9ac2546e22c819d033e489aa8cd5051a91545e07f80f11ac95456013865f273a237c8f284690a8a544c0c58dba94f7474c24f94d707be0f341ea83db05de4c845348a8513ae1a948ff91b5242a16041cb8245075e0aec55282f714f54c8607280f11a8938ee69294d71c76348468185cd0b764c8469484fb09a203e40908ab6a643066c24f8b78a07b1f3c3834ef98b0247da71dcd0329ae06740cf92291a26503490e903c9c2b13bc9904d779aee385481a88fb007e00ec77c8e3b29d236a2a89c19d03320532a88c6c325213ae675a8eb90ec63ac2a85c6792a15543e32286f0aa0f05fc6eb5505833a066c2c18174a9f71a2435854d7833e0674a7d94d6a15742ac02f54fbaa0a4cf4a838d5507be0f340fd82bb2a1e)) (q (ReplayFast.packedGroup 6 0xb7c121824f11fe3834767880d0cc2479490e820b27524fb492c83391d223b946e3856702a14a3e0b0928f1f994b8e02a838504754a3e12582df85be487c754514d8f1239d27e6c5091dc10586041822111fe4a3c0b042218a2217342dd84ff092212347548ecf1d2219cc9e2416180ea038401d8e310a123b840b08ded004e14442e685bb010613fc1ea83db11fe203440592ed23ca487400888e505923aa472b869d04424d0c97186911d9e038c3b98e7507263f34706825b229e2edc2688e909f9b14442e685bb010613fc9d493ed1d2245349e242218a2217342dd808309fe0dc411083791cea038c3b98ecf272a3a44a578fcd1c1952be24c92208c6f124475492e51d9d05862848ee11d52015c34e941e802307d440d870d044e088c05e863702c20042a09d33d241d4e661648a8693ab014c4ea503fa07e119a9acc19f0336014406b52ffa9d2504c74452c394ae072c52043f98bc60fe43d34df382ca1d2c6f9529d809a36425a2cb9b01762d1293fd0891b21262e0e5898aa43f01649cc52198a1235c2844c5091d5935760ce819925fd291e0cd8a4707be0f541778a610176361c4eb80591b213536a0694e70601340e94e800c93cf345468c83df07aa34d417582cb1879261e165935925f5260e337801700320f6c2e4869329fd04de04281371a0e014c6924137810a349402b8d0f1a32016468a82c907aa02c41ef82e9026d07ce34e931a826f02c4043819b022e06ec5254087810a021c6aa80ef01ba34640238d86810f03ec07a80e91a06011c6a2408583e6021425c84af010a07cc04394d707be0f340cc83d5033604dc4c182bb041e1b8c0fd824704ba4cf4961865713ce11244c349e7895e021c1e683df13060aec99e820f03f64b0c09b86e30cae11646a694d6930704dc257808503e6021ca6b819d033e260c0fd867b048e0874012845913ce353607a8d6093cf4cf41ef819907aa066c8c9898795de042c29482e92636275c4f3896503a2261a577c199033624ac49781cf127d260ea6b8983267a483c49b44b7806e19b425b90a4937b1124a794137833a067c09b89a98c82190c0124137895e021404383df033a0f340cf89a9004a193c4de8261026d26f60cf819d1352009432784af0de226f40cf819d13520094257808503e6021ca6b83df079a0a1c15d824715de11647524aef88b20f7c1ea8aef05d653347128d911d5a4ddc93f94de95df4cf41ef83d529aa0ba498d49bd833e0674a6389a9895e0f7c1e681fb0ca204da043c1f3010a535c1ef83cd15de07ec15d89a9010e0a2ca6a81fd1aa20f54a608d45059226ba043c19912b6192c0fd8d4d011a021c4de89310a4e483c7024aef833e06744e4802494d712e403749e58fde113a25bd1db08cd086e2458e8283e7173404284b70b7607f49b584fb03e60f341ef82470576279425741f3896e07f40ce819f2a463a8425b81fd26d612bc0ce819f14d619ec10d933d004a224c22c919115de07cc22c8e8295df17342dd84fb0332066c4b88991039e2802535c4b70b9a16ec0fe936b09f612bc1ef83cd057627960ce819f004a190432786f092c735a41458e0a92672bbc6ae48178d324e9a35ec13d295d12de25b920b096e474c25b83cd07be29ac15d808529ae1af440b89371265205e24e81668d7b12dca6b80850d7a29ac1e683df057617342dd84fb102e06740cf8983126e059c92d802492bf06640cd9218926f17342e185bb0b92358414593aa9267257c9b544b7879a0f7c53582bb0d7a0214a6b84af07aa0ba449b896313ae06944cd802f05162734a0688371076206490f84b7272a534225bc0f90cf24dac49984b700ce11d426594f71b224cf484449cd9b320b24716499b9bf20b246c04963a9ae24dc1ea83df05d20f3453582bb010a06644cd864b139a258c145808d1c0a2794844926c93371af42e6819d0b76067c4cd936b833a067c22b8024926f0f541ef82e90d7a0214a6b8d611aa2351407682c9126d4c263f087b0926f11640ce819f267a009490789af00ce24da92dc1990336019c90cc95b03962602905c3df07aa4862577c28b1c0129ae35e85cd033a16ec0cf81fb2452266e27d8817004925864bb81cb133524d60e5896a902f11640cc819b1ac23a0c26889710396264235ec19d033e3a8422c92271aca535c1ef819d079a06640cf819b057611dc1458960896f06740cf89a91356009209bc2bb0de1021625b89351d42021449a81371d0607ce2688d60826f021426581f3126a3a9425783df033a0f341ea819f0336115c91482bb26ae3ab42848d9101ae482c1754085810a24d469240958cde1af2042c4af29ae07cc25b89351d4a19bc2e683df033a0f342e185bb0b92067ca8b8085091a3584741930f245236ec15d93ab0516025409b8ead0d7b1b0c102ca490ddd04de0cf819b29be0c049848d90812b009c42f8817243a025409c8204810b24d46b094d7126a009c09b8abf1d06021409b8457079a0f7c10182bb29ae12dca8b819d033e00940908932826f24d42e685c30b7617249d584b703e624d475285cd033a16ec0cf922909f604dc0cf819d03f618c64df802488cb1e24736413783f606740cf80250d7a285a042c46510161c3440694d70516009c25b84af03e624d47528a6b23ca0a2c14385cd033a06642dd819f1c0a48a427d8e8326ae) (q (ReplayFast.packedGroup 6 0x386c6a889331c41125e24b950a91ab021401c88d51cb63b4c7088d711d2a24ce247903491ab27cc94980850072021c31b884725da017c46a82d3171a1a3c499848f12c51a3e729848f1c8d18de34792fb044e0b4c6c3447b87aa021402983df00b20ba402b803900b6033c57b827308f607cc49c86371cb6391c70d8d871ca6355424793e28c6f18dc6b28da31b32360c9e78d8c9acb35b440592ed0e1a239454488f327e23b4a544ce2d1c6a4dc47104939892e13ba31bc0cf091213bc31b848f1bba24e40c08db891ab36642478d8c88f7016c042805915ee09cc1ea805307be0ba402b80870236235423d848900b6033c31b849129d2379448a85611b7d18de6f489390302370a23dc05300ae016401c847b1ad237a46cc8e2d139a18da23dc03900b2015c02980110336369c4eb8a4b150a11ec5448d6502ba35f26b2cd6d0a12202c9008e34802336546f28d651c5235b40138075059200426d3c017019e1b0c33d80190d3a195c029805700b200e46f68d831afa3514345802700be202c976870d11ca4bc43578da90cba1c546d34ded80ae01640cd8d6d101a202c8f2870d26ee35449ca8e2109322de26b6c8ff1ad92356042805300b2015c00b80cf1c36361c7298d551bae393c345802709224f9447f8e5b101a202c97686c30d3a479438688e5272a4bc47238e6311aa4c7c72f4af7810a014c043805b15ee394c706811b1bda291a706cd55010a014c6c380591c3600e40678e0d27c637b472d4e0d8912123c2778e4695ef02141ea805307be0164174808700b637b44eb8af689df13bc9104ded87aa021402983df00b20ba40f980ce9b8f0eb40bb4d9f8a1234d23b2c7810ec91ffe3ff935c9adb06146a44d318cf60adc10c41cd8332066c0e6898d03ca25620e6c1cd03b225aa680c4f3254526664ba81cd133126a633793dc8ecb1e1c3d84631829a0daa2b3c19d033e26a2257c19d033e193c328802484431a6c38540dd855a216a067cea901ba033c24f8ec081bb18c406e8fcd1b3d037631880dd1bda015c75440dd8ace3a440678ec101ba08840dd80cf1d82159c74884af1ada06640cd8a35034635746e342218c621d94030822081bb036425780dd1ad91d960cd81bb168d18de01388ff00ea0046008880a8acf066c5bc86310ace34c42478ecf1d52015c6f681892299159e2b38631a8263aa2257c4f125450b7e08a807082a3044403640cf9d5212bc067849d009a504a067c0cf095e115c16f8d9f02a2383468081931a6200ac073803b1d521dcc71886371cea18c402f880d10160b3c90e870d1d9e4fb494d8ee50eca3baa31bcd310c6e12443c48ece8c6f12bc22b80cf1d521dcc7188d310c6e0b7c6cf803b01ce0544706802b1a02064c02f93e5059e3b84767869d04ca453a31bc2df02a2033c6b6851107be0f3415e811f0c6d1dce0ce819f03fa016401244af82a2383474885110b76173427c82df1b3e033c6b68199033e12bc06c87731a62123401d849b157f0a1c057477387be0f340cc819f021e0af405744af8a2216ec2e684f9019e4a8c6b6449b8cda00dc944926685bf033c6b685110b9a16ec16f8e57020a3aa424d84f92545126e0678d6d08ae0b7c72b81050c6e06740cf819b00a603340128307138d0b7e0a880cf1ada14442e683df033a0f340cc85bb033e0bd415e82df0c6e040c6988ea900a602bc01284f903fa38c4257803f02a2383401580cf1ada0f7c1e682f5057a18dc06c819b16f2017c24d92ed1d9e23947de46378332067c05442df833216ec0cf94bb015d05460ce819f03f6532c0a88ea8844306146984151807205441108e31019e35b428885cd033216ec0cf804d00a6015c6988d9f1bda039c16f8e9109f200b405782ab1cae0b24437805f1d9e202c386822704461a441b88eeb0ee639d216fc05700a6367c0268d31007205441108e31019e35b428883df07aa18dc16f82ab1cae0ba41648499173518de6cf80e71bda05441108e310c6e3b3c0c48e7504ae395c16488f31086211c43092ed0602017c143802925920d646e346379bda367c71883df07aa0f6c24d825b04be395c1748e7507260b241b88c3482a30544318cd31095f124424686371d9e3a446f6930f095d05460a88567809a3aa2110c22102a112be0c08dc685bf17340cc85bb033e02bc70384f882a307ec0ce819f2995033e04181511b3e033c25785671c61033e16f80cf1a6214442e685bb010613fc244848d24423a42257c2df03f605446cf85110b9a16ec04184ff033a067c55f8ecf1f9a12bc914825b1d2213443184fcd80a63aa255fc0cf1a6203cc013803f00be20348f282df0a2217342dd808309fe4e547488947a44221ee2cf940a85bf033c698802701e6054468081931c1a0b7c76784910cc2251c718803f264e017c81a887a928f05446cf80830acf014425782dd26b10b7e70682df1d22159c33985110b9a16ec04184ff091211d22b3c19b09622de216fc0cf1a62009c07981511b3e123455f93a91cae225499f88131c62058601f805e819f05446cf8083033e066c02380cf095d054628885cd0b76020c27f819d033e03840a88d310a123b8475484590d3a01340b0920f1d221344012925b128d0586026936b093a190c23a4151810605840a880850443016475441519f9a4a3c73a8161004e020c0ce81990442) (ReplayFast.packedGroup 6 0x2afa24bce1b07aa0f6c91b92e5094a398c1ce8dd706f227d223dc66f091a393c2798a490dd9117e0c9819b094a2de21c1c3cd0b761c1c167cd030f55064e02d80cf08f6064c24482e50d1e0b3c248848f29d235947418459019e06640cf87731a0202bc7108107050e0adc3458d8d1c02236c015870f11a50b3e0c9847b019e1224172868f00b60f7c0cc83d5033e066c746848d1d4a3af422c84f30ee634040578107056e0ba44e6826f15ca072c59f419383263a940c984971c5a00fc23d8e53059e3a3401680cf0332067c277805308be0e0c6cc805f1c16203440582b723ca1c34057930b0d6b132c82344ef88b2064c0ce819f09de489c70544ef88f6125c0c98e2d1ca600fc1c14497832622ac7524383859e3a34336802d019e06640cf845f00be126c406828723ca0e0c057445f81b203fc6808ebc859f033c0cc819f08ae19e427b8479015e4a8c14382b71c160b3c71687731d490b3e01580d9007e017c406921d24ce19ac2af8ed6832711ec02d80cf0332067c27784590d6a064c016802b00521dcc6b28835015e125c15b88ca83271ad4277847b019e117c0c982cf11562a22167c4ef08b21dcc23d84ef0d6a117c0c980cf033a067c1679229092e11dc7628e4f1c5219844af42cf9c42256c01f8e471b1a0394167805e892f19e4a0742cf9c8e275c4c04193819e359404181930332067c01c805900a602bc95188f3056e036424b8e0100be33f471082cf1b19117e35a84ef08f6033c1ef819907aa067c22f88d5107600e402982e911e613cc0f98d01015e036414382b700be126c6fd899b130123ce72788f31c5120ee46a86b509de11ec067883b15132bdc714803f15112bde1ef83d503e62bdc1744a898d162a22479cd9501ca53644794a89819e0f7c1ea81f329b60ba241dc8d50cbe117c35a84ef08b211ec41d8e1b1c9e00fc06784f3033a06640cf8d01004a02bc06c81fb050e126c6fd483b92b6275c41d803b130227ce072805e9303202c976870d11ca4e7c544483b9b0620ec4afc03f1235256e02d80b123a620ec06c81070d0e38a401f92fe91ab13bc455c4590ee520ee2e685c30b7617249128af71d891ad635a84ef08b211ec067819d033e1dcc41d84cb09ee256c45588d500be203440591e50e1a35b492e8e011c4207ec479802500a6354246ac19d033e00e401f802503f637e2455c47b0d6a20ec4ad80cf09ee132c27784590ee6016c101826f11aa22aa4adc0cf0332067c06c80ff015235a48ed8d6c915722ac02f48d5819e13dc265880d25da4794472925d1f7a3882455c19d0332067c0cd8039007e0094710895b1302497444888ab2a1120ee27784590ee61ad423d805b019e06740cc819f015e4a8c14382b701b209bc46a88d310764bb402f803912be009246ad2a301b2033c0cf8199015e0adc22c87731bf637e401f868b00be202c976870d11ca23cc9cf939d11a91ad6277845908f6016c0678199033e00b4015802913e61dcc07f883509ee02bc14382b71bf21ad494288d59aa20b1c4ea48359c0236e433d8d31056e08741ac827289df11ec02d80cf033613bc7258835005a00ac0148d550a2223540cc819f015e0adc7008dad0cf2158423c4d5580b6033c0cc819f1aca02bc15b8da3119520d602d80cf0332067c6b8883501b202ac68080a91b4e0a1c15b88951aaa232a41acd711069369e26589631ac9368ea868e00906b033c0cc819f1d4213cc6808107015e364414382b70076381402f883511a535c607f8d71101a017c01f803b007a36447128de120fe0e146c3c1911cd935c690e8d87019e17340cc85c30b7617240cf84f7015e0a1c15b8d709b0f144402d819b097e2de26b8c8d3275535b626584f309ee393c92e8e469ad3033c14382b711a637ea4f9c199033e27ca6aac80111a513be23d84ef1c96036407f80cf1a023a82277c47b033a06640cd84ef03fa355475686871ad24dc432f88df11ca4794976846900be151401c803d1bc205cc1c28e6d031e495c6dd4d69819e06740cf8e8308ae009449980392579359627984f71d113556067802d005624ce2e681990b8616ec2e4819f275624cc7414d518332067c6c689331b012bde08391d289df13bc72549f3805a00ac7238dfb126713dc47fc2b7015d13be712847b09de3ab246acb7909ee12fa277c03f019e06640cf891b130e197c14380af09ee3a0a23dc08508f623fc0288e25010a23fc02888d5019e11ec277893313e6009c6b049f3810a00e4043805f10161c349cf8ead0596392a499c0850072021c7298d691c5a3b4c013931091ab11ec067893309df23542778ea4926723fc06786c3010a013c028847b0072021c7528d611c4a3784013805f10161c349cf92f1058e088475a48ff88f624cc47f8ea48f57170c1ea83db0b921c7c3d587ce91ff36447258d61019e13bc47f880b0e1a4ddc712880f10c219ec042808713e62bda277c49109de3a8257bcd611b22033c8448ea129e213be244848f09de3a0a4f9c6c30d3e1c2c163822f04320a1c18049638cbe119a499c47b010a00e404380cf13e6235402f880d243a3a94725893711a6381246ad2931c963a946b08491091e3a847418e151c7511ee043808500b60164029847b04de235408d8a7091ab016c042805908f609bc1ea805307be0ba401c80cf03e6125c46a8e2d1bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x34940ab8063019e066c05e8193010a0b945bc821b1d41064e05e815700c6033c1ef83cd07aa0f6c0cd804b008e0ba47258e251d4236449bb82c901da210c0c9886104360c0433c92f324ea0b9414389370ac2086410e825d06cd064e5a2806114a62a1205ec157019e0e0c05e80850326392c024804b1c4a35846f080878d16021a0c9c0472539055e0c98ea4810f01d40dd881c80c7064c16784b309723a9403181f3010d046e0cc819f0235021e0678199033e021c08dc2b70151021e042808702ad018e08d8085010e018c0abc06514e1046e24480cf07be06642e183d50b92067c0f980a901560a1c26586e3040a046c02580470092055c17482210b1a001433082531d05046e0cc819f0156132c0548287033a4cf408d802508ca197c129895123a6117a232c95123a6119208dd1d30235094e01b84ae840b37ec72380370d1d046e0fe94dd023507ce0338063033a067c4e489c70049064e0088193097a34920c9c0cf0cde00441e683d507b6064c34c923f0d7e1df412a82530f060d9468c8d391a26350468e844b068610fc63a4193819e170c1ea81930d861a4c3b887832079064e06783df0b860f541ed85c905d6392c0c982cf008e01244eb847b040a125c03093a70d2a1e243e983950b1a07ca24bc08707be0f3453b8a6104c20aea102c087079a0f54143820500c209a44de42058cde081223dc0cf0cde064c1678199033e11ec14380a900c208169d38645040911ee06781931c960b3c1c1804713ae0f7c1ea82eb02ae018485780a51719055e1ef83d505d6055a232ce8901da363222fc47701da36021c1c1111a010b3e0088d24832700443c1819283e7066c59f8ba5173e37cc5cb41939c96482c1ef83d505d606741e6819f1a4a275c227819304d239fc4ef89e10049064e0ce819f135e26c401241578336034c08dd27f1d41004600881930322119205ec0d91a02021a008c19308f611643b98011010a014c06783d507be0ba408d89d7010e016c1e683d50f061e2422581171cfe2a0a008c0110912033c17284590ee6064c23d805b07be06741ea819f017a4f7c029816721a635dc01282eb059607eca7689ae817b033c22c877303260f7c1ea82e9023600442448193242e004424480cf05ca02f46bb8157091a14246c64157830a379205ec0110912033c22c877303261a5c337805b0332067c27984970d7d004623d80cf03260f7c1ea8011017a11643b984a127be0ba40f989d7189502f606781930022232c256847b0cde3a0c1c18085010e006400b803900be203440591e50e1a02f40288e2525f63ab436186930e0e195c38582cf058e1bb435a8226817b170c2dd85cd0b92033c0c98011095a3a0c1c18d6108f6232c04380850072017c406921d214a4eac405881b0e1a11541ef83d51b2220ec03a8ead05de18dc1668e25017a092402a89ad1bc2055c3fd4383819e06640cf84f31a02041c05780d91b220adc01d84ef1c09004623d8193019e06741e6819f0336004422f8ea101fe12c40fe88ab1c0a00ac1c18ead0e2a3a0c2778039007600f40128d911bc24a7c06b923d291639b421e8a0e8e2b07f4067819d0332067c22b84f7004a02bc01c8051050e017c6c8880f059a500a1c1c45f019e064c00884b11156381434c81fd08f619bc36187151d06115c27b865707061bb238acea101fe13bc01e8de1247a361a258c47b08be3a8407f8011019e064c33783cd03320f540cf8e25007e12c40fd82031a620adc499825f015e00b473684cb00be203440591e50e1a119c97d929b0cd23ab475a8eb11d721b0c34987150ec610fc32b844b141d12c622f8e25007e11ec75080ff0022033c70284ef1d0612c417244ef8056017c40691e50332067c24d84ef27dd046e34b931a802311ec06781930cde0214043801900221eac3bf877300a64f1408d929326ae29ec90c8d448eff11ec042808700221eac01c80170032033c0c9866f1ac2009c02f880b0e1a1dfc0288e2525f63ab4361869311a91dfe41d927e823711ec042808700221eac01c8019019e064c337805b07be0f5434b877300ae014c9e282e902363e8402f880d0efe20d46a481891ab120d61ed83d50726066c41a8e211ba6360c22a84d100ea251452a8ee9153920d646d81891bba20d46be477f810a005c00c8087019e097c3bf8a4691b739a46c5883589a24e62008c03900323a843b9805700a600423d5c085002e0064043847b019e064c337805b07be0f5447988350d2e1dcc02982e902362a144eb86c30e121eac32b4835810a00e4043847b0326033c6b08835004e017c405870d11b523ce93684b18962064a46dc0391d5a4bec712805124fd235638386ed059e195a465c02b005a06640cf84ad1f42380427988fe9157092469843838d261b0c329865507050b3e36183cd0b760b3a41dc6930d860f7c1ea8dab010a005c337869300321b0c32b83db0b9220ec38f87310e5e505c94986ee9077005c337869300324cca41ac017003219bc36186930cae1c1c3d5c5c307aa0f6c2e494d28d1f033c0cc819f015602a42658287056e37ec33684af88ce476c933447b88f6392a256c4ad2a1511ee22f848908f6015c6eb81930d2e06740cc81811b6605342c992e0892f02bc3c482b704d511ee22c87730326033c0ce819f010a009425793371c8e11ec24b44ef8996) (ReplayFast.packedGroup 6 0x396e34b86568e6f1cdc3d64d359a6a0b62171c2e30d1d36463f487ce85c70f6438a42d785c6364210fc395043e0b5a72bc41f0e964abc2a44e538cea0afa577c69915dd1cb62038ede86bb101c1ae844c8e53101c1db94948c5f1cb431787288327064c1b54a478e06291a727c2ef05d6014494f473f880e1cfc2f787b49c971b5c66d4e478502027c9d64e3b8b3e14ca71ac16d28bd38c633b86ee9c5b437484682911f45382e1b18e0b0431275633d86ee8e771d2c3e2473186561cec39889d49c531e6498a4e258c8a1bba710c16d02d20092449c89300aa0ba2197c797065d224e17782e90d3e224a6cac5f3080e1ce4984435d86ba1fea6c8c07d27f5036e6c88d9501b6039c7d34ddd8bee0664a378ddd0d86494a70dc7390fc21fea70ac9d7033217d437b8b45137938463028e0d8e96152429c815f28a9382e1b1867f06cd381621883949c07015c0bc4829884602dc37f86090a2e130c41449e186562782441c7430f152146304919c8b6309b413a804b23fd120624083e489bf0a5c88088510b62220c26f45ab884621542d54e01809e05ca6fdc7e91ae1362e2168d8a9bf3180c45188b71be7143c2d685709bdb10ac8cb4de98bda13e2696c09d056234b4012435d86ba52726f2c8eb11c13786023804b05d137763c9863724a6186434d8d6094f729ec5e34dd78c92193c3834dd3804605326e1c42b089936fe34f87089b73185c0b781c89b570f442264da98e96057c79f4da786560e4a6d1d24d009e465a6cfc90b123215226ccd2b9038136567898f8f01e63f6a6c8cf131e1203847a541498be205226c6c0472571362e3f4844c86a30d441f24d8786561d641ca4d83809205e26c0c313232535f618984509aef4654a474d718eb218da3a4c43523551d1e3a387490ff24c12483c6190872241a6b6c32d02520d8a6b4c32d06c9359639d821106d135868d8800c9ab30f4c1614d558c123f726a8c22d072935261008ba49a8b05541cb4d418b6a513a69ec79904fe0f922d5c5ab05ad34e6023806c973f029c5cf4d35887202c49ea4d078196341a4fad46d27fa27d2696c26d009609d2694d19700ee2a22692c0550479348603e8a8888d717b423549f58bbe1b5c4fa4d1da97a493268cc4c71511241e483805127a9345631d93489a270f641e583df0571343e1ec83cb06c9341e06480249a0749348d981788fff1ffc01a4d01945628a432b4cfd8eda29225d2c32d00492e7e2fa81b6906b17d420288350366125c37b8b458286009257bc0ad03690ae68df82b907c92afe20a8abe95df01444494ae5a56e06d255fc41318750cbe19783e4953b01544834a89a49a465c02780d09507006c0bc4a7b85f62e8253bc04b047511ae23584f894a718dc1109252869b0d341f24a498c3210e43e94a478e0a195a3b9c5f10ee527d6045851728d11b3e13f86ce93cf02c48cb49e188620f92464c84f1191275e20288348293100c0a480a7036d275632b89cd04720e52391c72311b127363a9875b0cad1576195855c937b10140d949b189764ec24d7c68b0afd26b60cc94be9337122c9c4486f891621ba35ac42b0d69260e343857e83e7074c0f949818cba53ea0e6c66b0399257e17d93168d7b0fcc35e495b8a2a52e24a2c6092969056606f8158926f102ca1e4933807e504247fc12f217523ce021930a8a93107c2a445cd880e173246dc0511ddd235601b93ee902f093c40b48cb80ae541210bc67f042d22ae2ee9456858b1004a464035806a0b12445c0492581210e1fb9470907710249e948358be245fa40ec459258d206e2159390892f066c44543838cf6125a1a9c353070508fe33e823e901f1004a4447fb8bee49a23dfc26123f112d625a93c88f5701648da477f885a492c84887ce8ee706cc0da807723f51c5611692c48a9318142a447018c2210cc3e745ab92321f0c3df85ab06ef0ddc43c46b5862e113a347c42f252d18de30c84390f9d173639c87ae8acb465c5bc450d8aca2452277c5f5036912c63758452895f1d5499844ad88724eba252c04b049a01b2250c25901b9125e15b821c88f71b0438044658482493222fc6030a7214342b7438382561c62167c03f273d094e8f2921d1c05086e024922c840b1a7438341f38396075c52041cd868e082a0c9c25706cd055e7a28226826f0dc4114411b809e035a05ec1bb167d0256336825280c7073457740118022018c02684a72825021605286ec8023018c22c8011010a1dcc24c8d21094a34b468c84891a2a1a2c437939d1a0e2374029870d012a1a744ea91f7058e160c11380451a1d0256029920a810b004409b8063019e0f541ed80851a5a4b9468780bd1a2622ac69882b704be345404a8d1d07260dc44f340bd80c600440428d2d27ce00440678063010a34b405e8d291a3204dc683811b012a367a08dd2e51a1e010406782e51a4200dc3368459050e499c3b988331a2a1c3498592fb0d2234d469e8983246d02f69728d0f1a3204dc1e683d507b6066c9ef84f3149242bc3be8d070f061e2437994391a7206ec2278d1d1cfe0d0c5ae4085810a53e40088137019e0b946908d1900c611640cc819f29d213cc0838d070ee602bc68a8287056e4ddc6898841006e48744694085a9f2004409b80cf05ca018c0428d2d1a0253a2042c13708b219bc34b8773023653b435f40638022)) (q (ReplayFast.packedGroup 6 0x30d432b86590cf619fc7688ed90e263e3c76a93f927f70b1c38853f99c5e0dcc348804d044a211446293f90e9d3e3e16586c11f1d30d6717837307c20f5c34e82eb1daa0b2c2538c34a7e311647178e730f320f842e5879707c617041eb85b907ba07ec340849d1e7e195c76d83950d3a0dcc1758ed5059630d29c6c4590f321e5c0fd938d0cae1a1434e939d24663a5a9c6c67b0cfe4fbc345938d1c714fbe2bf931f1dcd4f9e3458e26a7c7364c38693771c4d40fe32f865d1d31148e2678665207e148a993c401264d4f7631f8542a7ab03a48fa53d380860b240ab53cf8096091c03653c9a9ce0c129e2c1c316f14ec692285cea75f2b2436b8ab6a75b0ffc0d741578d16055a8e0c435249a47048cb53a9a49a2de29cfc4070bd251926c8c42d1b214e66309842b24994e26016866508d1054625c81509a4b0aac12182190c763492959c35b25654dae1ed83d507254d8e06c852ea0770d041a1903aa6bb028c27e535b808e01aa9acc02726c54d5e1558e0691db135c01888ed26b5448e23b912326a70d1c80853498872493299fc31108a14cf62269351085a1d8299bc01502994cae9958bd6a6670fec947844ca657017453847af88021eba346c68d265534762158d1ca6631fb43fd53278fe21ec272bc3291cad4c8620087f1089d4c5e3f79492a52f1ce494b4fbd8fde3ef298ac4370f994c4634b92e0a61722ac3939460a20310940de50f1a1e2123c8734d87875a361a37bc1990ded1b9e20586e69d2b107488044a5821e12926e1c3ff1b8535562118d54839b00cc0e646b587fa1ad219ac3351d294c261ef80110da20f341604881883e2202471c04f11c54b4e35c92d2a60b075c0f18958a5ff160c95752c783ae26325a4c365276e0d8a3d2c3f70f4918062ff860116914af61e38396a573004c0574de98ac237a2787c55f06cd039602a92c081bf036c07280df01da3c3a782c0ff01f23c12957c05709094a8e00980a8a35f1a9432b44f789ee46ba94ec7a7121a10644438444a53318ec2425297880e1ed2949c3d1232d4a3e1e883c706c94a2601f91a2a4ff006c0565273825a053291bc1fb246d49b62fb87b4a4d3175c2ea8be2a4c30fec94c453d80fa0f920f9c61b03e5051e29e814693c3066c4f0525b829a0da291ecb45036548de0ff82bca44f17542e98caaa433175c2e98a26a41719ec37a52018da200428edc28d05163eda8e9c5ff2955473e339934c963f2c7c65a8089156107ce0f9861b124a078c51a4f4b9e163d1c07c8f549e133d2c93080f702023c228e2c4051a920d9c1b281fb16890cb60fd81fd04e1051e19681468ab718eca8144d98ab6136256bc1d703de078c56b51b58cf211c28d7c67908f146ae1e883c706d52cfe59f8b4286ab135c609434d86aa0d3205cc795065602e251cc61b03de1ff40f18a389b4f191c2a14b8d809e01446d34a5f94be2e328d4c5d70baa32ca8cec40503322e968df8ba507c945fe026811e971b2e648bf8b8e94bf2e3452f44ef814613ba8cac991130a51b44d1517f85f2299a8a7c61b2552075c0f78a50967f2cfc17b8b3c94c30e945324a5f94be29825c6c2fd05f62e32541c0131505297e17b8a5ea29b17c441d51018c0e05940de47378bde1cda869c3c70f9d0e360cd838d039143163fd946328dd42eea1f82c0855f0abc0d350afa38a1e9a848c3291ddd397e1ff8e5e9c03013c0ba438d871a0f92066c0cd1c0142265dc8baf07422f1a6b2c3b91ac9377621c81990f2a10348df8ddc8e3b10e46b882f102f10e361c6871c855f18dc1ff8dc30872186492683891b464f5c92981990f2a1c741f282d7055e06bc178922c9e97498478780f51e95420684080f701fa3c2a840cfab01de3d52066c01b002a033219bc33707c91b9e37387350f5d1c76097871d066d143e30480b70a1d41fe06881c0911322242a44ed39da607ac65f5047a35249c281ec3b52901347630b8d1ca06b1bfc7484ed397e240d41ff8ed3256940d60ef8b36973f10245cf4fdd926e069a39dc41f0e753f360c190809b3b109c6ce4e698802109c7344fbd88020f0a7d0c2d321890d2e1f4834a8e2b0cc438a4f8f83ea4db41124f7d87da1e9a433c4cf19951ea643387a89e8b05ec0354f3f8d4249ca68cc5bf1a313c4e09e91ae9ddf09e41f787f6834f0ffc0d34eeb897201aa287c6ff0a1d1ea61f987a89dd318ec33d85b08e2b0ecc38a4ee5905a21941a54ee187460d2a76fc01b029d3b5e06a86a6909b053ca4e4481a8de1fec2068793033210ac6e191d1293a113c1d78353061a0c4c240433f884e0ebc2264293909a1fdc19f82928e13473c36187089da710ac767c3bb0899392e67a8e4b184512c620584b09d8b102c9904ec188160f9275ec1310b9d088626282209d730aec3618eb58cf61bb238cc7191d63006c00a80d09d5b1d643e94ea9898a173a1bdc3a306f53a9619983949d430c1c116842f23953a562a0871e9d23107c39d874b02be4aba746cfe921fa03947be4e89a6a609aa741c7270bba04f4a23434987460d2273fc42728a51cee302873a9ceb379436e4e6d83f607f41364e698fde36761d8844a878717bc6ce421f87860c9c10f450f8986145c2874e6399ee1bfc62f47098c761c2272bc15f1cad1b961d983948a0f122429944538be6114c3d886df0dca141a72fc3af0895) (q (ReplayFast.packedGroup 6 0x312e08292b6928f04cc693868b0f2e1e544a388dd0e1a4a6c9a18d3f06de505a4a3c65f0d161ab236cc191045118563cc85cb07c617042dc8e9b1d0e116479f4361804e00a46a34193a7e21a14340845702661aa413982290f32172c1f185c107ae16e43ca83dd03f6064c68b8d271e7e1a741ca8d3f1a6e0dcc4ea8ca71a6648ec46e870d0dfe08920c9c1330d5209cc1b0819313aa3aaa0c9c361045204cc3548273079e0f745b884992842157c0c992c9055a18521b0c25b06c2196c11493f10d0a389c61a8eb71896237c47493f10d363abc36087670eda3acc75d879d0db2132c4a34c4ba7e21a1491d4c35a5de4c8a30ac18f1b9108a612d82291cd639bc1b0c0570b0612649084229845239ba173c2cb189508a63cc879703f611641148e730cea396a114ce1f03f6096c0998d1f007e08a473e8691091e4e74247802d007e2394976805f01fa486c738422988b21e642e5879707c617042dc879526ce162c3508f3f09121d8432c86bb06de08a4739425b8f2e0f5c3ca83dd07260d8412d8e7d1f1e39ba12dc13306c2347c70f8ddb05ce096c73983cf07ba4bc438688dd186a1854244848f1cd639bc5b892c91e1e508230ac9811cf618540c08db6986b0b9c12d83611ce6387c6ed92f10e1a237434582ad247639da619c4d708cd0d86173825b06c230cc61a9397831237aa61ac2e706c230cc61a89d50d1230cc991870d11ba48ec8fec1891bdd47d67158e231c4e24e47194fcb807e243a4eac7990f262752102c7990f2a0812619c25b026634bc68b8d1125e21c3446e80450d1604cc8d186ad0912197c32e8d231a76157ca1049d5855a27521b0c2e704b60f741eb839302661e5c3ca836118663e3c69f4c338f2e1e546198e3d1f1f1a847c74c33826e1a846194137807e11643cc87970f2a07ec9f886570cb23f2c8fa8f8f026e37d28fac7970f2a47d27e5c7970f2a3f2c8facf8f1db53f2e3cb8795091e3a6c7c7c5810ec1322e2478e86986b06246ea4c33831237d21b0c1331bc6062469342e7826609cc35c81fb07ba0f5c1c9813304e619d43b887990f2e0f3c32b84590f06112c7138eb71cde39341738eba844f0dcc1bc8dda84470dc46fa4133848e09741118227186604cc244839b06c12b5e81f86ac826730cc113822309120974123813306c34f9c56b8e6f1c4e378c743836121352b7631484490fe92b5ea1085611cde378c0c18dbc826730cc11382230912097412c83cf0b820f5c2dc813308924934645848b186a1a0497c8b710366013456b92110b1e2b72645cde7030e39c261acddf030e39aa5b8c68127a104ce0268223091204cc03543618e1a197c9cb4133809a11641ee83d704ba30cc111848904b209841f085cb079e16e43c987950b8e07ec0858111089206d4040802502664ed42c9859702a60d843fa878a96372b5c56ecadd03aa072c58d4add96e2078456e4c3384461224a098259048e09741118227091230cc64594210b0a158461a4c8b809212241eb83dd1afe4e1c2c28c8b072a47f4737818d1b7930ce24483d707ba30cc1ca821b270e05dc61a8c8b1aff3a8c2458e86991717041eb810b232d30d697983cf07ba0d9c1eb83951cde389c75b8dbd1d660dcc1a28c6c986712241f083d7270e39bc7268e27186a1a6c1758eaf0596393473783cf07ae0f743b687670eb6112c75d8eb3043610fc6de8367186530d606c93f11d0e1db42458ebb1d4610fc08591f51b25089e13082271d4d30ce1a28c2a890f37ac0c38e72844f09641308e55048e38bc111848904ba4ca411382cb05923b540b38d9a844f38bc7398deb06e20f741eb839309120f84243816705d6089a243ce2f1ce637ac1b883dd07ae0e4c1f082e9044f395473983cf07ae112421e8c328447097412c824704c20f5c1ee8f8f0e1a089c7398e2f1caa088c6f58ea70736129c76d8395186a4bfa111c7990f2a01147e5837125f61a1411193fb1da9089e7c7870d04ba09641239403090e322c9bb868b044e376c6bf93f91bea0dcc1128de30596129c0b38df0a7f30e6c6f142278d161e643ca80451f964bc411392fb1cf239f416393f89917091c71384870b820f5c25393a8890f091c35988df23ca121c342868b19164f9aa0bc6a10b161d82a09c58322d9322e1ee83d7048e09741cd839508b21e643cb81fb27e2195c711867f1c7200d46d885830435121e64584871916091c12c825d1f1e500c38687990f2a504ca0b943905964fe475754399cde08941b7818d1b7a161410d541787c21e5c1eb8795058e0bac112869b06de16143b05413848e389a645c24704b209747c794030e1a07ec9948c8b1c4e4ddc6c94c8b9cde322c1639413044a0dcc75b5413991639bc1ee83d7072a01240c68db1043647f40638599270d322e73783dd07ae0e541e78449087a322c024818d1b62086c8fe941313fa01ac05f94bca82717041eb85b900ce164469490b124ad322e75b8373191606346de85990435504634e8710a8071c3470e8e45213637647269329894e4ca27c7c25904c223747c786b31ca93e3e46e82610d663e3c75353fd8f321e5c0fd93f10cae3a3c33f80351db14fe634d8710a7e31e643cb81fb08ae1a0432b4f8f84c23e3c1cd8eda9f1f0984123825904ba4fc4747845508b238bc73987990f2e0f5c3ca83dd03f61d0c3488373072a) (ReplayFast.packedGroup 6 0x377a422ce551d1e37ac07f802d099e00f4a75458b88c600041228210824f00b4093420f88c6000412281fb041e1a043168211832239ba107c58b0012118c0008245041e19ec1088e771d263b9c9f788df23ca211401a81890a8a372495d8dee841f162c004846300021e643c981fb0c5a3acc743931f005a266c46f8d6323ca4974265820f1d5518b63cc879708b246ba2c5c00104921e643cb81fb1d4e3b4422c86a50c5900262318001048a09243cc879703f61a149f880090b163a9c76884590c5b19ec32b458b8002092412284630d0a4fc409981fb001214443cc87970d12162c33d865708b212fc50c458b9cee038c0c4874d1bdd00263168e6b1d1e3a1c3448e9b0312377c2c580088c5b1a14316802d099e119c8f288df0d6639cc75380590312507c6f544638002092409987990f2e07ec6978d2708b21a9402c93f10cae196433d867f042234ec35988df23ca34cc69185cb0b721e4c9158d2b09f2133c63e8ce10e4e118a406c7950e0d1d362c2800884af00041228243079e0f74255825687230e44a10425784ae50821c8c5611e1d095e2af856106ce1d320c9c1911ce500263cb87950d460e443b040018266000412b81930012387468b880d1c46389c247802d0f0238e43ba8e3d1302237c47291e525da211401a85451b622b5c1ac849f029e38ac09480ff2a02375256bc5c107ae00d46d88359029e04a49d4480d8266002468b800104ae38740c983e1079e1a0471382251c5624e4a07880c844b170422b81fb0d0216e43cc85cb07c63cfc71e849101fe1e0424c8b711c7236c44c0802911ca4bb40c0805f1baa00e46b94009801204cc6938d89001204cc00082571a36064c56b88dd0e1a4ddc684805307761a2c112836f11be47943c087870eea34ec6a18d3f25e234442c1922d1a1a00d46918443093232a26c4c0090266000412b8d1b03262b5c46e870d26ee3424029848902ce34dc97d80451a2235ce2c19210844b089416382cb1a4e251c69b4ad7801204cc00081930d161ab432e87811a75211e356941d01f9211632f848f26390026004870d11ba211c97681930d16000412b8781108a1ab401f865b0cba03f47308eb31dce12449ac849905ca35d24fcc48f1d152116000878100121c3446e81930d162b5a107c2b70de9002601f81930002095c00484890922123c1dc820e8db339449bb92fb0db1083e1078e490e9a3942107d37725f61b643a68e87041e3a5a3a6c25b25911b667638ea302ce365a12dc3e1079e1b6207ec65b0cba3b9c76489391d6500260c98001001227e401680fc8013000412b81930012096c3a688e525da21144fcc03f0002095c0c9800904b64bec16782c71d2e3a1c4a3c7990f2a5042422c02d13f11d3681f82d084b71a2c724802d0cbe03f473086b10cbe237c8f2931d006a15146da8359029e04a40c28dd881fb197c3cb879306b619fc3a0854508d2475416840098326000412b93f104b60024726869d24663972004d3f10012397434e8e4c80130b3c16389331b1203f40048e5081fb2394976803f01fa50140778d5681fb017c01394051aad002647292ed11be23a43408457007e1a2c0fa87990b960f8c2e085b903f603f496482870e9a017c00480270052355c6da83831cb2196c36086dd11b239342658f3f047e39943898e608e9b03640798d5700ee393402980d081fb0d646da802901fa017a12dc03f03261a2c000825f25f6096c3a68ec701fe21141ad83591dee372c32e8029118b1abc9b78160908b00fc97d868108ae1e642e583e30b8216e40fd88451df63cfc7574845807e4bec9bb8da527e21d0c97886a71be2014c4228d7327464d62422c03f070601dc7719229135e04a44728dcb25da00a402f474d908a064a12dc193007e4bec12d88e525da4d643a68845859e0b1c95f480d85820ee4964474da80a35ca12dc03f25f64fc40c9800104be26bc12d869b2a1a3b8a12dc9af007e4bec9f8874d0d3a096a3a6d3f10d4e24e4771425ba7e20b3c16387951dad083e3cc83e107ae1e5434e816705d21c420c9c00104be38bc09981931bd6096c10746d9a80a5434160425b891234bc01f8ea70f0e1dd43c08edd1db63b641bc86910e264d0c42288c50e9e1d342b587b927063b52107c3b904be04cc697803f04ae39543cc879703f603ec1078e8f005a017c406880b23ca1c3497d8ed51d4e116434e86570cb219ec98e84671da215142678ebf29ea4ff400a814f1b89083e12d92c8832700041dc825f1c5e04cc69782571caa1b64747802d1d4e083c4a3819313f303ec0b0419388b204cc697803f0f321e5c0fd880d1016479438692fb1daa1a7432b93fd0cb237140c9931c928f123475f92150c760872107c1330002095c12f8d2f1d4e1164717803f1caa1e643cb81fb050e083c32b869d128d1b6636c92c8928f3b5407d89868db338bc12dcea704530a1c9f88681007e395434e8ed5045235aca078ebf01fe261a114d3f10d3a3b54143803f1caa03c44c340018db200020c9c545257500060008229026607ec69786750d721e643cb865703261dc469f41939a2e0f5c1ee874306e60e544fc40438f321e5c22c8e5a800308a412d81330d5209cc0c986d91a2e348c345865f1a4e251c00080431a121ab434588df23ca04cc73d921b1a5539ee099899b24ba34142658ddb8556)))) (q (q (ReplayFast.packedGroup 6 0x1b564c087130d12237436a8b91134e1b4c3fc46d58daa1b5c4dd87f88d6f39441e787930f2a04cc3b68d9d0d6d18d632f80350ffe479431a9092907b471c763480d8f321a4c40648218f320f841eb87950e0e035434f82e8902b011c3fec0010e23040c03442ad8f321e4c33d82ad0de9198e3888e96873b19d400087990f2e07ec4e4839c8897112c3318ecc8e8b3ad476146b78d6e3b32391c2ab021e4b6a37dc03118651b663cc87931d691ade21f86630b422f02346c6ff17f119a637d89c50e462f9a331d2dd0cc5064e0c98d2e8b17003c00085c107ae162a331c6631799162e25c858a8cc72f1c3eb8bca8b17162c9d44639872a49aa30ac74300020f3c2e083d70b721e541ee81fb13922fe45f88bed03c61d2c5798bbb036606d41ca83971a4a01548e092c08b1712e49754581879e0f5c224450789720b7a250ca2f14661f5c680447d801e2f5a173c2eb05cd0e7635b865680731e643c986ec801f12240078039000219d43b88eb726c23abc3c18ebb0f721e545fc40e18002172c2dc84fb1a6213e201cc039001e3a9a01cc00f00720de424494210b3a03821bccc8b1a4d0386070800f0072141c07e41f3924a07cc961422b80020f3c2e083d70b7207ec0a481b3231606d404f82150432050c32080251b46453c9548aab03aa295a0a4c7fd14722aac0f08a4081fb49ec75140e1801e00e493d8489000217041eb8d271d46123c7438e07216a4884a1080fd0a5205240868317232e2c6a05ec243244100e605e800f007219d434080939afe3a9a01cc00f0456128475580390096389c0238d93017a3a8c24480010b9616e410c8287055613fc6b1922109a6038403a8d7f1d0e3a9c018877111e21e0c0498eb71d5e3aec40a82d30d8223bc346422b801e00e405e83d707c2011c02582e90f2a03547518d930a123aba05ec039008e0124025800f091200040388115017903f6000825b1c0d02f61eb83e105d217040e480011b26389c6f18e4d059202f201cc4890491003e244800f0456000484a400f80720914244800101fa3a3c9109421045203741218ed1001e198c2af8ed8845309140fd86810c5a38bc00082291c0d090e00085cb0b7203749ab84fe801f03f412280391d1e1a0424489031ad6009c9f8869d1daa24e476886c10002381c0fd862d1c5e07d42e084590b721e642e583e31e7e3b6ca1085452442132c34290b506720a1c2af8ed90e261cac02e88f511f21fe440c800f012503f601c8489092203f422c80010f32172c1f185c10b7207ec1218e070d0242d49f8922128420a1c3168f3f06721a1434e84cb0a8a0de41ce8ec71df6157c77b87130e5623d438692f1243637c21ced3f10d0a1ab401f922109960004703828711be2374474870d268200041ce8ec301ba1b621cec5c108b207ec2dc87990b960f8c3408f3f1272038c978921b1bdd0de68fa8e370d8239d491d424380023a2c1218e9906f2388c9a780590f560dbc9be856b0b023a5c74d868725bd0de6345803f0d5a2374386934306de486c0998ddf06f23a6a121c4590f321e5c0fd867f0f0218b432b86151cd6388c3428c3481fb00e422c848900021e642e583e3079e17041eb85b907ba07ec32c865b0c5a3cfc8fa80fd207e185474987810ef227541ca8e6b1d3e112c7248373087e2eca07ec001216a508439e80fc845700e41228489000234bc69190b5284208ac32e873d1a7508ae0fd80391a461a042e084590b721e642e583e31e7e34fc1228d2f091250842a293f10d0a000485a83390abe34ec389872b11ee412201cc4590f320f842e5879707c617041eb85b90f2a0f740fd84550486197c247858b0c5a3cfc32b86850d3a18e401c805700a6013423e8d11073a0bcc6848d171a7e34dc1bc82d303ea30e461f822b0df61d149b646398486123c0fd858b0c5a122424582491a2e1e6422c85c10b72172c1f18f3f1a7e34ac00083d707ba486c688839d06f22eea231cd371a2e0f841eb82eb08c6346a2c5c243091e122412bc67f0cf618ec32f845507ae0f741b6928b0072015c02c804d1a22345c6998d3b1a121a2c1028d370d820b4c12b8d3f0eea0e4c099425783ea1c4c1bc8639109208aa124c00100dd090e0008245048634bc2449094848b07ec33a80428487123422a848900020f841eb8ebf04861e043ba8ed91db619a4389921b1bd600f4122934f1c5e0de434882051daa0924029921104ae3954175846385962e5a12bc10d0b2e14ca124cd9b1c5e07d41f083d70f2a3b5417982d3045630fc42086fb11b109163ba83d707ba4bdc1ce4243a4364e5c73941338f2e1e547c74009a69e533c3d540018002002424492f70012000412481331a4e3a9c248848f1d46095c7434009800200241228e6f0322118a107d4e311c10026000824508c600243528059283e083c2e083d7093e4ea2107ce710312379a004c463000209140fd80090cfe18b47378243041e3a1a121c1fb0002002433f862d04863aac1248ea708c61e643c9858b0996134437a82b71ac5162e32f802d2796119a121c001049207ec004867f0c5a144409985cb0b721b4412184f9097e219c743424388c600040fd80090cfe18b41228e6f041f06246f1818f1b7a157c41e400988c600041228243049207ec004820f0b161a9431693f10cb2208442286af11be47940938e6b0312) (ReplayFast.packedGroup 6 0x357c2698161930637949a041578002086414386870cb6001c00784cf026f4d04474804191be15fa01cc0071d1e002e267800a806b013431d909e8017001c28880e1001e00262538cca800f00240038039001e1e643cb85b90f26171c0fd800b1d0e3a9c22a86650cea01049fa87811b7a15a475980350a96223409b8657144e1e743c28eba826f1a1434986950d323abc75b8e270d821c4c0fa87f880830e7433a800f00021e643cb81fb008226e432b40419cde0f5c1ee86950d323adc31c8e268017002c00340098082002474382051d2d00260208007001204da0a8c04900d104de09b858b1a4d04de0b082051a6d0026003803900021e4c00481370f023acc3c38ebb0f3a2fda09bc00f00021e4c3ca8bd717f22fdc09b8ebb0fae16845f84137801e00045eb87930f2a18a42cc876d0fea3adc30a8580801301040038039001e00040048781040a3bdc01684550cb61e4c3ca81371c6e07d4345803f135e237c46e91e50e1a127c3ba896326862f645ed8efb0da61d1a09bd34f06de0e1c77d86890e261aac46e932d093e1d3c2b587aa80db00fc0ab40098082001c01c865b040a127c354800f00020f5c1ee8e7900da485400483931be238dc5da8375026d01b635286a11c6e3f2c77d4041800e0104005806d0d0e00e432d800f1d0e3934693821123ae003c00086fb1ac60aac95982151d660d6401a8dbc80db0584726811509721be4007800107c217041eb93cf1a7201b47138d9305e601241698a85039202d45a94041800e01040a88161809a128c1244151800e010434380390cb6003c0a88d230d5e2374386821702c2388a10bc2cb059d058635280592455054600380410d0e00e432d800f00020b840a892b31a76475c0078001006a34349f9849f04ad0546007865b11da0bd437c86d100021e4c3ca802d26e2237c47088e523ca21849768963042e054407d8160842f003c00083e1079e0b0410b8d75006a351c1ac821485c3001c01c800f0cb623b402082e11a0a356c0c4921b1a950b8600782f526e22374477800700821a1c01c800107c20f5c173846908f6127c1704469858e0b2c90f8d1685cf00043ca8bf90002003c0039371005a1be402088e525da054417a83e107ae0b9c90f86a5269e016472794b723ed0b9e17a86f907c20f5c175932e85c31be437f92f705d62e6a0b0ca7314ea1b5c37f830082a30bd41f083d701b2041c0b0805f05de00ec90f8d84808300e432d800f1d0e23b46b1937111be237447291e525da0104693802d27120b840a880d9020e017c01d8d9285c31514007800125663acc01a8dbd06ae084e0c28de282a30bd400083cf07ae39bc224843d01f6299a020c00102a2011c02593e28073002c7438eab000234c46b1803100723a9c1098eaf001e4dc446f91e50081084e000885b050e34c46b1803100723a9c32f89d51c9a003c36c84cb12c622448f2881911be53dc6c987c905a2389a0fcd28702c100e64ea8e4d000234c46b1867b001e1e643cb81fb007207e469380f10426389c34c923f0cae149c4a8421381e21e643ca803f02c2202c38692fb0e663aba0fcce4d001e00041f083d7097626c49b08e2705ce3aba0fbc0f1007e4f82020c96309961b62005c00f0002127c5eb40078f321e4c07087450a8e0a1c7458ea3048a3afc32f845508b2003c00087990b960f8c2e085b903f618d476480071d8e1b04343898311be237447486db138a1fe438987251d962ec41098f3e800f151c751869d048a3afc0038635050e3a2c32f800f00021acc46f88dd23ca1bec6b382ab1ca2002c3458e2b243e1f241638d9701d24a12005ce710d6e39c475f8ec91d16197c22a87931d961c4c020934f1c5607d448783730ff2002c3698bbc80830f5c1ee8395072e0164a0f40079d46091475f86351d92151c1438e8b0cbe33fc00780010f1a1b54715934f00b220fc1b783871bce3b2c3898689000e3b1c94187c91ca2365c02086ab11ba239499692ed0e9e15ac9cd84a71a5600b44f940078d121c4c32f84550d82260c96c88df11ba1ef43dd88e923ca236499693410db607dc00381f90e9e133426a87a105c211a236acea3048a3afc31a8ec90a8e0a1c745865f08aa003c0fa868b0daa20f476386c11306237c47488d90db61c4c3ce87fe907b0a1c1228ebf0cbe116400785c103f60b4446f91e50df6359c1558e5127a6365c0298077128e00948e082c724fa036494246d58daa091475f800f0f2a370401a91e511be260c41e46d5848a3afc34581f50cbe115422c800f00021e642e5879707c617042dc81fb1e7e4fcc32b8ecb1b821a743898035231a3b1a31acea3048a3afc22c8e8b001e00043cc85cb0f2e0f8c2e085b903f619fc3168f3f0cae1a143c08ecb1c56197c1eb83dd1ce20e541b98c35108a2ed22a3ce8b1d46091475f865f01c2003c00081fb0a8e359c31a8ec30df6479446f86d51d9219fc31689af1c551b56745865f09ae115436a879317c521162538d2a8c6b1e643c9920a8a8f3a8c1228ebf1d16003c000821504320ce433f8ec90a8e0d6431a8dc08fff3b2c3b78ecc8a8f3a8c1228ebf0002086433f8ec91a623b0c745865f08aa33fc070800f0f1a1e4c3ca8e710daa2f645fd8be3094e16842cf84cd09aa16646958bf317d22fbc2ff81890a8e22ec2b746d58f3a3b3436a876d1d95)) (q (ReplayFast.packedGroup 6 0x4003868100164fcc85a835b00124fc43428e07050e115c00787990f2e00d47558eb31b7a34c406e865d0052358c0368e4d00b21ab471388e125222184757830129be06041638d931bc60e14a4840358a22001c01a81fb000e1a043168039001601041128e1c8083001c9f88001216a00e40fd86810c5a01b42e084570b721e642e583e31e7e002c1ad80090d0a003c01f804100be4bb447288468073000400380091c0e0a1c9f8800f1a66349c69880dd048a1a746828d1b1a5e34dc07c84692509002e00393f10d02115c00087990b960f8c2e083d70b720f740fd80910016349c68f862d1e7e1a7468b83951a7e0dcc231400b812200040038e07050e4fc43408457001e1e643cb806d00161a6435292911d4e39347378eaf041e48ca005c09100da00040038e07050e4fc400582291d4e39347138693007e261c757400b812201b4004800727e21a14007800101c234c40058d631c9a39bc713802703ee00fc8d182cb1d6e1a6c757400b8d5201b400393f10d0a000470382870d02115c00787990b960f8c2e083d70b720f740fd8f3f0d3a0e540058039024e391473c81591c3d049e22b81271c3a38dc359928511c20b344308d85060a06240c78a611baa36c42c188e2824f00fc8d18e65130e3bea070c001000e381c14393f11d563964719869d007e261c7714091801214440038001017a037424c8eaa80db002400080ff01e639646988d5680831aa40038681001e000401480391a62038c6e491a327e639da01cc0070d02003c000802706c24fcc0054035893202f2005cd6b1aa635e49448d5a801314440038009006a000401c8bf10a3a001c00080091c0e1b441f083cf00160b0201cc5a1001100d6121887a801700040038e0714e20294a058be10b3614545f84009800e50842ce8007079e50842af8001216a0f742e586d10a2248846f483671c0e16e427f80a5076e08aa003c00b000e1a948594007806a002c1228009000e003c01c80410cb602447248e23007e01b448d82c7128e3a5a048c007006a003c004800b048a00e4020812723ca237c9c640419d1e3954717802d0cca133c07f803b83f2119a01cc035001609140048007001e00e47478e2f005a1994267803f08ce2254409805f0016091400480070a22038407380f31b36376c6b54039806a0024003851101c2003c00087990f2a196c01c8e230d1600fc4d7806d11ba0b1c38693430076134c6af908b1bb618ec6c789330cc500ee1b7800b000e1444070800f00021e545e78be502663a6c3a5859917b900e60078009006a001c9e58126806b002c12284590012001c28880e1001e1e643cb81fb006a01047498ed1005a134432f8d6f00723b8c34e86570cfe3b9c01d8e330d1600fc02c8e591bb6368407390aa80b31a2c07f88c4807701040fd87970f32002c22c80391dc61a7432b867f1dce0024749802d048a3b44003800f0002016494187c91cb2368407f803b00be4bb4472809080730104749800b048a3b4432f8455001e00043c9879503f61a1c01c8e330c5a19fc773939d17ae2fe45fb88df120a164433440398082001c01a8e9309a235bc00582451da2197c004802d0a220384007803f27ca246c6d08ddb1cb100d600580070a22038400083e107ae07ec01c8e93006a19ec15686f90c5a39241758e2305962e7201cc00b048a001c28880e102ae00e20acc2cb03ed055e004802d000e1444070925d23ca237c36c865f001e055c1688e3282af002c004800f03f618b433f8ee70123260407187750e9a47f473b40398db23b42005c00900b6001c28880e1001e0004743800b097e00e47558d31216e358a01cce870016001c288800900b612fc070800f0002133c5e7400b80123a1c01680070a22038400781fb0cea01047558665099e119c44888eb00160a1c01c400b800247e2004c0070a2203841f083cf03f6002433a82451d0e349c3df809100823aac16084cf00163abc40a815880171e643cb800a812300241228d270f7e0a1c7438675000e1444070800f000207ec156908b1d56358c33284cf0df6224447580398f321e5c9a08eaf00171a4c51086568013001c007800100123a1c6938ea700823aac00581571ac64e54448881901220104755804b27ce00e2048cd630062133c07b852300d204246c9807503c602420abc00b000e144407080010e4500e60038e87001e00e2005c0071d0e3a9c0208eab001e0004726800b1ac6055c713886f1b2607d6023871082af000400780071d0e3a9c0208eab1c9a002c6b1804b02ae3abc3fe81598a12364a0abc0010f922082005c65f11da05640058eaf0f92364a005d3e713350026003851101c2002400586d91a650106003851101c21b6201ac4590f321e5c0fd8e931d2e19ec34e86568017003c00085c107ae129c97593a88013002401a800f0b820f5c00580411d2d002e00580068083129c0b38564806b00d4003403980824e52004c007001200d669184cf0a2203840008be08013001c28880e1001e000401c803500120bd432d804d0df20f841eb81570e220bbc6c7921f27a6388a0abc2f50da20f841e782c11abe134c1478c18806b00d40ab4041a3ca0102004c4cf0011055e01c80070df21444070800107ae1e540fd862d0432055c1558e492396133c67186ff18a1055e0008219050e196c003800f02ae) (q (ReplayFast.packedGroup 6 0x1fcc0fc423d87c21b020fcc1f90032007c106823d0776509c228830d01a2206c22d423d83f2165c2f58023003208f41d8817927321b7211ec1f90bd6179c2f4864f0c8208f4215844d07fa1bd41ac8732847b168432486410d7e165c011801902ea14940fc84510c4a179c31985a50c92194c3c58761267a109c1e48393047a0c44369452583f211442f583610c4a179c2f485e50c82194c3a0877d07f611341e88e0b062e1b4a22ec4911ebd116e0e581df125d0e1e7518d27091a3a1a0fcc0230032165c1c3862103f2066c9cc91b102f20f3c9a841f983f21b721c3c1f90c56184c36e4361804616740a641f98c9e19040fc861506b70d8437641f98f1a0ffc8c3819908b2006422b801f03f2203c3c686330b4a006422d845d003e034440d8a3313d60d6c4a886ff244a18841c38fe70a2e28820fcc4291132113ca3a80ad061a07e43c48a6b0c4214948d886b714311e361ff91870f1a044c315860f26a20c6432088632882193c378880f06b218cc2d286490ca61d8407189cb13821d2c4d9478d87fe23040cc8019003e069c8f8845101ae0f5c8d88621023e16841dd806e8f0b16740a7474f8bba14e409e930a8e9b10c4926474783aa26923a2c00105751cce00f80af08b226fc4ae89ab011a3eca392c725088210f487e4725a24a110c86d472383c224aa156c2ad13f91c4628a8519142d1c3e7cb84d11fe9147e22c851f21dd003e146800e8df7197c01b92cc841f031c10746eba15e523a319cdd70f2a008c00c86330c221bac0cd8439249a055c38e46eb87221b764bd81cb133d1b6e3f3862a86b30d6451744ab8ff6158ca4e43e387c612ac4ac46d983be24fa319c6331bad1b56512897b1ba604ec7cd46d3803216840358951143219742908a208d83000415e46b786f23a9a357c8c10f0e522a170c30905c11ab63f793508cd319a449581db12b119a60e886688d570ffc2244633850a28aa1adc35b12a10a160118019050a186421c86950fd218ca350c0c727ad1a560f78a0e8d0b0ecca534337874e1352142c28503de4b1a142c7e90d0a10b41788023003205d434a87950c9e008c329801f260a06641ff91f11182113418b83b7050a0cda34ac42d0eb20ec41cb83c90fd2193c324875924720ec46ce929507311a160eb81ed125d19a60f3892e8ccb33f492946638f061dc431b465d88b2115c31ad13703ee4552319c71d249918be38e93488c5b10e417846158b22008c7de884c8b231ce43f787fa8b171bc494b452389de50dc2914463a7ae118c929457f845a15a61d9826c8abf008c20480a1229a053c0d745478de24c5a293c319076a1142291c6f128dd06de20681b6899b0fec26641b18bea06c2284c45b08ae1bac05291d889ab0fcc8dc88aa899b0cac1d5836689730cac1d58427072512de2fe85152955128650e81e312e111ee12d84a10d6a11ec4bb44ab87c607844c644a184b6078c0ef81e1129a1ad4505447d885651f223dc1ef12d511a622c8eba88cf10cc6c34463818e1c2a22ad2430c3d112e4aa81e512fd0f8e0ea8934859f17a43c9845b08ba0b3a1d4c1d303d626321cec97d03ca284a1c8c1990bd6049a1c3c64f0c8207e41b0d18b0ddd0b3e0cd82ce83b3255450a845b08ba018c0ec85cf0c2626921adc99f016627aa1acca210dae276a182c06b284e01ba17fc42b28310bce879908f05223e92173c2610d7d0926145824921490b86214927885a3110422190d6859f184c2e742ad94021184502425ba60a258212bc43d05164f24a064249a9ce0bfa122c70f2819090e50787db146508ae32786490c82194c250422994661f5c517422589e6474210bc5f30f61083e21a9196841b17ac4bd41f98bce52ea0fbc48f1ed1073e21a924c82c30c448c84159862a083415f41578c4e188c8d841378a2a2882093c7950c2246c207ccb2916fa073c65840e18c76543a06ec8f30c661b7205ec43d27a9024609e813915e101b65d6813b15cd010619c83a8807343c47a4403587fe1dca014c4d1096d003e3358343087a4f241034009a442029470340078bd24c9a000c001000e42d41e783dd001e002425583908013002401a80291d9100d60078009000e00041e783d70f261e542af942128161de42d08243089500a60078009000e000485a83cf07ba1c841b38b711d45003e0078009000e4fc401a86a51d45003e014800727e200d43cc84570f2e1a049488001216a0d6c3428339001e543425587872842151401c8ee31dfa3bdc32d879d0d564a843174039800e12ac91084cb2a1a00a49f880350d4600043428e07050e003c01c80e30cb604da01cc00f0002001c85a835b2a1a12ac3c39221099600a470382870f2a00e47808ef50cba058201cc7b919a900a600393f1006a1a6401440358012001c0008e070072096c01a87891d7d00d63ba80090002001c703803904b63b2c85a835b1d921c4c7158339001e197416888df11ee1cac2a28035284100e601c8001000e12ac23e4039800e002405e803589323a8a014c001000e1a049f980091d7e37142c5818b1a5d002600380011c0e144400484b3244202f40378071008e029408e400b893a4ed2004c009000e1a04000800b27e600e401a8029048a08a406e8ed08053001c9f88685001e00047558ea71b7a34c406e86930d3200a46b18e4d1d5e056471340358072) (ReplayFast.packedGroup 6 0x1df41b2806f00321dc4781879907ba171c12a92d313da38fa10cc21925ee3aea10cc001043209b403742198586086408a806a8587013475d42858ac2053a10cce810002386414282c31dba198410c8f030d121ac446e870d059e38fc9788ebb265237da167c04b049a01ba10cc0191d9a1e643cb82cf1c7e07f425290410d46195c6bd82191dfa19e4343899b1d3d0b3e0008e190cc21a2c35888dd0e1a426c6fb93671d750b0e1428267058638fc74082cf0ee23c0a167c3d707ba1d0c31c42c3894a205c10c42859d9a3a042e583d70b720f74142826705863a7c75d92e5073626a46fb83971e063bd427c8375099e2eda161cecd050a099c74080011c320f3c1eb83dd261e4bcc992877106c640ec6fb83971e060dd45d342859dba122c75d8e9f07364bcc3c542438f123b72114ce9f1dea000470c83e10b960f3c2dc8d7b05861404148835484333bd476680011c320f842e583cf0b7213fc6bd82c309a60a44609420d825a46cc0f2c3c7036507661458d4c82af1bcc33c84fa824f00649af4091a4be3c840bf8f2e80db02440364063803219eca8840238a32332a00fc4612211006600f8019004628ac1428242804700643ea8157003e1164011845700c607940ec86250c42192409391b107ba0f3c00085a10b3a286435b877d0f120d940a781b3041a112c39187d9073908360ab801f00c60764312862123620f3c011859d08b2192422b85a114321adc3be83dd00021e241b2814f03661b644b541d982ae007c10681d9127e074c4c641d9803e08341f185eb00321f540fc8157072207640f287d908f5083600c87d503f2055c00f80630c2646c410681e10db1079600f80190faa008c16783e3293a12ac9cf814e8033086451581e50bd606640ab801f00320d8449f81d5125e184c8d885a100d608a44a14361843228ac0f285eb0332007c0f583a90c2646c42d082191456055c00f801900d627f4114c2290c5211a20f2c01f06c207940f5896a83cb055c00f81e50db10d860ab801f0e4624fa156c9191aa9096e13d830b05dd049e319812707aa1f420abc157145608660f782188457185c107415784b6055c0f0820c82af116c1b0822b0c66055c3328613239a066c22c91b107ae4e446de8eaf055a358c0d1897f0dfe259222dc1570c26066c115859d004617ac80491b107ae4e44156c107020608a212dc157059e184c0cd822b0b3a122400f864f0c82008c22b8a1304b617aca209009236227440518a01055a1bd436b8e9284b7167400f8a050c26066c244845906c225ac09d825b055a179c6de91b084b7116422b901682af007c1f1801f02ae08ac2cb8a07131a0574011801902ea1674244864f0c82115c2f59441201227440518a01055a096c37a90630dae284a0abc22b0b3a007c32786410046115c1f181990bd6510480480a304b61bd423d845b03aa26544c8898508c21b5c749815722a1116e2ce801f07c617ac01190090146096c23d839108b511ee0ea89a288b71f643a343878c221f2a12dc0231076096c426422b803e08ac34a8a2a84b7193c320858a8457007c3278641004616842ce89fd16f207840cd91cd0c260b3c4b7820d13c6510480491b113a6028c1eb82f70a4a1bd49c88c4b1cb108a622c8457070d086600f8a0e83f316e42e0862a82b310cc3e8401f83f228ac142801f03f228ac2fe8218803f08a400f81f90c66138c063815904b508662ec8229003e07e4515845702b211ec3ea822b123a248c48688b50c3e144422d897b0a124a04a1d821882b3007c11483170c9e190405088630abe50dc9d686ed02b23f3c9f982be8bb308a400f81f9145617442ec883b12f51b0630c83588cd316d454446158fde3f722a3c6d112b504de21381368a5b0eac918451f9fbe3e8488244a181420aea22dca2b0a2a12821acc7e52495007e00f897b03f2078c515413787564faa00fc64f0c82007c2fb8547003e17dc09b9316844b0c343554137826e089400fc01f10c608a60fc83591455007e0fc8137003e14c418c89c8803f07e409b852d07fe508c0fc8a2b0452147c90c81370a22008c00c801f0b3217f430f8179119e4efc48681d72329007e28f83ff026e008c00c801f08b64eb40a783b724c218542244229850a08a228fc6690b3e147a334c863026e07e471d465d91fe0f92324c0191dd517be21687cc8a3f04dc0fc852c826f07e4515813706b307b44a84137826e07e4515886303c625ea115c1e312fe35544b2421983c625f209bc1f9145604dc388864f0c821bc4360813703f228ac00c801f04320d6450c865d0456147c18c830d015a4e1c8e88669085641fa28fc1370da20d6450c81f91456190422c84571442147ca648477043a1cfc5128461226d08ae10c81371432197400c806e84331b441ac87ef0c9104de320845908ae04dc11584bf0bde11dc10c8067003e02b422c8a2113b625440458fb08d8311648ab45ef8c9e19043788137003e1b04369946f015e17bc7db8a2113b602344bd45ef8da61b0432786410de2524c2f7801f28de02bc09b89db05221b52369c7ef0d83116432786410de204dc1ac91568ca70a4414590f884571e0c32786410de204dc0fc8a2b0ca60d648be82850455194e32786410de219263be87ae826f07e409b8a2a8c2b10ac06b4525942e274c36b8a1a88b7007c08380ac83f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375424883751a2e0134142415780be0f5c1ee839302661aa410c8157009a0a1411382231cf90a1600083dd079e0d942e083d7249a0e4c2dc8231049601bc035826d021e0c640da8b1b0b3a054a10cc00107ba0f3c1b283d7072604cc2e0924d0432089c118824b0ac211cc9e8814f02a618ec00a84ef090a01ac138859701f908c65d38b5b04da074c0ea8a91063231a210cce7d030e37d207ecbb91682076c5324093800239f470b83431dfd017e2e083d70f261e541ee8e2701fa1db41ca805f04521db407e86a901264bcc2e585b90f261e5410c823100d6043c18c87f50b3a094e48a84ff08e508c600083dd079e03f4354809325e60d9400a804700c2364c1428355049603ac7378eb706e62a4210cc00107ba0f3c1b280fd0b7201c4037810f002a06d40a5824b174e089c75b405f81fa1aa40498e2700020f841e785c107ae09b42248e4d00be4c94926806f008e364c17482c9167e07545cc4095801e064c3548059005200042e083d70f261e541ee93a9012a09c4114826c83b3469c55281df1625025602c8029012a26dc2e083d716f2368c9d483cf0b7207645ea82310252078c0f68aed043229a2118c3cf00020f741b18bab0ef2092a0ecc5c107ae15941e785b903b21fcc5e041d983c207ac5768a69020a06d204ac059136e17041eb8b791b464ea41e785b908922f040f081eb15da29a40d981b50252049a007c1930d52016400083cf07ae4bdc0078231012a09d42248bc108ae07bc5ea40958462003c04a8059032617041eb93a908b24bdc72681d90002172c2e085b90b8e3abc35988df2756487484e83cf0b7223ec6ad92591a8e094c6af81b5261908c6167805925ee39bc0c88d26801f0254014805903264bdc3548001079e17041ee85c7001e0b7c07e86b70ef218a41b2876d046208461088d1f031a343216fc3d707ba012c1268303264a0b7c04943918002172c2e085b90b8e4eaa007c391009600a402c819325ee1aa43bc844b0c521674726809324ea19e403580d9001d112e1e7805907ae1124225445b836a2c6a22cc7990f2a36fa1c8c02900b2064c97b87930f2a03f431485810fe9003e0008e6f1c123acc0078eaa812b025416780950052064c97b82dd0b820f3c1eb87930f2a0e4407e8564872318a43fa86af0a650256014805925ee0f3c1eb87930f2a025422483910fea115e00083dd079e0164014877906ca064c3c986290b2e167407e8bd317a22eac3a78bd887c714e42ee930a872302549b242318ac2053c2d181290b1902560148059032608bc118839107c20f5c17783e30d52000413a83dd079e1de41b285b9089202540358103036a054c2ce844a812b00641eb8059079e11243cb879903fa195c00083dd00521de41b2819325ee172c2dc824b0896167422b867900d6025423944578d52024c63c444b80521e4c3ca87f487c70f3c1eb87930f2a2b721c8c0190f2e1e640fe82310cae1e548e3430386060e5c11d42ad855a242a129c12904a50d861b88ba686ab39c46f381831b810d1675983431cdd0b0e1ba8dd48563321c60186d718f9064e0c9878300510996024812902f2163c0a7424b8002092c6ff8e13068a36ba125cdcd06860d1c6db42438cde1bba01ec001007a37f46ab82911cb1086609381b4832701640c9821926523a9a114c04900de01ac0848319232e1fd42cb81770eda0e5210cc059090d08269248a59040b072c52141d98b820f5c2b2415782ae12442458d2282af27e46954095820613fa01ec001012a00f47074095851a0a2c6b7405f80020f841e782bb05ca08f202cc787005100f61478d4e806f316c37f8cf280533aec10c824305863c0c10c80011c32198434480291b9e421c01e402980023864330802927a2158433c84731dea132c01b8d7b0522082441b88eb2682081477e40378052158423993d10c7600dc2788ecd09220d5201bc5c107ae00dc9d4403d800238640e687811e0100de01482c31e0608640008e1925fe18ec3c093d11e02373c4c09223039900a60ec8029006e486c6fb40378b820f5c0aa93a8805300a41c88edc805300a46a18ecd012a399c07f81d90002386474f866d006e0b0c781868900b24e7471f88e50f564bb42c1805f007a37da04acecd03b23a7c3c980951af6055c1148bcf099e3bd415886f284533b340ec80951af6055c0008e191d3e0b0c78187990b9616e43c984cb09f2235415889a923ca3b7446f89811c623c020abc1d90002386474f866d006e0b0c78182190496099471f8edd0d223e241618f030432092c71f869104ca3b740ec8e9f0f26055c2678ef50562156c97f8fc91bed055e00086fb1c3102567668e9f000238643cc85cb0b721e4c04184d1045213ec04a828702ae1bd2014c1d91d3e0b0c78182190b9616e402683611dba1a241f18ecd0052399c13190451af613ec85b4029800238642e083d7005235ec821856487c7013410c80011c324dfc1ce83a91dfa35ec47d8e6683b33a7c10c80011c320e4476e848f0916350c766804d26fe3bf41ce8d7b09061a9471f83a91cce0b2c07a81d88753098c16f439d822201aa1c8c78904310d8610c804d04d201ba1aac4831a850b0e3ba82198432350c0c88e8084330b0c74083d707ba08641b083550ee20e541cb825525d50d860008e1906861df478043558432000474083cf07ba) (ReplayFast.packedGroup 6 0x368c9cc881b03361e4c200880f0fe24c8422682a10cb9157e3c785dd10f9151e309845680b310d49c8401f803e328402c81ef1921115622a8d548a6f10d406381c089c71d54382931487c710d4292401f803e2a8402c81eb19210b5630886da82c70bdc938401f803e058c0d884ef026a10342028ca518da165c2ce8c9f07c632720b1cc9b02c6168464a82d50b3a327216ac01f28823024652946d122222c436b85df0bd611842cb8c9f0d7a14e4636854f026a26f20b1c7ed02c617ac02c8c910c56184c0ea8b6482c7007ca2085eb00b232440cc85110a5614a43148621192a003c64d84c305aa329c3c8860902c632948e8946f0956020c36884f706f232742e785db08c214dc74e940082c7326c604946d121624640ea8d5502c62d9216ac529003e14ac00786210c5217ac02c8c9103aa2d9421c93d70c6e494c9a48da3017e49142c28d0282c7473461e401f8faa51046048059192227dc00f8ca50fb2329c2cb859d0c22327c64e845703aa326c5b286d726921af42c68c6c803f1f54a208059192210348e8946f0ff612ac27784f701c2327464d87810e72165c2d08c6d192a4b841d3801e80b3151c5b281630fe601642a38b6507fe074c0eb8aa11942509414c88c10bd6329c3158c3d09c6183c64f81770dfe0574842416383ae328202cc5a30bb232849cf87d50b461fec2fb83ff0bb232840d98353230e51bc3c9819900b2113c1f282a7061a2eea02cc7d50b461fec02c80b38f02114202cc429187a1f542d1946f0bb232848c38c6d01061b4417a893718120fbc13c8297109620ac42a8c3d0b461f542ec8ca1126e302413c82f50a8e2d944fb8059194e1834212879b0876165c3ef8c9f124e1c342af8aa10166440416c82d502c61bf49a145d98faa17645509427177517662a381db16c9003600687ce8b47151c5b285a303a62a822d1cca510c6326c2d1842d194e1f5c6509441053216742d08c090de6327464a84730dae144c23091448b471f541ff88c1187a218c64d8ca50a8e2d94227831718121bcc36b85a3194250948bd8ca701aa041437f80bb1fd9168e2a381d716c9151e1ff842b0b462a842a387d5089e157e18c8bba8a8f168c5508863193627dc2c08ca108560ffc2af88cf113624342ec8ca523a21fbc041854728dd17664fb946d181220ec05085b5035e465c92685cb817e00622c0c3ff0bd645ec2c081b28b470ffc4fb85a303da32842f5939922f6134c0d945a3903607b4650455f88560ffc4fb85cb193a174c2fc855f0b45174e8cb8da30445172e2e58c9b10c607b455045cb8bfa174ca2c45a38c3e07b455088630a2a326a112c3bb0449163620285eb22f626f426993d68b17006c00a83708b034e64269881a8abf175c7de8ca480c709ec17491bd00c60aea2adc6110fd610b43e745358c26125a292c6132722006492645098da24c5a283c6110bd21f3c00687d0856b0e1453b42a5854a0ad41f244f997922fe43ec8bf689c7184406a403b8f6216d42dd87cf237e0842016c02d091a00ea269c0770031133e8cb84af878e06d2252cbf117921f745fb448787f6522a23dc40b1d8a1b9c8f386e10051003634d91e70d860032234c7590e01116e029921088b31e5421c91b288af179c294862a88a710044f2444b89ee11e41c8c67d0f690de6362807b0991006600c912e806b006401a4375803234721b9c01924790dc600c91c486c300646a4435580322e921a2c01923390c0e00c8b4485bf006471042cf8032114a161c0190e610ae600c8a46850b006470a427d803234b2125c019106908c600c8d068453006415c42278032344a111c0190ee5084600c84ae83e700644e6419380321dfa0abc019297904ce00c91fa8133006404c40958032238a049c01925a5017e00c827c80b300643d9400d80320032014c0190cad009600c8024801f00a402c81930d52003c3b6877900be024c73e8eb728260e6c0268df51c7a0dc414240938eda04ca02fc02900b2064c0078095012607cc02f86290422055c68f848f1cd5055e049809503260164007802900be18a40f9821106f217041eb822302ae504c926415787ba0f5c3a18395044e055c2c18176844f2d045dc81d115d1088e02c8193001e00a404a805f0c52024c0f9821106f20f7400083cf06ca14cc1e785b9036a0f741eb8743072a18a428883e10b821e4c3ca84ef020e044c8cb82e90892422493486010c3e486c466815712322efc6aa8b9684230f3c2e083d70b724bac2838071249a1124088845a83e71aa4000827100be09b408a876d0f261e540f983dd07ae0e541e783650b8208a4035924d02ae01341188345072107ce75b80fd809a01aa049c02900b2064c007809500be18a43548001079e17041eb85b90f261e541ee8211012609b408a8229249a14d40da81f28127084400083dd079e01641b280290326003c04a805f0c520f5c992839301fa1db46fa8e7d1c7a024c1b0421180020f741e7805906ca00a40c9800f012a017c31486a907ae09c43b68395026603f410c9413042108662b092ba81fb00041ee83cf06ca17041eb924d02ae2e9c5a08bb901fa092c0e8856108e613bc5744157844e0b0c70f413387ba0f5c1ca86a9000209c41e783651cfa38f40498eb7174e504c111405f80be504c3bc805f07ae0f741c981330d52055c70f8e3d1c56)) (q (ReplayFast.packedGroup 6 0x1d643bf452d884e14b225ec4bd27991b8e1289364844f0f4c11344ed803e2c42234c7e708d10de62768378847b0f3c11e46cf8dc61b3a251c4a326fd0a4e1f782928f93368c68143c18f26358210fc3c1043d16ae3c885aa8f7b2a0c05642c3885e0b0a3ddc60511010dce20283728f6b19bc77447a1884621421a6c00106991c7e2138e5e844f0f84113435986661c7a006c7e5001a0d623bbc7e107851a9621687e905e1172e98085cb27ad141e3f1850683ff102c35281ff04020bac3bb46fd85ea1bf47f882c921a91dde3c98ec0810b0ff404246dd886e0f92250c40909410216328864303fe07ec04246d987720c12017c02f1df2499a291ca2903d225e2175c6d90f661b6436e89b50a460f1c3bb86510c8617dca1b84ef0de20bac3da46dd8f4207a43dd86dc8f431e844e347bb8db2118c3bb82890e2650dc19647a18eee1e84a1b89788f671c4c19647a188c60a223bdc77b03c21e82291c3c70e26148c36c832c8f4307544ab477b931625a236cc7ef0db11b7638989c28db3100429186dd133a072c4bc446388c61b6450686dd03ae2672231c6510c96190c32a84630e263402231c43b0faa1cc43bb846303ba2672231c6510c96118a291c7770ca2190c2914777929e1ddc38980d90f410d2e1d0832906951dde3bb8a0c8db31c4c36c47738ee626623bbc7130dba1b640ed899c8ee7079c0ed89568e631cc4506473f8c221f42395c54327d11c4e9cf83048dbb066c3c986dc8e0b1f7451646318fce184438290d30c611c1601081fb0b3a053438246318c92008410081fb0b3a1e04318436b86d61e041b147058eea1d9c1b446a5a40248da335cd5513d1195e309924c880f00840fd85470f0e16743bc925a87cf195c3fa437783c225e2144c1730ee60a2435283b90cae0522144c77302e60a2432b832c85d71ddc3bd8e6c85131dcc1dc8e6d05d619443218649080e1bbc1f383c7067207f401081fb0f661ddc3b583692462053439f85450e0a438486e84451c8242348608e4321c619ac44287130e5623f4400820713ee0a241bb47b38c920f1c0fe90e50e0a1dc49184705874a27da175c6510c920f1c0b9864b03fa07fc382870105d61c1c58d87e70c221dc43e74773802e00743b983b91cda1df41b8473f8826105439f870113b91e860f581ef12951e361948e828eff07f410084330dc91dce0b986570e8f07bc514473f882e104c4c4470183fa07fc21a87008e7b17fc3e147338eea18da398c7db14611c8e8028f99052240320dbc5f7036d1c164f483b593b20bdc5064173840207ec0b983c70e0a0edc1b289c724060ed2382c17308561c144ce47118dfe02eca3f4705860a194432586430caa075c68046fd8df2147c16682cb1fad05ce3828173079e11221dac3b51cd91bee39189d882e71bec4ec87110dfa07fc10083e5076e07ec0cc8731002e066c01083b102e61ccc1468dad02fe3742399d5071b651cc6010814a8e231c442244723945a1b5c50f471187fe1144328864b0c8619544bc87f303c63402382c3bb138d1c0606382e88dfb00448df86fb87fe0fec18286510c96190c32a8d0103c625e237ad09921ba0a2c7d646dd885610048df46d98ca2192c32186551a010cb619681ef03c625a2196c97503c22822182c6570fe6005c2d083050b3a00840a78597065a1e243b886d90123497c0488187031a3c6a196c657138e0eec19646db929e074c4ce4085a46e021415d46d983fa005c010820102ea38140bc46578da6195c32880210caa007436c81990bd628340ea859d0b2e053c2a181b3079e1b6c4a989a103621b7236dc5eb004216740a781b30812165c4ec89f1129e17ac0d983cf0caa00842a181990ca200740d886db0dbb184c9f446db9326263c4cb86d70d791b664bc81e1141918be3f3862e8dab0f3c0d946d383d6283235bc5a126991a1e328864b0d0d1ace2d0852e8c5f005c01086130c5d1a1e3e786870f9519f6506867d14591ac632886432316102437692368d4b07f400b81fb1d1239b234ac7e70c591a463a5837a8d0f10dc385467d8fb228c232bc59d0b2e168432b867d0d0e005c32584850c864d3432a80210a86053c3f685e90f261a4402d884d0d2a19b46dd86888d231a1c321934d0caa00842a1814f0bd21e4c42686910d2b04ec09e89668d23005c3258485004236ec792901700de1a24315901f0c26122c0ba90211fee09a40c3900e8d13194400e862128b91a1e010884d12da2de40f0858d13f519f62ce85a10042213433e894103be25b233ec0210b3a21342d0801700d6195c3258597090a053c33e813d1e4a017449489310322078480783bb127919f649d81df12cd19b6792901f091a405a32bc59d0caa00842cb85430b421fb42f487930cae264c0cd86130b1a173c501866d03d62522336c651003a151c2644657944627bc00b864b090a00840a781b902ba05d4426897302723fda327c1970c16130ca004649804208040fd836506c61cf40a6464183321e4c20691be8c731dc41ca4393878e0e4a1bdc32906f5037e217827b05de066420483e506620ccc031809d0049036e28c8ab28117036c06f8f051e2a03c47c840898116022457e4633a75e29fa306c60d1e6a415c0c78ff88c1b18347938189202118360c181811ea918060ae8bec8bb3145456145a3802602aa2c6c42b0c26) (q (ReplayFast.packedGroup 6 0x9ec99d91c2918b2b040ef8b328b4f169c462435b8cde0d6a462cac103a62e12461c31310792266202884a8b4f0ccc1618cba852724343c78f7d24de169c1494895882a3172448c41b06f522363ee8cba86670ccc677450f8a1e229c6aa488191321e1c8e1487b8856069c437c7870d55219e8ef92ab013e0a143a3486183c62cca199c1ed15810a9621687e928f9018e8de82bb00c60ccc15246fb8fd21bea42dc0bb0f411b6641291870bd606643ca86110b4a156c98c880b0db252142e740e5826e039429648518dfe07ea425d17b109310c423180772721211ea4e832d23a121161ff942890871bfc28a9082907b109c1d786aa906b04bc02a81788fa71fcc9a847d18eae465a3afc4010fca1ec2343c4330ebe1f4a0ffc7950fa21a1c1e381ff0b9e1b148f3477f8856185c3bf82fe8f670a140e044f78c2e055c0e441b78f66235c27b81b69003027c012437388720dca29dc6170a7617c40cc81c3232e133c0ab83d726e91ffe05881fb84f207ea3fed1df065a4f023bdc6170eae070c3bd84ce8f674edc48a88008f4b51bc3bc880089ef13dc40047a38c2e0bfc21591d1293a1dfe196924c8ef7025c0ab4777a8da0bdc823453f8a7e05ac0a193ba8ee71d5c3ff454d8a9a49dc4214757818602fc0124747886a08040e045078e6210c42f881c1232e05a42df81270a0e1ac2398c0c305351c5608294228543069c21583ff033251bc2408fdd05420c7c1f2812b0401138636b84e08e2711e49eb400d8c320032358c133269511e606186b088970ffc21582d8847f10342fb844b036e08fc23c867910011c16142821a8e03013494c92f88df711f415746efa6064744a4e832d27ad1b6631085eb2782461c0cc87950b4a202c03946d3a93e1f8ca4d46b1817e04cc0d8468f8fce151a258c7ed09611a261e3917a8cfb203c970466b8812209c04e83030365195698187c915064912329c5eb0c2616743c991d1293a1fb49cf814f28de0de410646518fce494a325c43705bd19262f58409104e0cb40d94643915e153a320c6130bd618aa317c8b71159174e402850a89b7230c26d434d816e02d45ab42a385460d322e5c7210f49160621790a28a4b1f8c2f487810eea1ec41e38eec8a47014c8d24507824e4dec04044d3a3b6194a23dc3070d1d118e3098285249908360cc820d0b9d101e36887d528dd003621684010be600321f3c40903690f8e194946a878350dca5080e128dd0ed63f38386848f091c9b242cf8cee1b140144017802e0b3a1bbc0170e290dd600b87fc801b005c0064373802e172a196c01709a50c1600b847a8607005c1f142eb802e149216fc0170a0d037e00b80de85b3005c2e942c3802e1602093c017024d006600b8018806b005c01a42b9802e0dd2021c01700850a4600b83728513005c1814285802e0b7a13ec0170585092e00b82b88463005c1424223802e09f2108c0170495080600b823083ff005c1e041fd802e088a0f9c0170421074600b81f28327005c0c94157802e055a099c0170265026600b8098812b005c04a4093802e024a014c0170051009600b8024808b011498941738b6a4932042c7571491005e0b989c7010a074400b861b03fd05ce0b9808483f7108c8cd417382e6283200bc1d1138e0214144801703fa08040fd83050db210141b2877d04d90a260b98a0903ff05cc00b86b10e0a0a220e8c085002e0a420b9c0170d6205ca042c017010a07fc0b987b2810b0ddc4e38a0d07760ddc0428a0d002e05cc1fe8451089210ac3f98773129624b40e88928810b0b643bd801701090b6600b82d9010b02140b942d9802e1c041bb89c713be0cb43178305080e1b6432484030cfa0ed441e883485230bac3204021910a1bfc2d5401d880a13ba00bc6d30caa28343a38713138e283423186d305ea19443258315061e276438589e904f2105434480170df60084518866b0dfe248442b82d9016200741bb81c709dd007650681fb0a461fd405190bf05223efa00bc6d3061e1944325870b0c860c543778463004227a45068a2d07da005c00e8a310cd61bfc48e9185121a1fd41f387a306ee1b64390837080431a2498186510c961b4c187870b1492005c010877f0eae05e2344ca0d03aa2672318c40d0eed118e23186d30caa1cc4389867c88c7118c318468787aa170c3e846318da618c432ac319138d18c63ea80210caa1c1430886870eae16742a188450f2a1b4c312863103321a22422c6110c5617ac31847318ca2192c32186550e623402382c6510c96190c32a87051a0120fe9eb87f4907b273c4b4808d13fd20d64ef89cf142227fc13c83f70dae4b44a36482b87ee51b436b92ce8e0b1c1450646498c920c1236dc5d7286222aa369c94f0da6253c0f68a290db61fcc23e830490434a342e7473f886e1cfa167c7ef08020b3a40bc7ed27b11c5606580c9004a0b7c38a4815a63e488c9f6438b871e0e2c1f2453da4fe2132066c04f0a7a0332409c4b326c9203e31d84748a7b03440df853c901701ec27492449003103493647ff838607042da84ae8ffb067404c93088ff31f7c56781e116851f7e0e581d515d5194e3298fa685870eb416146318c620c12358c1ff0d610a9600082a488b3186422c422588520892011c515004511f61fd847c8e93066c3a4465b8cb64d020fbc48b03ed1f361d18e568eff) (ReplayFast.packedGroup 6 0x8ec01181e311f61f5c67087a3165123ee0f1884300460bfc05884230bfe08ec59486ff0f86248442b88fb10f60bd418c92cb172123ee215831710de1ad2421c23b055b075c5be423b8476319c11d82ad0dfb07b454644df83da24ba156c23b0046078c0eb8b0316ae185c3d194b708961dcc4b88c65187a31643c68c308477008c4bc81ed047610ac30b87a31b464934225816b055a1f54493847d024e053c9d642ad804625e411d82ad0f4607b426f88fb159a12dc54044df8c2e112c3d1877319f633b44878c88855b1e8c0f688430faa1f5c49281a706322fda11dc1d7171607b40eb802304761f544989427168d08ee0f6893112f20ab48e88097004650dc041949d0bee108c3c881d707fe17545a782790fde3ef42c89317284e4d445af884d01aa035c368823b003e0fbc19485150dfa137a156c1ed1262075c4c182ad1281260e0eb8b89004625e41ff831701424534a118b83003e1e345af83b70d560f4c8db8b4692f325e4011484385fe02c4421497983c607b4521897903c626063f7897fa84e2bca4bcc1ed03c625f417f80b11486078c59d88430faa509c4bc497d83ae25ee0f18ade92f31f5c57a4977913a256a4bac06716f125ce63389718fae31924b7c6d719f512861e99427094104de09b815289430ffc05090bb094125b62118791212125961fe895f862e508a4a8cac928da29fa4a7d2bb035d250e37f8b8a92832e24a368b4e872f0e5c1e4844c91e30c648c94089811229140468a80907f2c0c37f8b3a90270fac1f68c1a816b02d44a8451f8812147a07ec83f01b203f2076c51501d91c06204896481b7147406d435f87e2253a1a8c35f06a11a463f088f088c710c42314211883e08422ccc949248d105e20b8942893b127438042a587f60a9223dc27b08f50ade1288812856b094415a403b8fc200ea111c2b7044508460af8690810b06641084023810a1664011493b8fba3382468c415083231523bbc51519611b6e09d8c70810b07bc042463382ae49320b1c3eb02c514f61f6877681171cb493f814e810b1dec4a5853d0c3652dc31987d501161fd43b994b70c2e46a4042843927ae4c0c37c8da3016202fc0b581270d621b6c6468cb318de1e3465546db8bfa03b440288d10c3d18ce29e894b0c5a07b48d489410c6618b449d85930ee617fc4af8c4918861b6c615495f8bfe11524a0c53d129124ee0f694b71562324c6648773129231dc3c6859319711dce30b853f0ee6025c3ab8157038516be3c7872707460ca409e85ae8ee7185c29f877302ae1d5c2c3453d8a7a1dee0eb8b728a7b1e4c30b94b7129617dc8e8853d01161dec10683790f4914f68e8840d0bee24ec39683c311f614f249dc6170f2651bc2fb91d106f208343bd44ad83ae2daa045c1ed011623ec95b8a3923a212b241fcc4705f2303a319c8fb03de2a9c5578ab123a629e22c3d19707a624ec267408b8b32022a256c61b0a620c844a08632811728e48a788fb107e10344b6808a81fb257c17e8bfe811720fc07e88fb095a186c2988321011605ec01190ef14be1e1c3c187a504e603848ff44ad8046186c29888fb064253cc877416f8f0e1e0c13640fd8c2e066c3ea800f0046186c29888fb064247cc0b787f5081a17dc25680fd0116070c57b858726e912b606a861b0a620c84a798fdb218643ec1698a8c82df12b4042816f26f925b62fb8f45036920fe30d883e92d714f48e846338de653cc31990f892a32a3c05d8a5c8e831d043c5451f973e029c4a842e18dfa147a076c5fd2869039e74680e701fe03b478c423786864d4a06fc30905c208dc06f49698cde394a4b3c5b525f92596955893892c71a5c13940b5816a02dc5ac496197f21f5c5fb495d8fae3382028c051008e09ca092c63b0249256631f86470d7d255e0ce921292ab4f0c15f45a38b4601aa4a9c0b30ff5254615d93f305830b0433d82ba929f0ca409c8ee0929b2ab43ee8ac8929325243ed87dd19f5252e0f18b1c9293331c3eb8cc4928f01fc2e742fb85f62e8a4a1c41908262da2073d0fd1fbe039c7a749418a2a2ada36ec79504f61b7249fc40903651dbe364807f0991143627d850d09fd1d8e3b1876f06cd0d460008350927b02740ab47418c761d0249dc5b7010109ae1d9826a9273027401248fd8c2e23f247dc8fb126223ec4944935925224c2499cb8b0fae2e22498c1d714b124be0eb8a4a925b075c52a492b83ae29322ecc61b0bb124a630d92b4921f17f428a86da91f7185c47d88fd886a465c92680c902ad23ee47b840911f61e8c21581ed121e1f5422688fd055e249e56589258fae2b2248dc2bb057e19bc9d9490f921e1a94565490f85fe02c48c58a8d156e210e211884291fb185c215924d02d6368c0cd805f1a5247749d685b9069d23ee0f681ef155923e637c80848f1b0e8c3c648f783da23d60f18a42909b00540a7412b803604ac9ff42a18bee4f043c987ef1f7a1644150884d02524efa479c40b078520d641a82e891e31b9c0f948ed91da32ea477c7e10dce494c3a8863684971f8437383051d8a092c3aa93148ea31d44125471b8e3604c42a148ed8fb633ca472c42f28ed238e31f9384912b106444a48e19002477a46fc1790f7a04a49bc466b8bd619aa2d3c5a703d62b0246ec7d919e52316204884a8b4f169c46248d9a70205d246ac42907fa)))) (q (q (ReplayFast.packedGroup 6 0x37ec58a43718076338c01d837103de32c2229c50712e214da1b8c37100760ab4215837f293a47447de86150b22114c39492bb020a07021b8c03b03de32c401d895d0bfe008c1b8837f19b2326c2a487cd02be1d2c48f8c7d1006275c8d68cd686e3008c01d82ad06fe07b44ae8cd919c22adc2eb850711aa1cc44af8cd7183231443a78d5518fa24741d58371121a172a1bfc1e316510ab601d82ac86a315240af888084ff247c40191ac80c70d441408024807707bc03187d50046197401d827f06fe3774206946f0ff623b41e186d10e4252748e881350106175465b838d8a721ce42a8437f80c6197401d827f0eee1f5430d85990c6e1d0c92986f900461ac46b8861908721e540d085d5198a13b40af81ed27ae368c4a680b10ede02fc25b87c905ae17c46fc8345196e22b428a8c7484ff252c01dc65d0336018c3ea842b111a1e4c200803b034e370c7ee946f0ff652748e8867718961bc40e086c707ca0dfc1a9403b8046018c44686c10cba14243ea88a324a618dc34d861908021e4c215819b1ae200ec34888ef263609fc69e87af0e320e32451c6b50a111b0644684010cba10ac03187d50046078c0f6844d16660e7c1db83b11486230459d8b0709da1b04581488d8cba018c44686fb0faa370c1dd8960911b018c0f181ed0faa25fc521435d885a0d741c0465d8cba25f43bd842d00c6075c3ea83ff089a0eec5a3486f87fe2302358c88d19791976492806312fa21bc03180230d6219742ea87d50ff61c8420681d70b223ef45af8b831e2622b4436935104222d922b8c8b90ae122461fd93508d631ac403147d796761f5c59c46b183ae24ca2c3c15f02ba2d821b8c4050b160dc40938757036a16d42c345078e62141c05f81fd0d6204cc1e48127050a510a422d1e123591ce64bb88b28d830ca481a45cd83a21e2a28ac7271e25018e0f7806281fb03f4a7944b7881202842e642d98c3210e469093d681db057c448406383da018c16c81e30d82145407686ef163903b6011806305b21b0428a84b70bf64f5c05885d50eee187c46688a301da1be433244b7981612dc65e45158e72018c2fd930302aa4f5c05886190baa145430f88cd0fd2364492987430df237e239cc063004614240f186fb13062cd2360c2d90ef6018c152806312fa1b043f2838101151b06011865d03ae2d3c28a85fb03ae52ac5c4465d83ae2e122f7c15f02ba293a1c0c3ff085a06643ca87e528de52748e891ef058a0f0498d82a70bde0f941c090bc8a13186421c8da326064f5c0cd879508021b0416282d70cb90b6628482d9155a018c4a5840303ae02840d7837316e50b6628481d700c6008c4a584090e72169c5498a510872186437782d9155e1d3c554473980c6008c8a69437129e2d745b78b6d0e9e2dd2284c063004614241fe842d0f2a1ce40cc8845126a18649eb93031b4605e409786dd01991ce60f18a43062e233a284c0630e72142437d89348e73018c0eb81e30a1237ec51a45098a12018a2e6d30327ae02540d7403b88061e543f087390b9a1b9c370803a8e671e1c399494f81421024981914d129d233e1fe942a908b10b418b884491370c5c3554749850a4c0a284c3fd062e1fa46ce406383de018a1f3c5f70f261014284405f814210241f381af0e6216e40a1805f13c11d16201827b0e8a1d22284c739252e27841d686c7233e343a031c0630a121abe0f68aac86ef0ddc23d450980c614242ecc1ed15951426031850903da17640eb82a114b117660f686af0bfe17542ec861f119e24344a848818e965152357c1ed0bfe17542ec861f1102233448c8d5515191ab620086ac8a13018c47b420f83da290a031c20f00c6331c01189250d5e210c67985fb0baa30a428a84b70c3e33ec46785f723a2226c041850912b51abe46a83ff185212dc3568cfa80c7083c01185ff0d5e018c00f8cbb0a921d2c3e6815f123e31d440189d7235a32da031c6af041e1dec3bb87310bfe261c62380c70a6e018c0b48c0f024e52ac8e88cc48d5f083c01189890d5d210e21580a110764eb42da8da3245a4932357c5ff0baa007c42183ff0d5e25e24c4c1d7041e23544c4895f07fe26349a887ef131e12dc632498f8bfe261a4c6c5ff131d26261ff89890bfe261c5ab49798bfe261c62d495f818e25e241ec319107923561ff895e841f083c0f18b3a841f26344be894b03c6083c2fd85d509da210ea2d8548841f17ec0cd898716060c4410785370b8223544218e691671263e4c38bfe931b008c430498b9f7a1bca4c4c311284525e62189197038216d44bc49878baa145422a4985818e224c29b4983896e2be24bcc7310a0e05a4093900892e34aeca4e496b8fde1cb2493c1e303da28f247ec7d50c5a166212dc1ed124d008e12d88fd0045096e12d8934928307b452c408b881a17dc8e8949d0786022a3edcaad0fb62b2a497cb4f0dae2e22394cfbd0e5225aa437c1d7125d096e0f781d710dd018e2178199081209ec050830b00c6096a497cb730fb62e2a496c13528a121be5b9802308520c444be886f23e124960eb8b8a8477075c56f402380461a9411d490f83c6075c56c4843896e2bea11dc0230476243c42181e303ae07b45808b55150e1e8c3b98617296e314c6168971089630dc3c68c4c921f08ec67148438476210c0f68ab691f707b449648439086) (ReplayFast.packedGroup 6 0x3662095c0b902560d148c58370825702e41a280b903de31d409583bb05b104ae0f780b918ea0ffc252837123be027c2fa93c10a06186c09584d11b860eac3c1827111b64efc02a8129050a05e2281c705070736349df412ba59200041ff842b0336477c2fa8d2907064f0410e89670c7a14cc095850489a307bc05c8c75063e0d141d5c42b0d550d160f181ed146d0b660f68a6281730eac0f780b9054a0b641a2894a85b30a943b9894a817302e415283aa81730eac30c843903364f5c9818da305b23ac426881790172101451c44d1804608c451c440f881e25221d5c1ef03c60eac2688503085623c4579450389a21356431837089a30dc400e8b1c8757078c0f783ab0faa11f40f781e307560dc4268840f8be6103a268c1ef03c625241d5c6af07f60ccc2ec820f13ae10cc11885a7075635540f6891f100613b44508abc894b10cc01143ab88560eac5c6829a886717d49e0877f0369103e3ea872d12910f9e1d28c3c868b172c1a2438b85ee2bea1a5c7dd18c90cee3ea8d710b310a9e194841b1dde140a149c421285900b64678cbf1906055c67a88cd05260bd401683a704561a841f48cf719de10643a484d51942339c28382a6805b2334149802d05ea0e9c15383e918be105493884d5110a339c48c87131aaa33da149cc8302ae16643ea82f505260c5418788c92606494c31b8d7102aa1be43a18abf1846317c6508279118e21cc42b8d348527055c252423588f214ea016c8cf190600b40ab859905ea08d4185830f1c962e4c5f98bc717be2fd444683ef069508d601681570b321fd417a8bf1062a229c7258ef31de20a4c1d38c0d195e31146618cc1046a0fbca36827908460cea149c1571c9616641c58c1719ba32bc4098c4f11a20f9c13c8293110d0e2e0ab8e4b0b3233d41f985df0f4e245c40483e7197d0d2e2ef929c846b30344158cae835b0f249e3402d91aa198c46a88ed17e20c640ab83151c96229c18788fb11de2114981802d120e08d44478a49120e05a40b8861903361e541a5870b0d960e2c20785070a86530c0d68407880e06340c88f2a880f3d640c59012805b055c725861901b209c4964802d080e05c40b684331faa12fc66886350a2632fc1d38c7a805b3d648938fad223e431c887865f09a200b247dc73311a923be08693d691db04249eb48d5919a233e18c8bf09147013c917811a911b22345e344079146101c63948cd997e23260ea8b869057311466082791055229e18a86f291032284a0d873a908b04149eb415782ae2114a1b87ef0d6a220459b48a3874a0e9c6354845997e0a9ca1b81568f5f1bfc3d7477787de09e43bb439387920e4a108c60504221d2c0af8844911b0e9c5d74889a59213f23ddc4232931055e0ab8cbf0f762fc2440c1cb170d1ffe3ff819110d3061c79d47ff9eb6061482d47bb8fde509a3d9c4310f651e9636485008d0f074401444538be625aa203c3a3191d055e0ab8cdb29420a9a1f3c44524e21064631434ba68e1a1a0abc157054f078459b415798460fac2fb840d03aa2e1ca4e91d1026a020c1538ca1074a055c3ea87fb0e5a0f0c3908c8325760d2c29b840718bd055e1538ca103aa2e1c3778cf702ae33bc3a587cd02be18142a48c83123e275c40191ad19cd055e8e88097184608ac30b815718be070c30486ff0f761ffa153c1d5170e4744a4e840d09961e4c1f384310a0e114c0a78957054e1e923f2c3a50e911f8620685f728e608723ddc2f718451ebe39d88a70c651dde37f87ba8ec70d2c203c27905ee21a4432884f110e0a5c20381628eb303548c2474988322222219c4331d591ce622187388e071c0c881473988824372381c43d2261092e21b87e104951a4698d92388497092c2da94a30f9e1c0c348408b8fe2001c04580b3926e02ca398c5e90fe218aa363c7f30d8e11421dfc27905ee0efa38cc6d70e3251b2394cd9f28d91c66464891286770cec485450988723bb43ac85088d3711a4284464b881a192c3f386110e320f1c96a87cf0d361d9c98d88168e3317a43f391e70f6203843b3931b076918ce30184c30a26142a2b8c6170c650d763f2835c83a310bc11683b303a23a922afc55f0ae117c62f892e08db310144de8143024e06d2363c5e90ec91b062cb858c81171fb40454655a41e0db48bf45f188b61a7497b82ec8af3156c30885a50f2a06642f591870db24c6440585788a131f9c92986950bd6186421c87950ca912b649d8cb087031f546b8433380760ccc32e85f086670e0419983710076008c32e8509095a0d1620287950872186425b93031b464f5c5418361068a0a2416b92530ec62922284c65d0076142232ec3810bab0a941b84381870200ec2ea85f183de07b455345d58baa0dc437d8381007623ea2eac03b124e0e061b8803b004617541c086ef0fc2228c284c1ef03c62c521c0c5d506e200ec28483810959175619983710f2a00ec01182ad087218641bf93d703de1bec2ea85f10f921dbc332437f80760dfa30ac15f02ba2d8a284c03b121d0cce1b887950a120ab49eb8333080a278403e874886670dc415685090dde07b40f786190076008c30d861506662a545538ab90e9e112c55a461586e20ab428486ef03de00ec01185071bf617566568cb318de1d3c65545cba6064f5c0b48756895b07bc256450986e200ec0f781e3121e)) (q (ReplayFast.packedGroup 6 0x34c13e434d83de008c1a6833308024c0c9eb81b1085b04a43ab440181a61dea1a6c0d30d5d0d2e096814e858b008c2c840d38fd2008c162833310c611e406942c5926a008c32e81e303da290c9eb85f50ffa4c0a0edc30d075e1f1c73f40d381a6008c32e85f30ebe1e0416240d38256034c05c81d716bd034e011865d01a6218c0ed81e30d4a2cca0edc0230cba034c431842d0f2a15ac0f181db0e9e0d2c30c87e91ae2494ca138a530d921f242f68af08697008c0f1865d01a6218c11d41db8046078c32e80d310c62ce2069c1ed01a61bec47a40d38256034c49581db16bd034e01186a50b4e10043a789310fd2075c5c180230c36034c1a6834b1c763fa2200cb8903b62b220f8c975024107a601188630665008e0f6802283bb0ecc2e6402383d2077401187da83d307b40f8802309a21f540f484811261096e09e8b2e83e3008c53841e983ba008c12d41e7a54601aa0eec1dd03b607c42d7840103ce1bbc5b941e783ba079c0f88401163907762d780230faa16cc0ee81e914b2377452145b38802008c55645af8802008c0f6894c8803100437d84d183da008c47a440192521002207c04902e91006011893085e30cfc18f4165a5c246643238740807710ac7f7402385e21f5401d840102ca008c2f987b110c61e043ea844d085625f201dc03b05e2103c43184d0881f008c0b2c2f102ca1f541aed42717d900ee178803b10c61a940b2886080770bc4352816500763362178c1ef05e20dc420781e329422c72178c5af0faa186c31682f1078e0d7401145af83de059465d440f8c3605942d788fd081d16be35887dd19e10d762778b1a82cb1f541ae85af02ca11e6188842912fa509c460845107960ec44c2435d8256059423c85af0b6610043ea93510b5e16cc7de835d02ca078c59d84ed04222cba2d9c16506ba13460f187d686bb05942d7835d1bf625f21aec35d0256059423c435d86ba05944be435d82ca1f5431b925327ae4c0c3a186f901620554268835d03c613b21aec41b0bf618741ae45af82ca09f22a6c3c9257914de6a2829286f714e431984610c8622921aec35d06f5136e1c686da838348448b680530381121e74284da871b04e409e8b1686bb21cc43a8805117e37ca157ceef105a0a4a156d3b5242208a6029811682cb0ab40b2886306ba0dc20b2c2ad0a6e0ab4a5082ad0c6208a409587d5286e0f04a4e81350faa51bc8e880830da21fec3908ddd0d22059400f81dd16ae2d3c5af83a1055d05969138b7319620e340b28486871b0e3462142af87d24744a4e8083026a1d8a156c2ad10c6186c2cc82af0e26103a157c2ad10c6186c2cc822902560abc207c1d7081d12b60ea8cc4855f4c0c95d81b0855b0dc4256822902561f5415782ac895b00ec25644e38f1e1c9c2d9438b8e4e1532125c5b5036908a62d7838b29421f54a3787fb0cee103421b87950332386c271824b0e5e08a48629315247242f4a4e438b8faa0e2c43785d503ba103a2eac7d5071621bc3bd45ad8b5a142a2d7c7d510de252429bd4a106e10e2e30d86a106e21a843ea886f29421662006c0b903c615ac199838b0f2a186421c800d16721d3c59785ed03de14dc58e400d8716078c199800d03de2c721c5c0b903c62c0c59d85af0bae1d3c1c5859f165d16be05c81e303de2cec59c8b1d0f9a1ab427645379bf61f2426287e914a5020629b80810509018e30d8b1b00c62b4a0a2c4ef078e06c405181448b235284199458b92862d5a29fc6ff188d0d46302835087c717741f144a587fe12920e8c63f03a114562ee851488670ffc2194345868a30ba095c339025500ee265803a89bf0fcc2d741ff83fe1f2a269c4d308ed131e0dd9050843b471c10e448792b6525c14944558dae33121c5c45516450a6e37f8a8c85230e2c581428180c60a041998a3913ae0ce4095914f010a0a4426f85f90c32032c14d85a703de07b45588a9b1c1a2aa2140c33300c6007413ec1ef1295026e1e28b2880c70ce40958487054a0ce4095809b07f623dc25285fd0b4e275c03181ed15962af4706801e80c70edc0cd842907f60cac714827d0b16018a04dc33902560fec49a83b7291502260448ce281030a0406084c70136020229dd1890e0d133693e8e00852317d437b8290890f0edc243406387f610d40cd832b1c6a133403183648a67132475e43d987b20f9228ed20d26e514663be836885fb0bf45ca422785da0ba434982268a0b0a0c17744f78de24f742e743d987b220d226fc4350a7e080472384f6825702e40954289851206ba095c1d712f604ac152837103ae218c4a0412b83de075c30d914f025600ec5b5446b8c7e18ec3b040db88d6036a26ac15f003d05960b2801e88ab17fc28c8454823b048408e804700dd114e08e94330241103e5b987dd17110dfe05282be8697147452c434598620d141a5837f054a25ca1bfc59108a60dfa1a2c34b0172197426f801d06890d2e26a834b081e0dc21a5cc470696386c6ca837e89ab0ccc05c861b0256453a1a2c1d703c62b42095c01d163502e60f780b9068a30c426a85d50255135600e84d183c62c0a1a2c0b90df904ae01d8c408173134409580b9068a1fa4a138bb089a30d1405c812b09aa11e60f18b06828b141c23c81450382360c08c4345817207bc63a412b825602e40f783450df631d216cd2bb109a) (q (ReplayFast.packedGroup 6 0x1b2e216810510f510b621583ff035e06d42da8ded085a4932334c42b07fe19a40d781b50b6a37b404a924c8cd30ffc04b87150f6505ce0d781b5245a05ca0f6c1ed0cb900662158ded00324932281c0d9013a10ac33493c087b310ac1ff819907b237b4926812f00320f942dc93c087b310ac1ff85b50b82255c9e040df814e0364140809d085615c41ff81991272368c2da85c10c324f0429885170d961b6c223850304f6032c06f83d90e8d140e215857101b20354006850321f603ec7bc46dba386035400691208d9710ac2b8839f0322470c06a800d0a063de228bc517060d0d26194813906911b1e34286f321f11ac63ea828102551abe09293a687db0fb4a25420fa5c21eac4b140ab98b21c442764065841e01945af80ab190e0efc3608c74877f083c0558c8700ca2d7c32981e1160d0dee0588609077d02ae107859d0156320463f837b1912181429c806516be083c35782c318ea1f641a88c6d0862212c9c884090162300c3588a99239a0efc61846b18d5e083c0328b5f058607ac63a46af98fe2c1c0a9813b0d5e077c54c46af86f63224107806516be184c8e68c310d5e31b4218924d01aa1bfc2d0941320491abe0328b5f041e4734618837b191202ac64086ff11010dee0558c810bba083c0328b5f0c261e5421c87e724a61be49818da30d621c7454c81290a8e16843578c7d18f20dec58346b180ca2d7c10787e724a610e43ca86132606368c38e81290d5e077c58346af8c2617ac320820d10164de2032c06503962c1a348c31707fa1b1a006c00d1cc500b6006802c82af00340ab4685801a392a32fc00d14f519760068a9e8c8700345454639801a2ff2319c00d18c118c60068c3a8c5b0034651461f801a2aea30ec00d18ad186e0068ce88bff003467745fd801a30022fdc00d152d17ce0068c848bdb003453e45d9801a301a2ebc00d182d17560068c1c8b9b00345f545b3801a2e822d6c00d172515fe0068bf28ad300345fa447b801a2f7a212c00d14dd0dde0068ac486eb00346274307801a336a12fc00d194107c60068cde83b3003467c4167801a2b1a0a4c00d18c503e60068c24818f00346684065801a031c6018c830bd607540e98c75153215e41ff829919121094032862b1182183c6188c8101761c4437f815d18da0a4c213882f23e2215c17a92ca80cb003464181d500c9031e0068c832882074c54c40ab801a165c64140658fe631d2028c1d515c5008e0288ea1060e16b41e4822d085e008c2c982bf04be18e2011c307045a15a4055847b1d42014418385ad07fa10240328149018e14c407c8023018f031c2958b1a82932de406381d880cb11ec183822d091214bc08580648157014475083070b5a10241fe83c904f646dc23d822d06ea052424480ab02ce488431a825d258a444496b818d203d05260a480c703e105260a481d9004603e6064846280470f24116802300cb0ecc139402380ca097411692c5085e008c99c40ab80a23a8418385ad08120ff423d84890156031c07c4375860e15fa07cc51301f10cc60f081cb16e50ace58e81d515bd02ae05581e103be2ab2055c0ab1476144c51e40ab8a2e146c590405181560ddc1d980a1060e11ec94f804f00a21dc4342426b99a632a43ec8cd4815711ec183822d06620acc1358077020602aa198c3071d4211ec13d842f254a03141ba809906621b741f291c7266a08f22d6c27b1d7246f22b6c6030f8a247c4908803100a16b42b645af8c264e444d682ea8b2719bc99a437b82760dea2c8c7970f3200a2268c7e709a210da11dc5e9047510de21b8eec89a31d44a5244a5809a121223cc779245a0da2200c6030a7215ba0f6c00d03da30ea1b8c2f50dea0a341478f9c85cf19d4173434d8bd626f2199c00d166d0c1660c8c1518121ebc5ff42d989e211ca079cf4721b603cc7d142a1801a2ee45fa872917bd0a060068ed284fb00346114165a5c21a5c0b2423b8fda0c1211ac00d19e9083e0068c8283df4ee492683c715c907b60068ca30a1e32620f4c00d17e1078e3ec8b8a83af00345c3412b801a2b0a06dc00d18bd034e0068ce6817309e43d04081801a33da031ccbf001b07bc00640238eba3542006c1e30542034c0068b0700460a02006c20f001a08ec1158b33004610043e684ed00460204199400d8046075c00680b900c50036581823b080200340118d55123a24344558b330b262cba069c2a101b604ac0f480230b2207b41408a9901a60dc40f484a50b4e07b4011874f04fa1f3455e8479003d04ae06d877b0d5e08ac65d8023050231d415086af0ef60d34011874f0f9a32dc2838c9081b70a8426881e90256034c2c8842b094a02e42d383f30bf60dc40f682d91a3209f406d82351519036e2eb8023123a248c48688b50f4e187c368851101b516460f4893489a30d34357877b02560a846238023066613bc1e381b1014602e41f985d708461bfc39e891d121a1e9c36884d10a224d746a082192499134601184230dfe1cf449188b50bfa175c30f42a183da0a82162c3c724990a861508b3905420b144c08a42858b2c74150c2a1058a07a456442c5998a0a8616284d105420b1449a44d1858a2ab2240c3610e8911e61ff8866846b008c6aa4145846a051216cc42b0bea477c16c93c0801b008c006440181a62cea1a6c0d3198d09f656580d3869a) (ReplayFast.packedGroup 6 0x84416f42ff82561f3455082f987fe1f4a0b3c06502ce0bc60ea8aac82cf04ac1fd87f3076e0a94448844d15962a8421481cb1486275c2cb816715790b7e2ce8abc85b7165c09542c38586018c3f7823485871fcc3f68cc48573042c9eb42a18e9615b214fcf6f22c6123c89e429ba6064f5c21c91cd0c26066c2f482df293e1f8c96a85290c6e294c3b785850d86530c22c873729050a5e309827f8bd21fb4315424b8c2210e434d8da3046107c6610827d0b4207c45a781cb15f6074c0ea8a7f181e218c3f983ff0af221bc9a88305185107c613e8c2103e22bec0ef81e114fe07b460741f184fa167460f85390032194c6078c2703d629fc0fd8c290fb20d443a781f083f71a3c34d41f180ca226400f41ed903602c49cc81550fe616742d085970c26115c6108c151832130c289845f183d076630987ed0bd218ac3c985970f020ecc3b28817078e071c3e4807f09ce52b20e2c60504fe1f020e0c7f308f9069e09a83e282e70fd4403829682db003437541678536220456041498b2e2b0207cc63b1c4903de81b8fcd226103be902853a81bf30a44b78ce2819b24bc5be409b81362bea03ec15d02be2d9201ac3a306521c9c3d4401980320b0c01a8773005a21ea01ac57f00321a94161807d05021f5421580190c2e00d422587a3296e18b40ec861b0f1a17cc6c0856880fb0b0c14083ff003210cc06c82ff15ca16e401a842b0c2e49346d187a3296e0b0c0cc87d501be0b1c07b8a9d0d0a1bcc07785310a2e34a406690cd0d8e3edc0d7807d00d201ac1a984b304c60964133848922f2451488f847722ee00c4345881481ef07c407c890903b103be17c827c81d740340c58f4c81bf006416184330f460bfc07b82b8806b036421580190c2e49342258da305fe1e8c21982c307fe00d406f8069057201dc0d781c525760c4c81e87d501ed037e00c84330f460b0c06f887b01d61a1437984070efe01f606c85310a2e01f40778fb681ef03241ba863313ea18e2075c4470501037e06c80190856185c9268433058624f406f85311e11037e01a82c30612036a03ecf1101ee3dda01ac2c701b2006417f80b10856185c926844b08660b0c1ff81990c121bfc5448d2900fa06bc0da92bb0b720d3c224844d05ea1f540fd850f0bae36040e0401985e200d415085a70586052400c865d0c861d2c37f873b1102247c30f887113ae03b42fd4019829210ac17882a10b4e00d406f8a83151217e40aa82c301d61f5400c816d0c61006607587d50292006401a82a10b4e0b0c37f89450bb21f3444085fd13ae05ca0a4c2c308560bc4150803501be2a0c54486190101037e161930302ce0eac06f83bb0ad1037e16182f10032037c0b381a70faa00d40a48631128a17620b3c42b05e20a8492685b523ba0e0c98182c302ce111c06a800d0ffd05260a482a10b4e057c06f842b249a17e400c82c30e961f342a4891f100646b40b989d7128a17f20b9c9450ba9052615085a702be10ac92685f926060bc4161814902db1d2c3e68549068a247c4eb8803235a18720b3c0df01d70b0c14040df88564efc058930300320bc401a82a10b4e0b0c1ff865d0bda190c0b382db04f21d2c3ea94870f410066150918b05e200d421582c307fe03ac224831302da2a0c21282c307fe05cc094801901be092a0b9c503275903ae150918b05e203ac1ff842b006a05cc04e82a105e20b0c0f6832d108e013c9e0850306ee24e438085d10cba190c1ec861f083609dc26f83b70bf507b61ff842b006a05cc150918b05e20b0c6f693d70b6a4f040948327053e069c3ea81ed01be0b6e17880350542169c161864305b6059c37f89d708f50c9e1ff842b006a05cc15082f11bda16d49e081290b824f5c1cf85a7058606641f2832701be00340408e910cb90bc616182f1061a07a22bfc2c3025505ce0da81730b6a368a178c3ab076e0bc223dc8810c3d0bc60d387d5006a0a842d382c303421bec04080650f9a13b216dc65d0bf61f340b341c188f6143c2d94035885600d498182a105860ffc0e0918b05b60bc43ea808101b609f44a2812a85e30bc422742db806a4efc215924d0b6a477403b83ff04020f6416d9422838300d40b6d3bf085649342da91dd00ee0a841ff8ae501d6080413d83d881d70b0c215924d07fe4efc2da8ae523ba3ac406f812a80f33de40c29076806b0a841ff816d006a37b42da85c123ba4f04142807913c24aec075859f00d503ae1ff816d006a37b42e085b523ba4f04142807913c24aec0b4893911c2262c0b4816d11c20b0c01a83ff1bda16d48ee89390b824f04142807913c24aec0758fbd0d0903ae1ff842b054205b40cc80351bda17042da91dd27820a1403c83e511fe278495d816911c20b0c07581910b3e070488a40eb8a623c5c7bb80eb025500d60b4816d11c20b0c4238035275a24e497483b10d0a1bcc2034035876200d416188c303d100d62bf832d05420b0c01a805b03224204095403585860a840b4816d11c2211c01a83ff0afe10ac22686f30d0a11242d68517025516b67bb8069049a4aec3b6852c8aff05b4150816911c20b0c298442d9f0e064489642a18cd20a8436593be854310b442188630586055c3658ded27ae16d49e081290436380c36d81130756069c3ea83bb0afe173415085ac8db7055c08f831101aa003434286f322d5))))) (q (q (q (ReplayFast.packedGroup 6 0x510400186f9056619440a381e1107d00fe314881d070d00be3468ba28007168418b944107860c5401782a90616345401f80030556165c9c181f711da0aca155d441062e23bc15942a9805e510418b87e724a60aca14fcd15007f16849b0402f807e184c017429da8820aca01fc03f061603540019441062e0a747b2818b030a4074832812905520a7c1e142a98912504c89e429d807e0c2c06a800328820c5c2d083c3227a12242cb93b4807f0c2c06a9441062a0c5c01f8115053a0aa42d083c309160aac8949007222d0aae0c392eb20f6401c83642a9a24206340c3902f20ee04a4975829f8b36053214ec03f022a0c2c06a829d0b2e16849da9158853b00fc18580d528820c5418b85a10786122c84a878922c500fe18580d528820c5c01f829d053e16841e1429f891612343c48f80853b1ffc14e8489091a504c7b7429da8820c5c1e1859b0ffe0a740c5819124ae405214ec7ff1eb6063492b8f2c807f0c2c06a800328820c5c01f82a9053a14ac1e1429d8ffe122414f921700f23d6c0c68f2d0b3a495a03cc191222d00fe18583152882000c06a829d062e0a1c1558f7900f2433c0c5902f007e1224a099158807f00fc06c83c30b360d5c24d847685570c2c06a800328820c5418b810d0a560aac1c783c396460784654438f8f120a7e90d829e8557070c3fc429da43e0a7414f923500aa1e243ff429d853a4b8c03c810d0a564f1214ec7ff28f60e3c14e82a99ef20644890429d821a14ac2b241bf894e4ed20a3c53f198d000e001802fa8820c5418b87f88007000c089810d0a5214ac9c8922125ce0d42015c5a108e1000e2ce80030b4211ca001c1470c26510418a830b050e036426580a50a8e0f0c3c18119017e030c15486590c763454374846f08da0db41a8846305d615c49268787080e11e4036829d201e000c0df802f00563c1a154c59d0d6d0a76036900f037e0a740c88f28853b234c41b88eb0cb640920dfc1911e39051e309819b062a0004155829d05521a0485a83c3023202fc061875706aa06fc0a386b68787042499281c286a30f1c6ac41f786a218d40fb845c8757232c68543839e463c9c2458f288663072c58442b386620aca1bdc18703223ce21bbc61502b62dea1bacb2b164e2c944408b0a837b2dcc66384210c1602ec0de86ff1aed0d7e0f18b8886a318d489c848d1ed50d3e40e9383070d0d166238b731976331c3888c90864f1d5c9dc43098176481c14943078b6e4e82182c5e708ae35042df944c85bf0c540f4416d8e721c0a055c1d503a604ac0b680ab00c6149c0f440ab85be02ac0e9812b03aa0a64178c59719750b7e05581cb05be0ccc2cb8b3285bf072c0b681d501560b7c0e9812b0a4e2fb40e5816d03aa02ac16f81d30256149c17885eb03d10bc6a3381e885bf2c740318cbb0bd6519a0b6c0ab03aa05b465d81d50b2e018a0b6c0ab03a604ac0e587f30faa17fc19983b702da226c18b80a107a646dc0f4416d8d4a02041fd83b7291600840a485df02ae1a1413e83f702d902ae0e9812b03aa072c01080ab0faa0b7c178833313ae034c15280811c22097c41e81e885e31fcc16fc7d50c0e065c58e806313ae510465b8c0f0a72176c161878f10fd02ae0e9812b03aa072c17880ab05be0524182939f19890c160a483fb1122230427683050af217ac4b58cfb0e223192182cb390bd225aa178c9d706662c7414c85e507f62244460931909da2c0c3888b3a8157034c65b8b2f0af20fec44888c1015633b216fc0210bbe1e3c0ae819705bd0086183802119620c14671830907f60bc466c832716fa0edc3f99351089a326c214871118a10c9e1848021196207041834309804232c418387f306122df40328327068a074c0954345804232c41828ce303962ca41ff8197060e0a64315860f19b251044378c1918a21ddc9a88c9a864f0c1c2f581cb16510c260108cb1061204aca138be086130084658801903be2ca2182c02119620c1c3b4855b0af233843a18b2906124e640aa830500ca077c0958299263216142f28cd919ae180c28a862f23590c261838021196215e459481cb16f90c1601082a51961008601082ff83d604aa010c1e100410bc62cb830680432ca40108ce3060e07ec178402180420bc60ea8b7c804300840f08b2880430c1c8e68c51288230641788021193610c41bd939085e30c1c3ec865319c100861d28307239a3144a208c1904f20bdc1f584190042111216fc5390c16130c45d840085b74b848cc869d0769096ea6184c882cf096c032414982ae08d2095c12b02ce29640a48ac9040a194c52142058256059c52c8149159208142b5858d03c22ab2102c2db158107163f683c2829304ac0b38a5902922ab40e287d915961a54560843908d21e54309859d27ae4c0c55e80b102aa08142f382d50f921444260845e840b04ac0b38a5902922ab40e287d915961f542849262838b0524556926305b62b0409581c500ca1d3c16f41c585b62b040a48aad02ce296409588990496275c5508acb157a1d2c0af81c482930814032816714b204ac9cc81550b3a2af40a48aa1296e2b0428a88ad116e10020a4c20500ca04ac0b38a590b3a2af4393801914860d7c435889f0a2a0522102c16714b20704095416785e204ac0b38acb0af208120b3c20505b62b040b3812b07fe0bfc3ea93511542) (ReplayFast.packedGroup 6 0x1684063420f82ae106c35c8597273e16840a980c7071e04e49da820e8273059c09c42c382a6059c15542af96e6057465d42ab818e069c8d2866c827f51bc09f40398072031a154c67924e90a9e482937305d10a3e21a920d086617c41b68db88513465c92687c901520cb436a40a9950602a2140c2f301fe3e7c1468fb281ff0a2c14790a681e303fc0788faa84fb4444a59910884ef381c5a44225875a2d22004c00923f207de25f81f7018d018e0f58062840b118406341ed8aea16a42b941d78a72130c301855e818f031c0eb413fa3d2054a063c0c70fe62de410282990d82184c31586b50a8e17940e081ed19a608945918ccd00ca04fc6654205844a2c8c0ef820484d73e4c006425f8fe6003211ac7f129361cc2115c0f911c61d820ebc1d7195108960eb8b79003232a210fc59d001907a6191866b0649076e2cb800c83af003421d8b7903ae0f0c32981fb19a63354135859d0b2e33346678e110e9e325444c83be83af07ac55941af8c221fac22b41a9a5c2191c3228170834f0e0c0d390190922406a0d3c48f091a40aa0b8d2110026005439541638e1e3fe209cc139203d05860bb8049076601ba09cc139204105265b781cb163104e6245901681db3c2409540db89921b2428240d38b1e11ca050c60f0019026600d8405046249fc1444081a39a003202fd2ef213500ee05d87bb0f4221643a188310a6d00b6981804f27ad0036006843b005a052409c402d805a09f402f825f0076075c0ad841d032e003406983290f1e0204140812b03960ccc43782af01b502063c780d3005a09f41f7805f04be00ec0eb841d032e003419487d503b6072c095833310c60084a36890b10f209e406d822503d100b60b1803b03ae00b40e58332805b00b43ea805f04be034c1d180a0805b00ec0eb800d01a60ce4140812b005a072c19984a123e100ee0068081050200ec09586b504f9020604087e9001900ee040800d00320ccc0ca805f04be034c1d182810c6e04ac3a1814900761a843c782a701b5020600680810faa0a04095942703d1020602f825f0102107c3c880d3001a006419983f1032a10ac19483390f9a17fc30b80ed01b6355448e88650fee25b41a4827704fa080c1fe81db249a368c095816b013200b415d40ed8102034c02f825f0f9a17fc1158162801b034c02f825f001a036c0ed812b061603b404081a90f9a08ac2ff40ed801a036c0ed812b0d420c2a006c063001a07540eb80ed0352058c02f825f01a60e8c0b040ed801a017c12f806301a60e8c07681db0256055c47e816183c20582076c0ed02c7076c09540ed896e0aa2006c06301a60ce413e81d503ae05c400680ed0faa0a0409581e106664c0c0d88713257503b6031805f04be034c13e82f703aa075c00684390c32104c1d18163110a215443681af0bfe03b43a18a490df2069a0d7c88510aa018c02f825f04fa0bdc0ea81d7001a10e430c841311f2069e4f392ca801b018c02f825f01a60bdc13c82c707d20e8c04081a902c6221400685aa82e309f401081710102069c0d4c6b102ae16620d3c06300be097c06982f704f20e8c29e8149105204aa0b8c02100c6017c12f80d304fa0bdc0ea81d7074605c429e81e1046a1bbc199417181a60ce43ea82810256055c34286f30629034e02f825f00ca076c095814902e2018c1d281e103aa0ccc0eb8199080a00743b9802101a61e54350861926064f5c21c84b701b6368c541827d06aa14f416b87d524a5034e032817100c6078419981db025607540eb87730bfe275c069815700be097c04085991c2105c603281db02560aac0eb842b11e207a201dc05f04be05540ad815f03ae00ec2ff4161866602860a4805f04be02848a68409035e069c069413982560b0c140405f83b604ac0ab814900be019409c806303c2075419981d7296e141c2ff80d306761d3a09cc1db0256052402f806507e600b43c78171084e11444b287e902c21aac3ea827d0102036c1998423032a04e42f180d5001a355448e8823121a3bbc0d483f923420a3c19e90de83b7077c0f592b506660064031405f82ae076c03181e103aa0ccc0eb85cb003a257c02f8599062d076e0a4878f02e2109c0ed8891232225943f480db0faa0bd413e8081084609e41fb82ab03ae006400683331aaa065448e89210fee215c3b6821e8557072c0558863066505c615582df0762018c0b88157029216641d6806503c20ccc28394b701a61d3c2ff42df87620c2a0b8c1710762018a0b8c171055704ac3c3828082e30aac98183810292055c21d838902e20e1431b85ff05be01943a780d30a0e0aa2219d20d241d10960c2818b1fed10862ce847287c710a41888451077647c48e693f686ef0ddc30a8c96875f0614795421d80e6054a0b0c16103d1076e1f183b10622239a0b0c21d03b6058210ec3af267d05861d7822d07c6058421483110892470c1e594770ed60874136441b8bd2055a1f1c3b106220f8c228440186e238b21f1c7f307c50fd60108b950dae2fda1f1c42f29160f241ca822d03d10f6655481e1147d0e3626d838d1609059e032813902cd0e46953812a871f11c48da839086e717ac3248af6862f1a1437987f5001a1d6218ac02d062a0dcc8064315805a063439990dc85bf119c3fa400380060b7a185c063055707540eb42a983c20cca001c30b062e)) (q (ReplayFast.packedGroup 6 0x4ee40e3919707ae0784607808d03b6071416d410581ca0034309859d020a09fc0f080e502fa008404685e10102002417a8c47196e0b0c13c813a85b7000c0be86f301020354004814705863eea0bec0e5001a020400485e70a520b542cb859d02fa0b3e218939103b302fc231417d83c204266488147196e32ec4408cc6820b0034001831481cb000c078800d0c26066c18580e50bce14a422b87d5001e042408281b1003a028ca50941304321434167935d098a0d6a084c00d0c26039422b87d505b6020400482f50b2e2c0c58e8b3b16660fac3f2803b09da02c49c540e5801a165c16d830b01ca2cec0048b1d01022c0c18b800d00061674084817d0692076406a806502a6059c41f83a7202905f60108b2f040a1bcc1e28b390fb214f40c884731ec5042618580e5001a167459780091666008404083170c26042408a826304b201849dc81c7052e495c1e28b3902fa1af403240e5801a184c2f580e50c8204142ce878308e6504c0fb8109021e133a16dc00d11de0b6a167c105001a13bc0d8801d05be071a082c00d2772195c0828688838b184c0cd85e90fda07148f387b101c21cbc1678fd085fb06447bc42db810223b432885a105b6198c68a82fa85bf042410c81f68597002415942c38012000c14fc29f181d0a8e151818b02fe3ce2151c3af1ff90a7e22a8020851f1264069848484f712e49b3852c847b01c47844201a6aa00320e4c5e70c560c1c6a083f123d9040633781f681f74ac409540f183b607c2065c3c72689029e36f881680c7029c06c80630cbe297c46281eb03be2baa031c06303d6077c149866b163903261a09030814f0c2c16582df019603241de800d043e0b2c06582c3014e017406c82f5020207ac78481df08e63d8403b80f1080a165c1b980f50b4e161c79a40f58f0e1902078cb17040a2c52065d363014f029c00640c981f604047aa40a7814e0a4c8c59248814f0a4c14f827b05ea184c053843511260722053c29f05ea0a4c16f82cb0192032c0538481077a03ec07a8f0a814f0a7c10080a705ea0a4c21a86130bce13a4279823d2365029e149829f04f60b7c16582f50586029c924819b019210d4065828f01e20a8c16b9110854709ec1de82a30806463c1b086e90dba0bf417d40f181e212041de42fd91522bbc8e542fb83ee16749a640a78a3e029c07842df97920e945dd42d397660e8c5d442cb81b201c2161c0fb01d2040478a421180f6084214fc2fb17910a4e17e8bc8842313a426441b98b1e00320d7c52b0019058e9da845b023d039600685eb0c26044c08684ce80771824428400985a60c64006800305ea1fcc2cb81f10012151c0d782790fe6039421383b126a20f245a3803b17f1039613c80e50525002600682990b2e1fcc1698319001219042bc82f9003e03965a382df17f1002600682990042000c2cb87f30b3a168418c8009021e04240de827d08e6206c0a680e507f60edc6d58e0a81cb059c0b18601168d002600682990b3a165c2d083190006039423992b9242200240fb82cb05850396006859d0b4211cc00683110632168414c87f30b2e084400181190372116c2ce82d303ee039423e80c30585039637980cd01c906e622d859d0372228c23981f7053e1e240e585a5107e1ffa072c29f0f121dc42d28407128603943ff4211801a001c39086ad0b2e0d2436087690b3a0b4c18c800305ea07c40328279052608446728b8319da1d2c42d4293993e329c5b2815d052508461f7821106462e2a108c21117d90b4e18c831117450b2e3f983b70efa4cca164c2d305960b34164904c85973f041658fc687e732440ad8b7285a7412c82982d31f850ca61948cba87e316742d0891487d309e4149c29328f21eea1f2d2a311b102de0af80b716a105ce1c29144827704ec0b943c380561b4c32543bf86be2dca063c493018d0e3e24a80c68717123c06343898a42031a1c2c513018d0e0e24680c68703122c063437f8922031a1bcc5db07150a9e90682a6844b0cac1124099802a026202fc68b00bd00fe24f803e8613182c18442db83b60b6a1b1c00306fd074632681d086ab162438d4349a73e003219ec3a7074a2e9a19dc17f031a415a199c5eb20110ca646e8cf086470ca41d1815b027a3b94149431d81ae053218bc31d00060c8a18ac59703e105f66b6836308fe4a4c0be4287850e2224200430b8b420032180c59d0c4a18848f140dd851a199c164830110be2174474870d01b90bfe13d83fd08520f92179c2ff028d052e00c859705f205da072c12902ee0be4072814a85bf1c445f6405d80ba031a16bc51b018d03ce2f3800c81e303cc0788f4a853b19343628820841f06640cd92648057055c015820f053908ee0c681871ff500ae20d840b0056055c31491e70dc21884294823b00060444984810b0f264e440e184310b2e09f4541853284fb01246c1939302e908ee13e823b02ae00ac294841b0006102c3c986290c42479c3d886d10dc2004403f85cf09b21c5c9468543025a024213ec59702ad08ee20d840b0ec901fe1bc84c900fe045a107c69102ad06f600a806e834f09f406340378b16057401b40d78036005406b4139988e0abc0de402b8816106c3b28157273e1fb447994410962102c2cb94490dce08ec001820f0efa510401581530272168406393b500da069a09cc1530272) (q (ReplayFast.packedGroup 6 0xbe00685eb013a212c8bd81b3005e07d413293b8805f0034001809d0032212c1de84ef0102023c05d802f0ca602f2017c08101aa000c01790de817703541de82d3028e437a04ec003001a023c10a8019078e071c206865701ee0ef404e80cb01760b4c08386f308022e3a07bc1d9038d032e2068003077a027405d810b0de602f41fa90dc817b1bcc0c8810d1e9902ee00180bb024206ac05e8191031a3c7a05ecf470316402a05dc1f504ca4de204ec0030a52028c0d882650241023e0068827013a10242f581b305d610e400c918b0cd6023c0f58bc317322f342878827013a10242f581b305d610e400c865309f1023ea20812a8063179c1be401b801a006c01884bb0d260b9c25181110216021c13482550f061a4c04386bb000616742cb877d02ae4ab440693b9019e023c38391c901aa1b2411382e301960f448bd830106d603dc39c8329071a161c7fe408f810e1a4c35d92ad101a13449a3870b0d921dc42ce81db0006033c77683d1078e45ec180836b01ee1ce41c69022810f1a4c35f88a912021dc40f1401b8062003440685290216033c2cb86210c4a09f400d8131276101d6234800c806306bc04384a3021600c47f18003094643cc8648049022201d4a17916126ee3ecc12290a680eb128c8649161094602f488a40418a520032018c08700920444085800301b21a7c123828b017600c48758faf2142095c88740318006091c34f828b0092128c088810b01b23f8c8798fb3214e03fc88a803100ea503421e88371072092440c8877058e023c0c6924f0b620684811836f00824b5a05dc003057e43fc8a58fb91fd6003485c86292302110c05d824127210a2e128941481770a2c00180d908a22d2c05d8248810f128c088810b010e012c34f8811035e000c7f1906b03763ecc8798247057e03fc59e818704a24452043c1110216000c06c91611fc643cc7d990c9010e41aa13fc003024108fe89d91610702455a101c3890041035e7bc80d7228d055e0ab862927b107ee83a81851eed078e1c384371a29039689d83831ed900d610283852292110c874400981ca2e1432985eb107630840728b85003232ec0408c5b05ee002444a859d19ca33c41948035066e019201ac00901ca2e1400c832919e232ec2f5883b184200d497a40e581ca075465d40e58fe60d7201ac0830146008438c8c5b03aa02045c2400983f62e140048065003a02aa004c579197617ac41d8c2107d60f0c678859d05aa11a46728529193e04f42ee80210dae00d2001c00303b6002465d81d503b6000c0728b848293076c65d4139829207540f08ada822704e4089838307023d5a09cd10b1eaa0e2c88e4119856604568e886f282273d441bf910c821f41cc1c190608203061483c40d787064562028c5eb0db1000e00180d701560142033c5a100cd03e600680f90c761ada07cc5a125c1035e001801d0405019e27e91ed01f2238c26292e1020200a2005c7890a31000e02881d5000600240f14003847e01440068009022607540ae856b01ca17ac001800b058614a40e482d50faa04e2001c00d0bd6002418b80e500061bcc07c8529014606c416a8709028e035c0338483111641b206bc0e5001a046406b878480170034028815d0ad6039400587e708d216841a7817720d5002e10f800d001208fc18b805103aa05742b580e50b42002c0a380d520fa3e140bb92bb0322062c1d9901280170034072810f022a099c9bc888b20ea41e41c09063001641aa11fc051001a07542ce806504fe00240288113095a08fc006874f0d7a1f540e482c284ff0c3c00487df00a1080e07282ca83c7072c58e41138406078c2b5811300a20574004800305ea09fc18781cb15f60fa457f427f801203943fc423f801232da101c1e30ad6044c006805102ba03940048203047e11a410f817702a60e342928ff2847f078c0048cc6840701442b5811303c6080c0048cc70746002400684690661080e00481cb1609078e0ea8051856201440f1820301ca15ac5c48113801a1fb4a5894a123a24cc4a4e83c1047e044c087884d23ee1df40fb420381ca2b7a0f1c2b101ca2b7c00180e50f3601440f180cd00ca1af410f8b8283c700342f580e50a520b545c5800d03921f542f5852905aa000c3cd827f180a039417a84190c0a01941d38445110a24643e1829d168d0146072800916e60d2415880e5001a014416f832b08d20c440f18adf06920394001800d05ea00744eb834d080a4bd40668b83026a020c29c85dd1efa244448988b1109e15442a7872106ca080c14a8b4d0b420812188c0e517110b7e02883490ad60394001817705be2b845b3801d074a057c06686f320b10b7e2b580e502ee0d24001800d05ea2b7c2f5801d13ae4bd406686f31706044c08785dd05aa105c0f1837b07d9014616f800907720c5c1d6839f06920394001800d05ea16743c38775170610dc2ee841703c60fb40668b65003a384402842df81ca0d245c442db840a418a158c1e104fd0a7618780e50b15072629480a3039109fe072800916e509e67ba838322850416082915a82fb0e041c58f7a82e345dc1c18f7e82770e041c58f76821b007c1d082b080270a7400a8013099213da057d21108b64b8400981190c8e1914057819902e1041689f83831ee103960be802100120394006861300060414089810d11de) (ReplayFast.packedGroup 6 0x75e3f6800c836b1f9c00641b38c5600320d5c62700190696312800c832b17ac0064143870a0082099c0c5274d03be7a4838b21cd0316070802b024901fe362807e81831a5c97b836d05d902fe00685e70d2606948c4870a815f00342f3869301dd025600680af08d20252057c21f001a0bc42b5800d059e02040844095815e33140ed8094815f0a6c0064095801a194400693d7017e00b498187950c26066c04a8179015e04c458e85eb0362096c10640af801a4c0c0aa81950c2632ec3f3859d0c6e115c65b874303ae0082028c00d01022dcc30581970a5200842618143018a041c060805126f247440998065026a331465b85df015e165c0044143801a51046078529004214ac0018143022247448bd84550de60f1c1e582ef0842006a0a1c00d0a5214ac210800d0006045c041808116e6182c0cb8529004214ac2888129801a130c2cb859d0be232ec65b85390bb608142434097801a18441e394a8807b04a40954001801a0f5c3148097000200f409580030216113c9c882b2807b00340008097061618a41eb80d900e23b3c9534001801a00f404b859d02a60c2c000805d02850006006830b0c520004095800f07ae1e4c3ca8003089e13e2000c00d007a025c2ce8153061600043cc83dd0b8e024c095800304de4bdc0a1818b1b79050e0b38d0c807b003404b862900020f842e083d70f260f742cb859d0b4251f41b593370722000c22b921102860e7415d86f3007a07c20a1cd27001e1e4c3ca819109f20ee47374097801a18a41eb809728fa00342dc81b30286165c0da85a1001e1e4c3ca81ab077e13bc05541b5801a17041eb884b249a368c0bc41ab801e1e4c3ca817b8256074c1df4097801a167400685a1001a16e40d9884d0b2e48442dc81b3012e4aec4268eeb02f5006600c812a82f7084c6934097801a16e40da81b30c520f5c3c987950006025c29591f102f6003c2cb83bf0b3a0ca442692bb02ba48446f140738b9e01cc1a541a1801a003c3ea81f881cf04ac27c80e682d75114006415180ba04aa0a2c6b3001902de0f58586816b1a74059d20f00060134114408b8ea63a9200cc1d3061600340ed8579016600640a2808b05f203642d38177016a01f43f98f40816b05dc18680d90b4e4d6c06a858b0fe63fc405b90848117003418581db028a0c34189808b01b2169c2bc80b307fe00643ea833f029601f400f815126b603542c58fc70b3a02d44408b8282a301f40a8876704563cf479c879d171105466d48b8a828b00645a340ff8f123d040c38f5c81670684006408b8692036407f80b30fde00348e8808b28de13cc356814508520c7ca4e85f707fe1ec41a98563046a183c2de86df0cee21342d08093242201ac17d41458bee0ffc3d8878128e9022e06c808b001904a60e9858a81ff1fbc4a940b38fde17dc1ff80b30f6103de001852901461bdc22940f5840604aa068c27922bd032e0c881871eea4e1c83840bda66e01aa05cc1990f2a05dc2c2857b0f961f3ca0484ae815f14e4271409f8006114204ec661040d02661c2901880770bdc01d80b90faa220a031c43d00c5023e88d806988864364031c44121ed015e1028378805f1eac13d4013801a004c047918b0c2617d40cc8069005e45ec0d9809f05d605ec1e880630462275c04c809d0c8203d402b827709ea13ac70385950a861c5c947405780ae4ee402980bc80af015c05e409d8026462c0478063046200642fa802f036645ec04f830314be0c6c17584390c52526c04e93b900ae03da04ec0130bea462c047802f22f6027c0d982eb00c608c4314949b00320c0c52f831b0872014c07b4063802617d4017808f036645ec04f830303b24ee4068859d109900be009808f00d2462c30985f5078e0f2c1e781c71b464934017880101763ac40b5820d0c8213ac0a882a7017900be009808f003200bc031812a805f004c1e38405274a184c9268129013a368c01780ed0e3902762028013274a0f1c309924d0252032c20681c70796023c034918b0bea00642cb809c811f14a4277814503620f1c37b82ea802700340578405003206642f5917b069a092c4eb8143011e000c02887732882025c3ab832702f609f408f808101aa01540018613015a004c31491eb09f20b82056c0811745023e0578899080a45ec2f58199011e03fc57280ad0f7a4e4403d83d70af506862d0805c82a300640f440c3867a0b4a057c00d0c2617ac0a880af22f64de426783c7017e0baa057c00d0bd6212405781f5038e4ee413281b2815f06840d5800d02a2025c0bd85eb0c26023c0f180c3020e07f432085970b421e0c057847303ed078e9dc81d98b3a4aea0d0c00d02a2025c0bd88490bd6184c0d983c7038e15c408387c90c82132431e864526e616843c182fa82f717ac1eb83cf05d606ca0a8c00d0d360542072c0e522ad054600c808f02a20a4c095415182a2023c00680ff0bd6184c0e384cf109606cc57b817b24fe05e42c78ede82a3023c00680ff256e00ba07fc5eb0c2607ba05dc5eb0c2620042748849025205ac0f28288805f00bc0478019017603b419280fe821b2f140f58a6c81ff00648e8921b01ef13e487b40ed8c520032065c14f0ab216ba05dc00d005e01a40478019017502f63c181f681770c94076409d89fa13ec26282431a3207dc192851c80d305449dc804700d1)))) (q (q (ReplayFast.packedGroup 6 0xc09982bf0502303a039c1e5034a06bc03982110c8a01ec0ed92e080f701cc10886450c7a0104a048003022201fc15881af01d600e403981af02220ac40768003008201fca0482110c7a191407580ef00f602e418f815509821444103844301b602545b98309188d03be8b4914307163dd206dc04100e65024108864501da02e410385c500f6110c0a3809503fe0be205cc207022201cc0768003008201fc15881af22de5024108863d0c8a03ac8b580db088601ec0838147012a311c1598159059a02e41f98fc481b703bc87f407b80060444020807f2812084431e864501d603b4366807b0562041c0d7808110a6099406d83c7085e479c1df81db043e05dc0dd40eb81da04440418041035e144400186bf0efa0b7c0ed821f0f121dc43d6828901d645bc071842d02da0ca4662878f0f3e042409f87b9196e020465a85390c9e0efa084d12b03223e12075c10700060be4040820d027e10c4117810880e70c3c18a8073022206bc00180ed03b61e243b8877d262211443d6831b0c7e191c3268541053a1afc38380eb027e45c41178cc5048206447c2879d1f190906895879d226508be8b880630886437a09fc00308a2051c093c063011d03ae083800301020bb4159822f024d037e120820c80e7076c0768315061e04440838003027e04c407587ad040e01cc17c93d7041a1044218817900aa02540f084ed0542004c06f827304de155c1ab42a1812a0784040851116762ccc41f82a085f301040eec319046d03ae2e485c7062d01ce076831505f245bc187813f026217242e381dd043e520c7e8878b01d6053403983b9002503ae088800301d6110c04a41dd81da0c5417c916f061e04fc0bb80750b92171c10f928d1fa218fc32681dd09f104fe17c80ed062a0c3c2e485c7056204440838041035e000c0fe831f22de0a8c2ab813f025a01cca41854304d60a740dd83be863f041c0fe8041040e0acc101946f046d0be618781af25c248443238015043e150a14ec289053a4d1a0ddc1bb08863f6407784c683770c7c0dd82f8863f03dc7f04315840e0c5218dc21f03b617242e382eb251a024218ac041061e041c18a802b26d20c6c0e1821f25190c6e18a831984060aca18ac1af0082004418785c90de60c54a4e84ab0ff604b438b81db0a850c5e2aa8fd0862b0c3c2e380410de6041c02081db038b0acc0e381c503850c461ea83db0336076c3b886e502ed0c3e15e83cd00060f54076844f0332066c15942b1808206bc001890308e64884172863d03c608440f2855305620af62e78001879e0002158c199079a0f7c2b382bd257106c60a381d50b15015e02b82b1040e087c3db808101aa06bc1228003163a076c0eb81b1040a3e54187847321d90c3e239844322a50ac602b821f01020914001830b03b611cc0b181d7036208141858385226d075e596874b161906c63db83750dfe2c0202bc30f00ae2cec06fc28b03ea05ac08381c680af2ceca4e81b1056208d400181db02ee037c10f830b00ae11cc5c18b81006a2dda06fc1f5293a06c4101811103ae037c151405783b60024101821f0616075465c853903aa331465a8c1100ae31da187c74304b618dc13b83c702d60aca183c15f02b62b6a147c20516c50336407828e813703340e5809a860b063479342c184fa1d5c207421b9116086c0b4c43102d21f42142d15b227e0e048b242239e6a3cc41c08f3682fb3e0c0be8f6683af080ca4e86f280a7066c0fe924d00a6116c21a90970af906ae5c181d5196d04561018114824b049437986af05ce099c48d40118356075c3798125002203d4142821f03b61e1c3c18071094a01ac00a8049060a053411182ee850b004407a81d7024a03b410f87870f0646d40fb811325fe06440c38f34835714bc008c0ed03ae000c092865525ce1e0c0fb81e903561e1c10f800303ae1bcc101812504be1f5400783070dda0acc00882bb03fa0f1c1e981030581004633d81e903561e1c10f80030faa003c975804902de18fc36880030022020423282410f6a4a348cb894705090c1e36880110c9a1b142e7928d24e6050c182c33b203d0c0e00184a90a46047a11bc0cd03aa0a7a064c23701910c0616b812a85f703cc0cf91ba85f3417407bccb7040a0082006c0f7001900c6018800c851f0a3c00640bb81760032043c087001907160e2800c85ef4f6400642f591be0032004c0090019019e033800c8393072400642f187e20032053c0a70019052e0a5800c85df0ccc006427d84fa0032175c30100190b8e9de800c85bf4ab400640d381a6003216ac42100190b4e1f1800c807f00fc00641c183820032167c2f900190a5e14b800c85970c1400642c3860e003215dc65700190ac61a6800c854f1344006429d886e003214dc57900190a66424800c852b0ed4006429385aa0032145c64100190a261c3800c84f7118c0064279902e003213bceed0019099639f800c84b7156c006425786060032125c2eb0019092629a800c848b151c006424388ae003202cc059001908d6412800c84634e640064007800e0032115d331001908a640d800c844f51240064215a2f60032109d187001908369c8800c840f0a640064203a88200320fed3b9001907e69c7800c83eb4de400641c7838e00320f7c5a5001907a6311800c83cb188400641e38bca00320ecc6130019) (q (ReplayFast.packedGroup 6 0x73441988390e1a207c9bb81411fca068c0818fb480d3018c00781a5270e087c007935b03fa01ac00a82d920120822031d16700c63dcc1bf915c80c7003c0a88f7280c3011c081806f02de0b2a02bd38720dd00861ea83cd089a083a002c00f0006076c0b1802100c6050c03087890eea07dc8ae800501560eb41dc81bd00ae0a2c5a34057843e0acc0a6809503c2015a031c24503920aca030c021001e000c0ed8163043e050c39280f7226d008610f802108e50146349866f26360a9c9024021801e03cc149800303b6058c10f82f1269a00d41654005801e087c00282b302a6059c1228095004211cc0f08b2f040a0262002c06503b606fc007821f0006080c0e4828b001203c40108473035614e42ed8205027a153c459889d00a2020c08180610fc200148738143051a1372030c021046e1bcc0b940518042474408c823702e500e6081822900060b7c0ed820104d605840de814f046a059c7fb807d0072072c5c2403580c600d439a82f6806b003c024810300a2087c239823f0042471c00180610cfe01a401a878104da13e2034c63b0096037c0ee4061801e01240818051043e11cc11f8021238e000c341828500c2091c01ac00f043e000c17682e118b200d462340618f3a33ac662820500fd01468e380030d761dc4338878925d6076c17b81f903fa4f34176839901d60d1417081d506bd0126007821f0586000c02886730ce21e2406880e505c60bdc08281f900421e74675804919890146007821f00c2000c08f807703ee11cc12280a5014601a4169811b063a03c4212805080d3003c0fb821f08e6018e051824505650186a10867503ed01467a48f6d051a3d0a020d16906fe3dd201cc307161d00ae0f181e50aa60af200dc1530121004694682bc801f01040d78011001e006c68a8474803701cc02081af0022501c0fa807a8023003c00181af00e601040108051002203b403080390036020415c80d48037003c0088003035e01cc020802100a203b403080390036081c17c82b30056431201cc0630f1200e4077406380c6446c39c82d109ae3ea2008c00f0082031498d80690de606bc00890c500f7020406d40698082003c062931b0102081c18c40518082008410384c3012a2dcc3058197001e1be40d7851100a201840ed8cbb0a16229410f8021196e03dc2ed85391d0a21f2030c073035e02d2028c041035e081c04a808c801f06bc03d800e80930814168400f800606bc0308049001e01a404b80390216014420a81e5034a1f5410380730166494c10684cf0862078427681db054102ce0018049001e01a404b820700e6010422182b3022a474417c90f2812f081c04a82b30082081c04a8051058e003c0348073040604548e88215053e025c0d8916a80a3003c034804900c2081c0d780030166020405c803900a20aca05cc0b3010202e402880da820f087c07b40db840e0aca028c20700a102e6059800302160bb4007806900921f540d784410dc6023a059c00f00d201241038041004206bc0018c4700fe081410f8c5880ff110c8734039888600e2024c07f0091023603982b3280e07d203fc1af00f7010416a4049801e01a4076820700e6010402482b3040604548e8823722dd01260d78061001e01a407680ef021607940d2820700e6000c040809503fa133c0f080491606037c170406980e606bc059400f80d2000c0d7804100e6081c40780ed00c2076c15680ef0216003c35187750eb60b84176911b07ce311a007c1af000601040398207034a0794407806901da01840ed82ad01de042c062800f043e1a9c12382bf00f601fc040809503fa083426781e10522086c2188057220d01fe1038041004206bc0d582f9040a454203dd46f038901a6020820701da0314034946f02ae0acc3b380b880d318ec32280ed00fe081c02080c5043e076c03081af101e01ec19480690d4e02e417c808d22d608e40d840b980c2081c31d804100f61a9c32280ed00fe06940ed8003035e01cc0f2880f010202540f08443088200e408581fd041a133c10d82b5086220fc02b913480d3000c0d78041040e203c07680c50eea1d6c0468069012902361038041004206bc0d582f902ee01f416d407f83e60a2203dc073035e000c0ed82ac80c3018434b820700061ae403f8bc880c301840da877105110186030800300e602e403d808c8173081c5e4407b835e0184085807b03b24bac0e1407b840e01cc0d7821f037a0bbc159406180f606bc1038041004201cc00180b9021601841348255096a0b9c076877d03b6087c06d80eb05c20acc0d5820303ea04548e88009040a08dc44583bf02ba418a075cc4703aa2d5a06dc21f03b603b40f281a50216081c0398041035e000c0e381c3041a02540b484cf0f6248b48d5891b024a01940b380f1074e0dc439140b980f6081c02080210a2202e404a8b73028e311c26183090183076c15740b980e6000c046c11727be01fe0768789024d01ee0d78207008200840018081018201ec076821f0f124904031911b05a208140d5407b800606bc040820700820084039851116e601440cb860b163a01ec35f867312d2303c046812880f7000c35d807b11ca0a0c343407b840e01ec058808116e6010401084c30a2232440a4860b24123a5203dc1af0006030403982ed247e01ec12a811680f7081c0d7804100e6) (ReplayFast.packedGroup 6 0x1df40898183031201fc3068f2307023ca203fc84d242100be12f809f003608c40ed85a700fa0c2c0ed806d04be087c017816480db097c04f8019003608c400b81db0616087c03681f70ee2169c03f809b00fa0b3c09b409ba0ce3ccc1c1905c80ff069c03f8ff7031e3cca03fc18900fd01b612f809f003608c40ed830b043e50840368771261e002c11a85a702ce3fdc03e8427072d01b6185821f2842097c04f80190036005c0ed806d276e4d343c5809b059e0a6c235409b82a605341fd8d6880ff060c792406782ce3fda00cc1f900ce0c2c038801703b6087c18682670032037404d81bf0171006600c81db061601c4133821f017a06fc00d80170616087c6b2927500ae025c0c1807f20ce03161c0906880cf097c00d830b00ce01c205cc15302ce015a033c451049a031200dc25f0616006c2288003270d01365368a730e4e298a00dc14b002e097c18581db043e0b0c228804d0006054c02180f3036607640bb86ad26a20ff41f2806705e213fa00bc0170296087c02681530616006c0b380b881a7003c0a2404d84be076c0e0889102ed006e0079386802f097c185821f002e11440078429061a51d4226807107f6006a00bc00f061614bc0d2821f002e013414d82a503de1d546c581532636345411083fd012249d40f38500809b005c3b38007061608c412f8451001e087c06c807104b2093499980c501a6013406ec23501b7213403540178462097c228800f0616096c06c8071049a031400b40d981aa00f43ff401784b60354007830b0a5e08c412f8451000206940f281db00e2099c12681bf0f161a9c00b80d3009a066411a821309d21c5c175404d84be1144007830b00e20c4c133821f017a0132069c0d5031a05fc01e905a809b076c18581e7046206940f2804d0136034c12d80d501b5034e11880d301b24f6c06dc03d202a061c7ff40d984be49440f781f303261e92069cd1503de11aa04dc25f03b6087c93a92f30c7e18ec68a878b03de1d82026c6f3009a026c80940c587260cfa05cc0912826403c0c88f2480ff015c0c1905c80db01fc03640b39ea644441bf911280ff01fc0c0818f20a901fe0368f5303063cca022c1db008901b60629020808b087c05580b301b2508403688d701a5010e07a8043008901b605c821f0156504c05980d900fe4c9403640b9843e068405580b301b202e403f9325033211cc0db8013046a07d48c584cd269a18fc94684f503d20c9407340d9a8424c3410c8405044901b6036932b1e49034e1d68368819f173c066cfd106aa1e2a062cf2506fe407a05cc075016502d60eb8b308167076c05c80b505861de405c80b5058602cc03f80ab264a087ca10817700261e1c12f930d06d2030c840812a817302ac10f80f308e502d605980ab043e094a059c0ab043e11cc9a6863f251a06840ed80b309ea07640bb40b3833605da03fc0ab264a087c13f934d0c7e4a34239807f0006047c0d0804f0ace13d40f4804985ca012203fc58300fe4aba055d2eb0155015e02b901e8157504c0fb40a58446043c1c5837f20bd0106020915e814307640d94097812e444204ec00f0006018603090ee8133003c001811c812f44241c09112811b0d9c1b484030f7d01ce4b3806981e606ca030d0e707063d22022c3051ea9010e0c581912021009e0228043004e3db48ab837f22c1010e0138043008a0184034403f834a079401f4061834a0794067818b204600fea03856109e2139401f82bc808b009c02181910f124452021c0271ed900fe096900924e500ae007852f0256492427882132561009e0678027013200ac00781e5034a010c6999413103a014c07182a3007e06949be9383002a06e42be814d1016402201fc0ed1f16003c01f8f850f7204ac0e98b8a8087504c1c5810080570264013813b02e1009e030802b00860234039809725ee43440679413103a41e407180451082487404e80a10aee06e40c084f5284240cc7dc90b927a2009c32c863b0416483c19c884c813b504c83c80890ac206048194097812e01ca04cc1db2621018601580992296485c030409981a619f2021ced11d2619cc02140978ce64c440dc934c805700ac046cf6303b60232015c37f00e6025c33e80cf005602242b0902d0302504c83a409786fe033c2c18097005607ea04bd4070545023610f8089a5c201fe31d934c805706940f284e500560af42bb807ba4224b8400a8da680e7504c0304069a27645841c58f6c80c70bb409581d324924ac45ab871f00fa0b22030d063030a3d8a02fc4b308e5013618581871fee06440c38f1b073e01341cd900100be3fe400784a3073a079407680711ffe07d47cb90030f961ee422080891afa2c7a02fc18703223c6c030805f0702401c11d4061809a033202fc1871fe9015e8108381202d00ce8b3803300ae45741c0914080af018c8b3800f00e203b48ba805722320ea412890f52196110c9ea935b1fc9015e0c380568067018c8b392f300d200cca109275122a19640719173215a018488c834300be036400190f5051a10f49e4809c80bf4e1c035906f0096017c8654061922a11cca1082b700ee42b486590f501c6132c0398fe500c24d6a03bc003260d01ce07480dc8067459c2b090290372151403192f302fe06348b9906f22324c949c382b704ba098c16090cb215a43d409183470066))) (q (ReplayFast.packedGroup 6 0xec023800b01b600dc82a817f201d00de011803b0616011c10f800b01b6076c988803700ce060c180901e806f0034011803b0616011c03880090ee21e0c35d804b015e087c00580db04aa00640ed93110efa005c145822b26b62e7c176803701fa413a025c2a7017e0a22005c0230ee200ec185804700e2095435c86bb04c200640ed93110f061df4004800d002e087c0058d0f251e4d6c05e827705d2066420280af065e00a436780fd21b2061c82740378306015401b9038808f008c3c180438616005c002403b83b60c2c0119311001a026c0c381a680470034185802303ee504c03280a48047008c006830b03b606fc03f938703b60c2c00681bf012e008c03f803b0095008e006830b03b606fc0c380968013003418581db0012011c011805b034a010c0df8065830e044a02dc0090616076c8cc805b008e008c18581db00121eac10f8065033607640d44065873201f464f815b1709015602a832880b70c2c00081a0808f0c2ca09800880870c2c0ed8009234a12a410f8195034a4cdc18180428047076c011830b26220022011c009001a0c2c0ed821f0046029400780ed03ca069400080210351008e00481db037d0026006802300124174185806d004600243c1907120aa110400b81068033000c854400980da034c011801703b6011c004805b003204e43c187710efa0034185815d02be025403481e115c22b5403a839915c612f43ec80d08033016c004806d0ee2008c006821f012a00642ae815280b701b43c180170616076c02d80050b4d016e185821f02ba057c02d8019051e2e0a00cc06d061600340698783008e019414b801880cb069c0688189087e027407a8f68803301b400480470f061df40698023002e0c2c10f808104c201bc00283c9017a03d4046847700320192040c071037a000c15d814d07a20234061808e80df01b43c180170616001403682610d76099c00480d30616076c2d180f512aa049426981f080b7057400480470046016c0ec874c80b70c2c10f8b83040a078456c4009808e01b43c187710efa034c011800d0616076c10f828b0ff600240ae8b8300b608141bb8081073212f4068405b80da1e0c069828b043e076c004815d17061df43fd877100460034185805b06ee2dfc2ee806e80b700340ed8009012a04d43c1828b043e05745c185390d520c2c2ed854f1166225c041805b070a0e3a04ad1090306405a037c5390d520e642a6806f0a9e22cc44b84bd0107069c0c480c680df04d40b5404780da1e0c3b8877d0d52034c01180170616076c10f804705161fec004815d0b0e2e0c5b58b750a9a14e410285db00de22cc28a854f125a2d72037c897113a01bc528838900ba0e3a037c203042a2d2c04184c309c1002600485a6808f01b43c1877d01a6008c006830b012a011c3be800d002e0c2c10f813503060e340d3808d07a20aea023c1d90336061c0d082c3038649340d3900f043a011c947826100dd025600b80c081030ddc5bf80750fb22e0203fd067018a4172036c30b001a034c04b8023030e050c833402381a6008a018c001034a079407681db043e033415e40238616008c01893868097063402b40318046076c018803b9116076410d4031801a005c185803b0062025a01dc00d002e0c2c0c6805700631e0c18580048047003418581db034e008c001827f023e0cb4027818d0555008e01d830b001a07dc3c1877d034e005c0ed821f008603d40188075009601a42c986f305fa008c1794069843e0d241158152809719bc35786bf044e038201dc30b001a07dc3c180d10efa04140d38279004e1e7400b8441198900c60bb828b24ad00b60328cc50a2a32da00dd06906fe419a00cc0c92245003600d80170616087c006800f05b200fc0fa801924c9007600a806b012100660068001034a0794076801b0616076c10f80190862493400e847309ca033a00ec30b043e473a00cc30b043e473c00681a501da0c2c0ed821f269a235c239878b09ca11ac22c9303005a1c72006c21f03b60c2c00d800d009600c40ec803b003a068400c9421002e4d3446b891508e618ec1b4806900da368c24b8351064204ac2d8823c80db01ac05980c304e209d48ff82dd01bd01a6079863f03b213ac27a87c9251a150c21a8eb10385012e0ec81a128424edc239934d122a18fc025918309e9012e079837d04960f1c947821502a500c6006830b043e00c201dc30b043e1e0c034924080632454239827b053200c200ec00d03b2007421881692499007600680030616087c2399421122a0d8c8e781d9048606d49a680f1002e025431d88d7010216c402281c301622fe401d80ac801b0c2c10f804b032a11cc149918b269a245403680030392007400680a30eda471c04c8581003e03c403283a3050d01b600b80fa80ab05741df404b802e0aca00dc1db0336067c0ce8d5d003605dc02a80250096342a02ac5c30b76005c01780550f0606ca02ac19903360c2c10f9421002e4994001826d0ff100be0cc819b001e499200dc19d0332066c185821f2842005c0ed801b081e05d48e7805504e21fe200dc19d033e005c9b580250332066c11987f88033076c10f80f8802f0c2c0ed821f00da022403f825f013e006400d8017061600bc052407f80da076c1859310805f01b412f809f0032006c00b81db0616087c01780070692) (q (ReplayFast.packedGroup 6 0x87c00b83b70762001c11885a702ba057c5c18b670e4e2d6a00bc0090f1200041858013014a076c0fb87ab0036005c908401b800200243c3828b07210066185800900021e240fb8013014a000c18581db0f560024908845b03fa005c1d8807d0b4d005e004877503b6087c2d39265002e0eb40d6884d02d5005e05b85ee802b000400487890616004c0c280a480270004004878903ee0c2ca094011800200243c4830b0016000400487870f120c2c02081db0b4e1e040af8f6922b601743ce8aa3076629ca007c00100121e2418581db1fa60112005c01b1e650006005830b03b6484410f8015034a079400081bf002201ec00982bd09d24024007941300a60822009c21f00160c2c0ed9211037e003c0cc9337003100460d4819f033206741d593370049002e0d2800f00121e1c3ba830b001601dc038800d07760044932893f03ea05ac7a2806b078e0f2c6f0827701aa0072008c00f0616002c01b935b03f9002e0088013002e002c10f830b05b207d400783908017002418581db043e0ec40058230802f0c2c0154013801e00440d28017046a24fc0fa816b01f60f1c0f2800f0012076c00982c51b460ecc05d82f4802f004400780090f021dd43c4830b03b6087c019801724ca1ccc00f83b30042043200fc01f004300848108f250716405a010c18b1ee2152c7af401f87b2077c05a401780121dd43c4830b0066003c008801900021e040ed821f076e0eec1d8825b003e109400b817f1e49007e007800702ee08a4027817911fe3ac417f80a9003e062c02e804d204d007e7b88f251ebe3c342a581a30169006600481db0336066493283b102ee342a008c0090f120c2c00880190042007c00b40218012076c10f8021075a371c9168013266d00860a9884d00264b0200fc01903b600243c080690f121e1c185801101de003c2d3821f02ba007c1d88075075a054c00983be803f002400781db0b4e057c01083b7003e0e42010c00f03b6169c0af821f003e054a00cc0090f120c2c008800f03b6169c10f83b90766054c426922d09aa005e8348f3307164172008cd5d007d0036004830b043e01c41dc80da801706940f28177269a11cc0cd863f09ca0042004c0170016079400680230012495495840098052002c076800f0042006400480f3043e00c427490b08053008c0f581df001603b40078021001a1be400c801703b6169c0f28511043e499458b92550c0614e40aa80310ade13042e988bc8047002c007812a801b087c0ed830b002e0024005802f0052008c016800d1ea5008e005800f002e04ac95881eb0cca331a006c30b0016003c10f81db002e0024017800d0032008c0f287b705e604ac01d92b0805b076c185800d0016003c07680090032087c00b802f004600f43dc87b705e6169c0f28441030e07b409581df11724ac458e88af010a526c016403d8196446a01dd387039d00a60ed830b001a002c0048019043e005c017819122260e2c88440238052008a017c00103ca003c079941300a648449709265002a191c0cc90090a8613a415e4029a2c60e2c89e402380463dbc88b8187270e41b2011c1bf282621a47ad4019802e076c005800f06161dc49888023052a006401482f31ede005c005800f0ee2008c14a801905e6076c185931100f100a6014800b001e0c2c9ad81fd00520024005800f0616076c038935b007609f2014c0190ee2008c14a80090016005c076801d801e4994a4d918b064203f40bd803d220900663b8802303b60c2c005877d001e007419a895903a200a400c8043001607940ed877d0ee2007419a830b001225640e88029039e008c14a80ed001e005c932949b02f5006600c825526b60bb2014c177049205e200ec04702aa002c00481db002e00bc00e8029098a130400785a70a2203cc10f804b00b202c4028805508be0f6202ac1df03d6117c58b4051802608541e48092809742c49324047801600bc00e81e5008e073c004800b002e003c079821f20124992023c77d0016002418580170ee2008c01484e704f200040f282fb052a003c00a806b0122095c0bd804383b60c2c005931101da03fc0c8911a803b076c185800b0002003c10f85c5003900be0ed830b0012002c000800f002e087c274801d00530794079802e8047002400581e501e6005c34980230e0e1314014802f805e0af2014c0090616002c34980230e0e13148e481db001e000410f801d8b924a342a182eb0039008e18580090016014404386bb0d261dc40f280ed01e600340ed821f054e09dc14e870b07aa1314a6185010636150c00a839c8017008c3c18043001203cc011878303b6002c01480a102ed00ee35c86bb0b2207640cd80f3026204bc754809280530c2c00681db00464c443c1800b006e03440d38009002e01d4014803b045a093c0578061087e051c09582d701ad00ee01180290d320c2c006878300124e9c039402980ea0c2c00681db00464c443c1800b006e03443b8877d0012005c0148047072a0f2401d404780ea0c2c00680230f0600dc068877d0012005c1e3803b842e13e2014c075061600340ed802326221e0c005803701a21dc43be800901e61aec35c8311007600a41ac85bd036500a6011877d0012005c01480a702f500ee2c8800901e6087c0ec843101164a347548028806f0c2c9c3400b83b60c2c0119311043e) (ReplayFast.packedGroup 3 0x2830b043e11cc00380050616000400487870f021e240ed821f01e606cc0ec800f0006245413c80270112169c0088041001606140ae8f710f3a0b5c52d4003800604849a681630091001e002800100121e1c161830b03b6087c03b849d055249d402f82b701e613fc0d98293238e07640078007007200d2003c0710b4e4d6c0314005800200243c4830b03b6001c002800d006e004a002c01500120c2c3c38004802b001c00080090f120c2c0ed821f076e0eec0de8015029e08d200ac0ab02a6004e0df807f02fe015a003c00100121e2418581db03ee00640b180090f121e04000830b002a05f400980a503b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37223 : (runProg 6 (evenMask 217) (s37223,get4 s37223 0) p37223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h20 h35 h39 h56 h66 h76 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z7186,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5438,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6362,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3596,Z7391,Z244⟩,⟨(R u93 Z1082 93),Z4812,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),(R (R Z5639 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z6532,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3854,Z7680,(R u16 Z373 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5106,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1975,Z5935,Z1975,Z1975⟩,⟨(R Z2809 u56 56),Z6708,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4190 u20 20),Z7836,(R u12 Z567 12)⟩,⟨Z1390,Z5284,Z1390,Z1390⟩,⟨(R u108 Z2223 108),Z6114,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6870,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R Z7259 u35 35),(R u65 Z31 65)⟩,⟨Z954,(R (R Z4608 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1567 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2466 108),Z6410,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z287,Z3679,Z7526,Z287⟩,⟨Z1125,(R (R Z4845 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1850,(R (R Z5698 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R Z6570 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3884,Z7708,(R Z405 u80 80)⟩,⟨(R Z1251 u120 120),Z5148,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2043,Z5990,Z2043,Z2043⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4246,Z671,Z671⟩,⟨Z1414,(R Z5335 u20 20),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6152,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3176,Z6951,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z7310,(R u1 Z99 1)⟩,⟨Z988,Z4763,Z988,Z988⟩,⟨(R u16 Z1625 16),Z5533,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2509 113),Z6449,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3733,Z7567,Z329⟩,⟨Z1145,(R (R Z4890 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6610,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z484,Z4010,(R Z7739 u35 35),Z484⟩,⟨Z1321,(R Z5196 u20 20),Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6026,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z6778,Z2997,Z2997⟩⟩,⟨⟨(R Z771 u80 80),(R Z4292 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5363 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6204,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3234,Z7055,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z173,Z3547,Z7356,Z173⟩,⟨Z1031,(R Z4785 u20 20),Z1031,Z1031⟩,⟨Z1723,Z5579,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6484,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3795,Z7640,Z357⟩,⟨Z1187,Z5071,Z1187,Z1187⟩,⟨Z1949,(R (R Z5812 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨Z524,Z4132,(R Z7782 u35 35),Z524⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨(R u108 Z2177 108),(R Z6066 u35 35),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3051,Z6840,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4380,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z6258 u35 35),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3291 124),(R Z7128 u35 35),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z7207,(R u1 Z7 1)⟩,⟨(R Z906 u20 20),Z4534,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6368 u35 35),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z262,Z3619,Z7493,Z262⟩,⟨Z1102,Z4820,Z1102,Z1102⟩,⟨Z1818,(R (R Z5649 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6538,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,Z3868,(R Z7688 u35 35),Z385⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨(R u39 Z1987 39),Z5960,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2835 u120 120),Z6719,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4206,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1396,(R (R Z5308 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2231,Z6124,Z2231,Z2231⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6876,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z7263 u35 35),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R (R Z4694 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2478 108),Z6418,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z294 u66 66),Z3688,(R Z7535 u35 35),(R Z294 u66 66)⟩,⟨Z1132,Z4852,Z1132,Z1132⟩,⟨Z1854,(R (R Z5713 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2628,(R Z6582 u35 35),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3978,Z7719,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,Z5998,Z2071,Z2071⟩,⟨(R Z2969 u60 60),Z6758,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z696,(R Z4254 u20 20),Z696,Z696⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5341 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2302 45),Z6162,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,(R Z6983 u35 35),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z7318,(R u65 Z116 65)⟩,⟨Z1019,Z4769,Z1019,Z1019⟩,⟨(R Z1653 u80 80),Z5540,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z6456,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3739,(R Z7600 u35 35),Z340⟩,⟨Z1154,(R (R Z4899 u56 56) u120 120),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5752,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6620,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z4022,Z7747,Z504⟩,⟨Z1328,(R Z5207 u20 20),Z1328,Z1328⟩,⟨Z2146,Z6038,Z2146,Z2146⟩,⟨Z3017,(R Z6820 u35 35),Z3017,Z3017⟩⟩,⟨⟨Z776,(R (R (R Z4300 u20 20) u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1485 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6216,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3245,Z7082,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3568,(R Z7364 u35 35),(R (R Z188 u66 66) u76 76)⟩,⟨Z1035,(R Z4789 u20 20),Z1035,Z1035⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3811,Z7644,(R u16 Z361 16)⟩,⟨Z1195,(R Z5076 u20 20),Z1195,Z1195⟩,⟨Z1954,Z5846,Z1954,Z1954⟩,⟨Z2779,Z6681,Z2779,Z2779⟩⟩,⟨⟨Z550,Z4146,(R Z7786 u35 35),Z550⟩,⟨Z1357,Z5257,Z1357,Z1357⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u124 Z3082 124),(R Z6848 u35 35),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4406 u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1501 29),(R Z5401 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6270,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3297 124),Z7151,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7240,(R u1 Z18 1)⟩,⟨Z924,Z4546,Z924,Z924⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z269,Z3635,Z7504,Z269⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨Z1837,(R (R Z5659 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z392,Z3876,(R Z7697 u35 35),Z392⟩,⟨Z1235,(R (R Z5134 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z6726,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4220,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1406,(R Z5318 u20 20),Z1406,Z1406⟩,⟨(R u108 Z2270 108),(R Z6134 u35 35),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6893,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7269,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4718 u56 56) u120 120),Z969,Z969⟩,⟨(R u93 Z1591 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,Z3710,Z7540,Z300⟩,⟨Z1137,Z4858,Z1137,Z1137⟩,⟨(R u108 Z1858 108),(R (R Z5721 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6590 u35 35),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u20 20),Z7726,(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z5177,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6010,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6769,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4260 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1446 124),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2310 45),Z6184,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3207,(R Z7001 u35 35),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,Z7337,(R u65 Z126 65)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨(R Z1657 u80 80),(R (R Z5555 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2517 113),Z6464,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3761,Z7618,(R Z349 u103 103)⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1937,(R (R Z5779 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z4036 u56 56) u120 120),Z7762,(R Z510 u66 66)⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6050,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3026 124),Z6829,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4328,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1489 93),(R Z5375 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6238,Z2329,Z2329⟩,⟨Z3261,Z7087,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3575,(R Z7369 u35 35),(R (R Z193 u66 66) u76 76)⟩,⟨Z1039,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1039,Z1039⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6504,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3823,(R Z7654 u35 35),Z365⟩,⟨Z1199,(R Z5081 u20 20),Z1199,Z1199⟩,⟨Z1963,(R (R Z5858 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z6685,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z557,Z4156,(R Z7793 u35 35),Z557⟩,⟨Z1368,Z5263,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z6086,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z6853 u35 35),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4454 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6280,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3306,Z7169,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7249,(R u65 Z27 65)⟩,⟨(R Z932 u66 66),(R (R Z4576 u56 56) u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u29 Z1557 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z6400,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z276,Z3671,Z7517,Z276⟩,⟨Z1120,(R (R Z4834 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u108 Z1846 108),Z5675,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z6560,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3880,(R Z7703 u35 35),(R Z401 u80 80)⟩,⟨Z1244,Z5142,Z1244,Z1244⟩,⟨(R u39 Z2035 39),Z5982,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),Z6747,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,(R Z5329 u20 20),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6146,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6905,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7289,Z88⟩,⟨Z980,Z4757,Z980,Z980⟩,⟨(R u93 Z1595 93),Z5526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z6440,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3718,Z7552,(R u39 Z316 39)⟩,⟨Z1141,Z4874,Z1141,Z1141⟩,⟨(R u108 Z1862 108),Z5737,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z2663 124),(R Z6598 u35 35),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3996,(R Z7735 u35 35),(R u12 Z471 12)⟩,⟨Z1307,(R (R Z5188 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6018,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2985 124),Z6774,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z724,(R Z4276 u20 20),Z724,Z724⟩,⟨(R u124 Z1454 124),(R Z5358 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2316 109),Z6194,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3216,Z7022,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,Z7348,(R u65 Z130 65)⟩,⟨Z1027,(R (R Z4780 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6476,Z2522,Z2522⟩⟩,⟨⟨Z353,Z3767,(R Z7634 u35 35),Z353⟩,⟨Z1172,Z5064,Z1172,Z1172⟩,⟨Z1945,(R (R Z5803 u56 56) u120 120),Z1945,Z1945⟩,⟨(R Z2755 u56 56),Z6664,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u12 Z516 12),Z4124,(R Z7772 u35 35),(R u12 Z516 12)⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z6834,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4354 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1493 93),(R Z5380 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6248,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3268,(R Z7109 u35 35),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3589,Z7383,(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),Z4802,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u66 66),(R (R Z5613 u56 56) u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2554 113),Z6520,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,Z3845,Z7662,Z369⟩,⟨Z1204,Z5096,Z1204,Z1204⟩,⟨Z1971,Z5868,Z1971,Z1971⟩,⟨Z2787,Z6694,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4174 u56 56) u120 120),Z7809,(R Z562 u76 76)⟩,⟨Z1380,(R (R Z5273 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z6096,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6859,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4500 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨Z3318,Z7180,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,Z7187,(R u1 Z4 1)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6365 u35 35),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z247,Z3613,Z7393,Z247⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),(R (R Z5643 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,(R Z6534 u35 35),Z2574,Z2574⟩⟩,⟨⟨Z380,Z3855,Z7681,Z380⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5111 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨Z2828,Z6712,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z568 12),Z4194,Z7844,(R u12 Z568 12)⟩,⟨Z1393,(R (R Z5294 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u108 Z2224 108),Z6118,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6871,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z7260 u35 35),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),Z4650,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2467 108),Z6412,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z288,Z3680,(R Z7531 u35 35),Z288⟩,⟨Z1127,Z4847,Z1127,Z1127⟩,⟨Z1851,Z5701,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6572 u35 35),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3885,Z7709,Z406⟩,⟨(R Z1252 u120 120),(R (R Z5153 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2056 u56 56),Z5992,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2952,Z6754,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z682 16),Z4248,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u12 Z1416 12),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6154,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3180,Z6971,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R Z7311 u35 35),(R u1 Z100 1)⟩,⟨Z1016,(R (R Z4764 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u16 Z1626 16),Z5535,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2510 113),Z6451,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3735,Z7570,Z331⟩,⟨Z1146,(R (R Z4894 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5746,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z6612,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z4012,(R Z7740 u35 35),Z491⟩,⟨Z1322,(R Z5197 u20 20),Z1322,Z1322⟩,⟨Z2133,Z6028,Z2133,Z2133⟩,⟨Z2999,(R Z6797 u35 35),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),(R Z4294 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5364 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6210,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3235,Z7056,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z174,Z3563,Z7357,Z174⟩,⟨Z1032,(R Z4786 u20 20),Z1032,Z1032⟩,⟨Z1733,Z5580,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6486,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3797,Z7641,(R u16 Z358 16)⟩,⟨Z1190,Z5072,Z1190,Z1190⟩,⟨Z1950,(R (R Z5813 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2770,Z6676,Z2770,Z2770⟩⟩,⟨⟨Z530,Z4134,(R Z7783 u35 35),Z530⟩,⟨Z1354,Z5249,Z1354,Z1354⟩,⟨(R u108 Z2178 108),(R Z6068 u35 35),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3079 124),Z6843,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4384,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1498 93),(R Z5388 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R Z6260 u35 35),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3293,(R Z7140 u35 35),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7227,(R u1 Z11 1)⟩,⟨(R Z907 u20 20),Z4536,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6378,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z263,Z3620,Z7497,Z263⟩,⟨Z1107,Z4821,Z1107,Z1107⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z3873,Z7689,Z386⟩,⟨Z1230,Z5129,Z1230,Z1230⟩,⟨(R u39 (R Z1998 u35 35) 39),Z5962,(R u39 (R Z1998 u35 35) 39),(R u39 (R Z1998 u35 35) 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6720,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4210,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1400,(R (R Z5309 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z6877,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z7266,(R u1 Z38 1)⟩,⟨Z962,(R (R Z4696 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1582 93),Z5510,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6420,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z295 u66 66),Z3691,(R Z7536 u35 35),(R Z295 u66 66)⟩,⟨Z1133,Z4854,Z1133,Z1133⟩,⟨(R u108 Z1855 108),Z5718,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6584 u35 35),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,Z7723,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5164,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2074,Z6000,Z2074,Z2074⟩,⟨(R Z2970 u60 60),Z6759,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z714,(R Z4256 u20 20),Z714,Z714⟩,⟨Z1440,(R Z5342 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2305 45),Z6170,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,Z6984,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7320,(R u65 Z117 65)⟩,⟨Z1020,Z4770,Z1020,Z1020⟩,⟨Z1654,(R (R Z5547 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2514 113),(R Z6458 u35 35),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3756,(R Z7603 u35 35),Z343⟩,⟨Z1155,(R (R Z4900 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1924,(R (R Z5757 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6624,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4030,Z7754,(R (R Z506 u66 66) u76 76)⟩,⟨Z1330,Z5211,Z1330,Z1330⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨Z3018,Z6821,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4312 u20 20),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1486 93),(R Z5371 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6220,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7084,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3569,(R Z7365 u35 35),(R (R Z189 u66 66) u76 76)⟩,⟨Z1036,(R Z4790 u20 20),Z1036,Z1036⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6496,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3813,Z7647,(R u16 Z362 16)⟩,⟨Z1196,(R Z5077 u20 20),Z1196,Z1196⟩,⟨Z1957,(R (R Z5848 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2780,Z6682,Z2780,Z2780⟩⟩,⟨⟨Z551,Z4148,(R Z7787 u35 35),Z551⟩,⟨Z1358,Z5259,Z1358,Z1358⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R Z6850 u35 35),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z4408 u56 56) u120 120),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1502 29),(R Z5403 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6272,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3300,Z7158,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7243,(R u65 Z24 65)⟩,⟨Z927,Z4548,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5464,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6392,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z270,Z3639,Z7512,Z270⟩,⟨Z1117,Z4827,Z1117,Z1117⟩,⟨(R (R Z1842 u35 35) u44 44),Z5662,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u113 Z2602 113),Z6552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z395,Z3877,(R Z7699 u35 35),Z395⟩,⟨Z1238,Z5138,Z1238,Z1238⟩,⟨(R u39 Z2031 39),Z5974,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),Z6736,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4226,Z618,Z618⟩,⟨Z1407,(R Z5322 u20 20),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6136 u35 35),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6896,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7278,(R u1 Z43 1)⟩,⟨Z970,(R (R Z4720 u56 56) u120 120),Z970,Z970⟩,⟨(R u93 Z1592 93),Z5521,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z6432,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z308,Z3712,Z7542,Z308⟩,⟨Z1138,(R (R Z4864 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u108 Z1859 108),Z5723,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6592 u35 35),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z455,Z3990,Z7727,Z455⟩,⟨(R u93 Z1293 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6012,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2978,(R Z6770 u35 35),Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),(R Z4268 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1448 124),(R Z5352 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2312 45),Z6186,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,(R Z7004 u35 35),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,Z7339,(R u65 Z127 65)⟩,⟨Z1024,Z4774,Z1024,Z1024⟩,⟨(R Z1658 u80 80),Z5557,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3762,Z7625,(R Z350 u103 103)⟩,⟨Z1167,Z5060,Z1167,Z1167⟩,⟨Z1940,(R (R Z5784 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2742,Z6658,Z2742,Z2742⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4042,Z7765,(R (R Z511 u66 66) u76 76)⟩,⟨Z1343,Z5225,Z1343,Z1343⟩,⟨(R u108 Z2164 108),Z6052,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3029 124),(R Z6830 u35 35),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4332,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1490 93),(R Z5376 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6242,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7089,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z194,Z3577,Z7371,Z194⟩,⟨Z1040,(R Z4797 u20 20),Z1040,Z1040⟩,⟨(R Z1760 u66 66),Z5603,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2551 113),Z6512,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3830,(R Z7655 u35 35),Z366⟩,⟨Z1200,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1200,Z1200⟩,⟨Z1966,(R (R Z5859 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z6687,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4162,(R Z7794 u35 35),(R Z559 u76 76)⟩,⟨Z1369,(R (R Z5264 u56 56) u120 120),Z1369,Z1369⟩,⟨(R (R Z2213 u35 35) u44 44),Z6088,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u124 Z3087 124),(R Z6854 u35 35),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5410 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6286,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3309 124),Z7177,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z7251,(R u65 Z28 65)⟩,⟨(R Z933 u66 66),Z4584,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6402,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3672,Z7520,Z277⟩,⟨Z1121,Z4838,Z1121,Z1121⟩,⟨Z1847,(R (R Z5676 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6564,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z402,Z3881,(R Z7704 u35 35),Z402⟩,⟨Z1248,Z5143,Z1248,Z1248⟩,⟨(R u39 Z2037 39),Z5984,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2933 113),Z6748,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,(R Z5330 u20 20),Z1411,Z1411⟩,⟨(R u108 Z2279 108),Z6148,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3158,Z6909,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7291,(R u1 Z89 1)⟩,⟨Z983,Z4758,Z983,Z983⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6442,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3719,Z7553,(R u39 Z320 39)⟩,⟨Z1142,Z4884,Z1142,Z1142⟩,⟨Z1863,(R (R Z5739 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u124 Z2669 124),(R Z6600 u35 35),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3998,(R Z7736 u35 35),(R u12 Z472 12)⟩,⟨Z1309,(R (R Z5189 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6775,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4277 u20 20),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u124 Z1457 124),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2317 109),(R Z6198 u35 35),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3228,Z7027,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z7349,Z141⟩,⟨Z1028,Z4782,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3774,Z7635,Z354⟩,⟨Z1177,Z5067,Z1177,Z1177⟩,⟨Z1946,(R (R Z5807 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2756 u56 56),Z6668,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4126 u20 20),(R Z7773 u35 35),(R u12 Z518 12)⟩,⟨Z1348,Z5235,Z1348,Z1348⟩,⟨(R u108 Z2174 108),Z6060,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 Z3034 124),Z6835,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4356 u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1494 93),(R Z5381 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6252,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3274,Z7110,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3591,Z7384,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4803,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6524,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3848,Z7663,(R u16 Z370 16)⟩,⟨Z1209,(R (R Z5098 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1972,(R (R Z5871 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u39 Z2801 39),Z6696,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4176 u56 56) u120 120),Z7810,(R Z563 u76 76)⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨(R u108 Z2219 108),Z6100,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3091 124),Z6860,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5417 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6354,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7182,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,Z7203,(R u1 Z5 1)⟩,⟨(R Z904 u20 20),Z4528,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1532 93),Z5441,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z6366 u35 35),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z255,Z3614,Z7394,Z255⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨Z2575,(R Z6535 u35 35),Z2575,Z2575⟩⟩,⟨⟨Z382,Z3861,Z7684,Z382⟩,⟨(R (R Z1227 u20 20) u56 56),Z5116,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 Z1981 39),Z5956,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2831,Z6713,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4196,Z7845,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1394,(R (R Z5299 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2225 108),Z6120,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3096 124),Z6874,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3455,(R Z7261 u35 35),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z958 u20 20),(R (R Z4660 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1569 29),Z5502,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2472 108),(R Z6414 u35 35),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z289,Z3682,(R Z7533 u35 35),Z289⟩,⟨Z1128,Z4849,Z1128,Z1128⟩,⟨(R u108 Z1852 108),(R (R Z5703 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),(R Z6578 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,Z7711,(R u1 Z420 1)⟩,⟨(R Z1253 u120 120),Z5158,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2067,(R Z5994 u35 35),Z2067,Z2067⟩,⟨Z2953,(R Z6755 u35 35),Z2953,Z2953⟩⟩,⟨⟨(R u16 Z685 16),Z4252,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u12 Z1419 12),(R Z5339 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3181,(R Z6973 u35 35),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,Z7312,(R u1 Z102 1)⟩,⟨Z1017,Z4767,Z1017,Z1017⟩,⟨Z1628,Z5537,Z1628,Z1628⟩,⟨(R u113 Z2511 113),Z6452,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z332,Z3737,Z7577,Z332⟩,⟨Z1147,Z4896,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z5748 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6614,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z4013,Z7743,Z492⟩,⟨Z1323,(R Z5198 u20 20),Z1323,Z1323⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3011,Z6798,Z3011,Z3011⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4297 u20 20) u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5366 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z7059 u35 35),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z177,Z3564,Z7358,Z177⟩,⟨Z1033,(R Z4787 u20 20),Z1033,Z1033⟩,⟨Z1734,(R (R Z5582 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,Z3799,Z7642,Z359⟩,⟨Z1192,(R Z5074 u20 20),Z1192,Z1192⟩,⟨Z1951,(R (R Z5839 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2777,Z6678,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4136,(R Z7784 u35 35),Z531⟩,⟨Z1355,(R (R Z5254 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨(R u124 Z3080 124),Z6844,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4386,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1499 93),(R Z5389 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3294,(R Z7143 u35 35),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z7233,(R u1 Z12 1)⟩,⟨Z920,(R (R Z4538 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z6382,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z267,Z3632,Z7501,Z267⟩,⟨Z1108,(R (R Z4822 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z389,Z3874,Z7691,Z389⟩,⟨Z1232,Z5131,Z1232,Z1232⟩,⟨(R u39 (R Z1999 u35 35) 39),Z5964,(R u39 (R Z1999 u35 35) 39),(R u39 (R Z1999 u35 35) 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6722 u35 35),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4212,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1402,(R Z5313 u20 20),Z1402,Z1402⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨Z3105,Z6878,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z7267,(R u1 Z39 1)⟩,⟨Z967,(R (R Z4714 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1583 93),Z5512,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z296 u66 66),Z3707,(R Z7537 u35 35),(R Z296 u66 66)⟩,⟨Z1134,(R (R Z4855 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1856,Z5719,Z1856,Z1856⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6586 u35 35),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3982,Z7724,(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5172,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6006,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6760,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z716,(R Z4257 u20 20),Z716,Z716⟩,⟨(R u124 Z1443 124),(R Z5345 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),Z6178,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z6987,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,Z7328,(R u65 Z118 65)⟩,⟨Z1021,Z4771,Z1021,Z1021⟩,⟨(R Z1655 u80 80),Z5552,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6460 u35 35),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z3758,Z7607,Z347⟩,⟨Z1158,Z4903,Z1158,Z1158⟩,⟨Z1930,(R (R Z5770 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u113 Z2726 113),Z6628,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4032,Z7760,(R (R Z507 u66 66) u76 76)⟩,⟨Z1335,Z5213,Z1335,Z1335⟩,⟨(R Z2157 u44 44),Z6046,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3021 u60 60),Z6824,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z779 16),Z4314,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1487 93),(R Z5372 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,Z7085,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3572,(R Z7366 u35 35),(R Z190 u66 66)⟩,⟨Z1037,(R Z4792 u20 20),Z1037,Z1037⟩,⟨Z1750,(R (R Z5594 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z6498 u35 35),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3816,Z7648,Z363⟩,⟨Z1197,(R Z5078 u20 20),Z1197,Z1197⟩,⟨Z1960,(R (R Z5849 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2781 u120 120),Z6683,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z555,Z4150,(R Z7789 u35 35),Z555⟩,⟨Z1359,Z5261,Z1359,Z1359⟩,⟨(R (R Z2210 u35 35) u44 44),Z6082,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z6851 u35 35),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4422,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6274,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3302 124),Z7163,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7244,(R u65 Z25 65)⟩,⟨(R Z930 u66 66),Z4552,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u29 Z1555 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6394,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z273,Z3641,(R Z7513 u35 35),Z273⟩,⟨Z1118,Z4829,Z1118,Z1118⟩,⟨(R Z1844 u44 44),(R (R Z5668 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2603 113),Z6554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z398,Z3878,(R Z7700 u35 35),Z398⟩,⟨Z1239,Z5139,Z1239,Z1239⟩,⟨(R u39 Z2032 39),Z5978,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),Z6740,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4228,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1408,Z1408⟩,⟨(R u108 Z2273 108),Z6138,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6897,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7285,(R u1 Z44 1)⟩,⟨Z971,Z4751,Z971,Z971⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z6434,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3713,Z7543,(R u39 Z309 39)⟩,⟨Z1139,Z4869,Z1139,Z1139⟩,⟨Z1860,Z5724,Z1860,Z1860⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6594 u35 35),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z459,Z3991,Z7728,Z459⟩,⟨(R u93 Z1299 93),Z5181,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u120 120),Z6014,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2983 124),Z6771,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4270 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,(R Z5353 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6188,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z7007 u35 35),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R Z7344 u35 35),(R u65 Z128 65)⟩,⟨Z1025,Z4775,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3763,Z7629,(R Z351 u103 103)⟩,⟨Z1169,Z5061,Z1169,Z1169⟩,⟨Z1941,(R (R Z5785 u56 56) u120 120),Z1941,Z1941⟩,⟨Z2743,Z6660,Z2743,Z2743⟩⟩,⟨⟨Z512,Z4048,(R Z7770 u35 35),Z512⟩,⟨Z1344,Z5226,Z1344,Z1344⟩,⟨(R u108 Z2165 108),Z6054,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3030 124),Z6831,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4334,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1491 93),(R Z5377 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3264,Z7092,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3578,Z7372,(R u1 Z195 1)⟩,⟨Z1041,(R Z4798 u20 20),Z1041,Z1041⟩,⟨(R Z1761 u66 66),(R (R Z5604 u56 56) u120 120),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3842,(R Z7658 u35 35),(R u16 Z367 16)⟩,⟨Z1201,(R Z5086 u20 20),Z1201,Z1201⟩,⟨Z1968,(R (R Z5864 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2785,Z6688,Z2785,Z2785⟩⟩,⟨⟨(R Z560 u76 76),Z4170,(R Z7796 u35 35),(R Z560 u76 76)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R (R Z2214 u35 35) u44 44),Z6092,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6855 u35 35),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4474,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5411 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6288,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3314 u120 120),Z7178,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,Z7253,(R u65 Z29 65)⟩,⟨(R Z934 u66 66),Z4604,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u29 Z1565 29),Z5489,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2455 16),Z6404,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z281,Z3675,(R Z7522 u35 35),Z281⟩,⟨Z1122,Z4840,Z1122,Z1122⟩,⟨Z1848,(R (R Z5689 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6565,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3882,Z7706,(R Z403 u80 80)⟩,⟨(R Z1249 u120 120),(R (R Z5144 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z2039 39),Z5986,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2934 113),Z6750,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4238 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R Z5331 u20 20),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6149,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3169,Z6948,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7307,(R u1 Z90 1)⟩,⟨Z985,Z4759,Z985,Z985⟩,⟨(R u16 Z1623 16),(R (R Z5528 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,Z3721,Z7559,Z321⟩,⟨Z1143,(R (R Z4885 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u108 Z1864 108),Z5741,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 Z2674 124),Z6606,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4006,(R Z7737 u35 35),(R u12 Z475 12)⟩,⟨Z1311,(R Z5193 u20 20),Z1311,Z1311⟩,⟨(R u109 Z2116 109),Z6022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6776,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z750,(R Z4278 u20 20),Z750,Z750⟩,⟨(R Z1460 u76 76),(R Z5361 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2318 109),(R Z6200 u35 35),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3229,Z7029,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3545,(R Z7353 u35 35),(R u12 Z159 12)⟩,⟨Z1029,Z4783,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3793,Z7638,(R u16 Z355 16)⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z6672,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4128 u20 20),(R Z7774 u35 35),(R u12 Z519 12)⟩,⟨Z1349,Z5236,Z1349,Z1349⟩,⟨(R u108 Z2175 108),Z6062,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3035 124),Z6838,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4374,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1495 93),(R Z5384 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6254,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3280,Z7114,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3594,Z7388,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4808,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,(R (R Z5621 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2556 113),Z6528,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3849,Z7666,(R u16 Z371 16)⟩,⟨Z1215,Z5101,Z1215,Z1215⟩,⟨Z1973,Z5915,Z1973,Z1973⟩,⟨Z2805,Z6700,Z2805,Z2805⟩⟩,⟨⟨Z564,Z4184,Z7811,Z564⟩,⟨Z1388,(R (R Z5281 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2220 108),Z6106,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6862,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6356,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3320,Z7183,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R Z7206 u35 35),(R u1 Z6 1)⟩,⟨(R Z905 u20 20),Z4532,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R Z6367 u35 35),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z261,Z3615,(R Z7492 u35 35),Z261⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨(R Z1817 u103 103),(R (R Z5648 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6536 u35 35),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,Z3866,Z7687,Z383⟩,⟨Z1228,(R (R Z5123 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u39 Z1986 39),Z5958,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6714,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4200,Z7846,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1395,(R (R Z5303 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6875,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7262 u35 35),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z4668,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2473 108),(R Z6416 u35 35),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z293,Z3684,(R Z7534 u35 35),Z293⟩,⟨Z1131,Z4850,Z1131,Z1131⟩,⟨(R u108 Z1853 108),(R (R Z5704 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,(R Z6580 u35 35),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z421 1),Z3887,Z7718,(R u1 Z421 1)⟩,⟨Z1254,Z5159,Z1254,Z1254⟩,⟨Z2069,(R Z5996 u35 35),Z2069,Z2069⟩,⟨Z2965,Z6756,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z686 16),(R Z4253 u20 20),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u12 Z1425 12),(R Z5340 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2301 45),Z6158,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3182,Z6974,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,Z7314,(R u65 Z115 65)⟩,⟨Z1018,(R Z4768 u20 20),Z1018,Z1018⟩,⟨Z1650,(R (R Z5538 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2512 113),Z6454,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3738,Z7583,Z334⟩,⟨Z1148,Z4897,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5749 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6616,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z4014,Z7744,Z495⟩,⟨Z1327,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1327,Z1327⟩,⟨Z2144,Z6036,Z2144,Z2144⟩,⟨Z3012,Z6818,Z3012,Z3012⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5368 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6214,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,Z7064,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z186,Z3566,(R Z7362 u35 35),Z186⟩,⟨Z1034,(R Z4788 u20 20),Z1034,Z1034⟩,⟨Z1735,(R (R Z5583 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6492,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3800,(R Z7643 u35 35),Z360⟩,⟨Z1193,(R Z5075 u20 20),Z1193,Z1193⟩,⟨Z1953,(R (R Z5843 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨Z538,Z4138,(R Z7785 u35 35),Z538⟩,⟨Z1356,Z5256,Z1356,Z1356⟩,⟨Z2182,Z6072,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6845,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4404,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1500,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6264,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3296 124),Z7148,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,(R Z7239 u35 35),(R u1 Z14 1)⟩,⟨Z922,(R (R Z4540 u56 56) u120 120),Z922,Z922⟩,⟨Z1552,(R (R Z5460 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z268,Z3633,(R Z7503 u35 35),Z268⟩,⟨Z1111,Z4825,Z1111,Z1111⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z391,Z3875,Z7692,Z391⟩,⟨Z1233,Z5132,Z1233,Z1233⟩,⟨(R u39 Z2001 39),Z5966,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6723,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4218,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1403,(R Z5316 u20 20),Z1403,Z1403⟩,⟨(R u108 Z2269 108),Z6132,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6889,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,Z7268,(R u1 Z41 1)⟩,⟨Z968,(R (R Z4716 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6428,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z298 u66 66),Z3708,(R Z7538 u35 35),(R Z298 u66 66)⟩,⟨Z1135,Z4857,Z1135,Z1135⟩,⟨Z1857,Z5720,Z1857,Z1857⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6588 u35 35),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3984,Z7725,(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6008,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z6768,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4258 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,(R Z5347 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2308 45),Z6180,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3206,Z6996,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7334 u35 35),(R u65 Z125 65)⟩,⟨Z1022,Z4772,Z1022,Z1022⟩,⟨(R Z1656 u80 80),Z5554,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z6462,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3759,Z7608,(R Z348 u103 103)⟩,⟨Z1160,(R Z5057 u20 20),Z1160,Z1160⟩,⟨Z1936,(R (R Z5775 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2731,Z6654,Z2731,Z2731⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z4034 u56 56) u120 120),Z7761,(R (R Z509 u66 66) u76 76)⟩,⟨Z1336,(R (R Z5218 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2158 u44 44),Z6048,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3023 u60 60),Z6828,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4326,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1488 93),(R Z5373 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6232,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(R Z7086 u35 35),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3574,(R Z7368 u35 35),(R (R Z191 u66 66) u76 76)⟩,⟨Z1038,(R Z4794 u20 20),Z1038,Z1038⟩,⟨Z1755,Z5599,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6500 u35 35),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3818,(R Z7652 u35 35),(R u16 Z364 16)⟩,⟨Z1198,(R Z5079 u20 20),Z1198,Z1198⟩,⟨Z1962,(R (R Z5853 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z6684,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z556,Z4152,(R Z7790 u35 35),Z556⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R (R Z2211 u35 35) u44 44),Z6084,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u124 Z3085 124),(R Z6852 u35 35),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4442,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1505 29),(R Z5406 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6276,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3303 124),Z7165,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R Z7248 u35 35),(R u65 Z26 65)⟩,⟨Z931,Z4556,Z931,Z931⟩,⟨(R u29 Z1556 29),Z5476,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6396,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z275,Z3656,Z7514,Z275⟩,⟨Z1119,Z4833,Z1119,Z1119⟩,⟨Z1845,Z5674,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6556,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3879,(R Z7701 u35 35),(R Z400 u80 80)⟩,⟨Z1241,Z5141,Z1241,Z1241⟩,⟨(R u39 Z2034 39),Z5980,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2927 113),Z6743,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,(R Z5328 u20 20),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6140,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6901,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7286,(R u1 Z45 1)⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨(R u93 Z1594 93),Z5523,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z6436,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3716,Z7544,(R u39 Z310 39)⟩,⟨Z1140,(R (R Z4872 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u108 Z1861 108),(R (R Z5734 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z2662 124),(R Z6596 u35 35),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z466,Z3994,(R Z7733 u35 35),Z466⟩,⟨Z1304,(R (R Z5183 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R u124 Z2984 124),Z6773,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z722,(R Z4274 u20 20),Z722,Z722⟩,⟨(R u124 Z1452 124),(R Z5354 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6192,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7345,(R u65 Z129 65)⟩,⟨Z1026,Z4779,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6474,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3765,Z7633,(R Z352 u103 103)⟩,⟨Z1170,Z5062,Z1170,Z1170⟩,⟨Z1943,(R (R Z5798 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2754,Z6662,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z513 12),Z4122,(R Z7771 u35 35),(R u12 Z513 12)⟩,⟨Z1345,(R (R Z5231 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u108 Z2166 108),Z6056,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3031 124),Z6833,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4336,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6246,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3267,Z7106,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3585,Z7373,(R u65 Z221 65)⟩,⟨Z1042,Z4799,Z1042,Z1042⟩,⟨(R Z1762 u66 66),Z5607,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2553 113),Z6516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3843,(R Z7659 u35 35),(R u16 Z368 16)⟩,⟨Z1203,Z5091,Z1203,Z1203⟩,⟨Z1969,(R (R Z5865 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z561 u76 76),Z4172,Z7803,(R Z561 u76 76)⟩,⟨Z1375,Z5267,Z1375,Z1375⟩,⟨(R u108 Z2217 108),Z6094,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3089 124),Z6858,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4498 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6292,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,(R Z7179 u35 35),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7257 u35 35),(R u65 Z30 65)⟩,⟨Z936,(R (R Z4606 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1566 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u44 44),Z6408,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z282,Z3677,Z7523,Z282⟩,⟨Z1124,Z4844,Z1124,Z1124⟩,⟨(R u108 Z1849 108),(R (R Z5694 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z6568,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3883,Z7707,(R Z404 u80 80)⟩,⟨(R Z1250 u120 120),Z5147,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨Z2942,Z6752,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4240 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R Z5334 u20 20),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6150,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3170,(R Z6950 u35 35),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7309,(R u1 Z91 1)⟩,⟨Z986,Z4761,Z986,Z986⟩,⟨Z1624,Z5531,Z1624,Z1624⟩,⟨(R u113 Z2508 113),Z6448,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3722,Z7563,Z328⟩,⟨Z1144,Z4889,Z1144,Z1144⟩,⟨Z1867,(R (R Z5743 u56 56) u120 120),Z1867,Z1867⟩,⟨(R Z2677 u120 120),Z6608,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z478,Z4008,(R Z7738 u35 35),Z478⟩,⟨Z1316,(R Z5194 u20 20),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6777,Z2991,Z2991⟩⟩,⟨⟨Z767,(R Z4280 u20 20),Z767,Z767⟩,⟨(R u29 Z1470 29),(R Z5362 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6202,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3233,Z7033,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3546,Z7354,(R Z164 u20 20)⟩,⟨Z1030,(R Z4784 u20 20),Z1030,Z1030⟩,⟨Z1712,(R (R Z5577 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3794,Z7639,Z356⟩,⟨Z1181,(R (R Z5069 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1948,Z5810,Z1948,Z1948⟩,⟨Z2768,Z6673,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),Z4130,(R Z7775 u35 35),(R u12 Z522 12)⟩,⟨Z1350,(R (R Z5243 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u108 Z2176 108),Z6064,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3038,(R Z6839 u35 35),Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4378,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1496 93),(R Z5385 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6256,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3290 u56 56) u60 60),Z7117,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3595,Z7390,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),(R (R Z5634 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z6530,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,Z3850,Z7673,Z372⟩,⟨(R Z1222 u20 20),Z5104,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1974,Z5922,Z1974,Z1974⟩,⟨(R u39 Z2807 39),Z6704,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4188,Z7835,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨(R u108 Z2222 108),Z6108,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3093 124),Z6869,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z6360,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,Z7184,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37223 ok37223)
