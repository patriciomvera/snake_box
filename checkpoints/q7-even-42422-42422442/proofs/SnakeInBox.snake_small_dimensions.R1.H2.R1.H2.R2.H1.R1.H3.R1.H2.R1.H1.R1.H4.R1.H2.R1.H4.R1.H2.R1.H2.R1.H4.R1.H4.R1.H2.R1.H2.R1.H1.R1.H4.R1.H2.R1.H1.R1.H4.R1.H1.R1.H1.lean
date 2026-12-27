import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 1153011673687425032) (lf 57349)) (node (lf 990895282651873428) (lf 1144008874291871788) (lf 8781478931584518651940) (lf 990895282651873428)) (node (lf 1548459) (lf 918833285130780712) (lf 1548459) (lf 1548459)) (node (lf 14430150809) (lf 1044920335231418382) (lf 14430150809) (lf 14430150809))) (node (node (lf 40134925950981) (lf 3375405) (lf 90169483231246) (lf 40134925950981)) (node (lf 89464347826477860678582308) (lf 14362632278) (lf 8781587028970692018232) (lf 89464347826477860678582308)) (node (lf 1153027620096901296) (lf 9371954890327439704108) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 13288824902) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 122887) (lf 3539297) (lf 8560226080294565445652) (lf 122887)) (node (lf 8781442908838841073806) (lf 9371810759746200797200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012101) (lf 116560447045686) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1044931880975925296) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 918841536568459288) (lf 108863462883376) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 139648178307096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 1130504670667014152) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 1130538760359821392) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7231952413996934955016) (lf 1597579)) (node (lf 1351717) (lf 12080021539) (lf 9002803832771928522790) (lf 1351717)) (node (lf 4362575917) (lf 963880277192015912) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939))) (node (node (lf 684626317392527492) (lf 3522875) (lf 7305649321597894688782) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 6420151563962208682000) (lf 8781587035567761784900) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 16846340214) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398543) (lf 3309941) (lf 7305649325995941199894) (lf 44533509398543)) (node (lf 26941055115281) (lf 8264843990133075312664) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388921869) (lf 9371900858127027437632) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833233580) (lf 1130531062167699512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 108864805060676) (lf 5838675991)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912724066449) (lf 698136016963354636) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783975) (lf 1130538762373087342) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 1153035862943596552) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 1153052357631524902) (lf 88858040197222780681601030)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 747682760361295894) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3293511) (lf 8781713106670514438158) (lf 42334217707533)) (node (lf 130304812884133) (lf 783705503087001616) (lf 1153049061915164752) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 7379562419573154644020) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 1130537657895387172) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3506559) (lf 7674737329858134196246) (lf 97316510998665)) (node (lf 864788446912544912) (lf 7822194189957278826520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 117661435084876) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1130533261996294212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386017198226) (lf 95668450738216) (lf 130855843250256) (lf 963870386017198226)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929188018558074372242) (lf 1130512367516958732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 7305577260705321746440) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 114358605185036) (lf 4764852231)) (node (lf 31339370061863) (lf 13423108168) (lf 1153030368069730352) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 7822284272944942678060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 1107970730551590934) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3424599) (lf 130851816718356) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 7084333429808762830864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101424440460528091144) (lf 9371909858729212428340) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 1143993478645571600) (lf 129753378816036) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 135250333098102) (lf 7449747527) (lf 7449747527)) (node (lf 1657385143260282928) (lf 1130534361642156102) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10268893321) (lf 1597480) (lf 6494001601647080685604) (lf 10268893321)) (node (lf 12416639129) (lf 819749693805658152) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1130485979371716622) (lf 65426781003799) (lf 65426781003799)) (node (lf 1040507) (lf 101164197019656) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067233) (lf 8707610875103090622472) (lf 77978150488493595035746308)) (node (lf 19193315342) (lf 918829992434565166) (lf 1153030367264423972) (lf 19193315342)) (node (lf 1564843) (lf 864791188308672552) (lf 1564843) (lf 1564843)) (node (lf 1761433) (lf 1071941932995690510) (lf 1761433) (lf 1761433))) (node (node (lf 40134926082057) (lf 3408175) (lf 107761669537806) (lf 40134926082057)) (node (lf 11611234443) (lf 1144031966183538774) (lf 9003056044246666379320) (lf 11611234443)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 843843) (lf 16846028880) (lf 843843) (lf 843843))) (node (node (lf 783705509597364358) (lf 3178857) (lf 1153051256911921172) (lf 783705509597364358)) (node (lf 1450033) (lf 9371846788543219826704) (lf 1450033) (lf 1450033)) (node (lf 14027399305) (lf 123157516910646) (lf 14027399305) (lf 14027399305)) (node (lf 128108541542600) (lf 1071953478740197424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670533) (lf 10201096216) (lf 130853695766576) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 864776894657396764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223377) (lf 1130512367248523272) (lf 6510223377) (lf 6510223377)) (node (lf 1103514964915290292) (lf 1071984265065775208) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3211529) (lf 8707691939896383438856) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1144013272338382900) (lf 8707691956389057855526) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 954875276826345512) (lf 4094009373) (lf 4094009373)) (node (lf 1558312547454173258) (lf 936833944576983060) (lf 1558312547454173258) (lf 1558312547454173258))) (node (node (lf 900803498022609030) (lf 3440961) (lf 9076536752677232869390) (lf 900803498022609030)) (node (lf 90673421238059478307602444) (lf 7379382255796850196496) (lf 1153051260133146692) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 9371846805035894243374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 792723704772952100) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398537) (lf 3252619) (lf 6789194535126662774806) (lf 44533509398537)) (node (lf 3288702993) (lf 810731499300388888) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 1098979474550980664) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47832446984211) (lf 900827138327379996) (lf 130855037943876) (lf 47832446984211)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 1130485979237498892) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 140754334695542) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 1153051256106614792) (lf 11074117765)) (node (lf 100617059360903) (lf 963877535526600768) (lf 9076626843361478115376) (lf 100617059360903)) (node (lf 516143) (lf 7527082324569524437036) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 882790749182656534) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3391821) (lf 7674521155976508391444) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 918813493921382416) (lf 1153052360450097232) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 828753601303609382) (lf 15638241445) (lf 15638241445))) (node (node (lf 792713258540826760) (lf 107212047712272) (lf 8707800033984021921814) (lf 792713258540826760)) (node (lf 3557187603) (lf 7379481339386699038744) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 117661971955796) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1130537660042870852) (lf 7449976937) (lf 7449976937))) (node (node (lf 1253401) (lf 107214597963816) (lf 129757942218856) (lf 1253401)) (node (lf 35737953558553) (lf 7822338307344378200092) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308438262509879364) (lf 1130531059214909452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248985321) (lf 9076464691784659927048) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 135249326424076) (lf 9597689991)) (node (lf 57728185999399) (lf 1144024264971190339) (lf 8707908134668730171440) (lf 57728185999399)) (node (lf 1441187618913452080) (lf 9371810775139363586092) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 139653010940118) (lf 11006861348) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 1153011674492731412) (lf 6346382602072256233604)) (node (lf 97318524510375) (lf 95667175669776) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512069) (lf 7527136373262611120182) (lf 13490512069) (lf 13490512069)) (node (lf 6912794663) (lf 1107976778201088038) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 878287699444989976) (lf 96768163708966) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 1130481580922486792) (lf 5033746447) (lf 5033746447)) (node (lf 16577896691) (lf 1130538759688732742) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393365) (lf 810742494416699427) (lf 8707610890496253411364) (lf 12416393365)) (node (lf 12953526425) (lf 954857684640038952) (lf 12953526425) (lf 12953526425)) (node (lf 1540295949585891350) (lf 747682759824424974) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056435) (lf 127552476479496) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 141304291655872) (lf 7231916385199915925512) (lf 1335429)) (node (lf 303139) (lf 13087653934) (lf 1153049058962374692) (lf 303139)) (node (lf 1466523) (lf 1008906378532012072) (lf 1466523) (lf 1466523)) (node (lf 1745097) (lf 1130538755930636302) (lf 1745097) (lf 1745097))) (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 129751902421006) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 15033983072) (lf 9076870042139403075640) (lf 8633859947400709554314)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 15838699628) (lf 1925349) (lf 1925349))) (node (node (lf 95667176464518) (lf 3375473) (lf 108861718052886) (lf 95667176464518)) (node (lf 3288719405) (lf 123154966773776) (lf 3288719405) (lf 3288719405)) (node (lf 630859) (lf 109964048269376) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 140754334122032) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 1144021517937393688) (lf 107764488110136) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 10469310492) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 1130531058946473992) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 1130538761970434152) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 125906229436549) (lf 963877534855512118) (lf 8707800042780114944038) (lf 125906229436549)) (node (lf 12685058221) (lf 1008923970718318632) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413))) (node (node (lf 9597722763) (lf 3547567) (lf 7674638246268285353998) (lf 9597722763)) (node (lf 130303739125925) (lf 83572547584016) (lf 8781587036667273412678) (lf 130303739125925)) (node (lf 8412670172895966150788) (lf 117659421818926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 7305739397988488773654) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 918817891967893528) (lf 4362477585) (lf 4362477585)) (node (lf 51132458639373) (lf 116561655005256) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 140754334187576) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 1008892084880957468) (lf 127556637229126) (lf 100615582834835)) (node (lf 135801968320663) (lf 9371756723147742019612) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008921229187940496) (lf 738675560435449868) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310323415) (lf 6493884492663606050824) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 6493893502061884063756) (lf 13221798021)) (node (lf 1035927981531652258) (lf 13087801408) (lf 8560172052492199690288) (lf 1035927981531652258)) (node (lf 12953575599) (lf 7084369473998944649260) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 936833944711200790) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3457359) (lf 91269397528596) (lf 112710479093899)) (node (lf 1433647) (lf 6641602564839673528336) (lf 1153052362329145452) (lf 1433647)) (node (lf 40136939708425) (lf 9371846808334429126708) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489248256136) (lf 878301992559493136) (lf 1153052356557783062) (lf 936845489248256136)) (node (lf 16308936883) (lf 9371729699350954491928) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944113) (lf 140754334285892) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759285257) (lf 109964249595944) (lf 130857722298476) (lf 31337759285257)) (node (lf 31339638497305) (lf 116558702215196) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804037) (lf 1130534357749841932) (lf 14832804037) (lf 14832804037)) (node (lf 16443580601) (lf 7231799291609604079624) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 7674638245168773726220) (lf 10134610055)) (node (lf 57727649128485) (lf 13691543628) (lf 1153051258790969392) (lf 57727649128485)) (node (lf 141300197728441) (lf 7822338316140471222316) (lf 141300197728441) (lf 141300197728441)) (node (lf 23623114844) (lf 11812429872) (lf 23623114844) (lf 23623114844))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 8560117993903508357140) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 98965710602256) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 105565330604086) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 828759098861748272) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 810731500307120152) (lf 114360350015526) (lf 46732801187861)) (node (lf 134702322573477) (lf 7896107267041817853976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1504246260973486094) (lf 16845438984) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880243) (lf 1130531063778312272) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 864785697394393132) (lf 7305703376888051138596) (lf 1269907)) (node (lf 499755) (lf 819750793317302312) (lf 499755) (lf 499755)) (node (lf 16577650887) (lf 828747553117241358) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884832141374) (lf 135249057988616) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 8707655911099364409352) (lf 1335431)) (node (lf 1351843) (lf 900818886352986164) (lf 1153056755543883812) (lf 1351843)) (node (lf 2056347) (lf 1008911876090232872) (lf 2056347) (lf 2056347)) (node (lf 15101141145) (lf 738675560972320788) (lf 15101141145) (lf 15101141145))) (node (node (lf 110510650499207) (lf 3277113) (lf 6125057700878335901710) (lf 110510650499207)) (node (lf 26941055082509) (lf 17047249022) (lf 8707755023276515573828) (lf 26941055082509)) (node (lf 46734412128261) (lf 7822284274044454305838) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 16375832692) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3178869) (lf 130851950936086) (lf 26939175854093)) (node (lf 35737416622097) (lf 6715317487938654404632) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1130512370469748792) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 774704902311346204) (lf 129754720993336) (lf 1237015)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 1130534357481406472) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086115580952630) (lf 1130537662727225452) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 1153030365385375752) (lf 2483200005)) (node (lf 1026919682161262724) (lf 13087719478) (lf 9003056034351061729318) (lf 1026919682161262724)) (node (lf 1564735) (lf 1144037459110920232) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 140754333892628) (lf 2056415) (lf 2056415))) (node (node (lf 1155085) (lf 3293509) (lf 8781587005880947834894) (lf 1155085)) (node (lf 103915728511117) (lf 7084252365015470014480) (lf 1153051260267364422) (lf 103915728511117)) (node (lf 6912925767) (lf 139649654702126) (lf 6912925767) (lf 6912925767)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 3383707) (lf 7305793441184017317910) (lf 114908697059469)) (node (lf 106114751766673) (lf 6420241640352802766872) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 139651399532616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1130517868833275972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145171) (lf 1144000075715338268) (lf 135253218738246) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 7379562406379015110684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309199059) (lf 1130500272888872972) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 6493893499862860808200) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 96766418878476) (lf 2617319431)) (node (lf 26940786663461) (lf 954873085252239432) (lf 7674737344151785357360) (lf 26940786663461)) (node (lf 17114325167) (lf 100067101294636) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1130533258909286422) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787525) (lf 3391829) (lf 108861583835156) (lf 112709673787525)) (node (lf 25841409253391) (lf 7527046280379342618640) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 7896161325630509187124) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 107763145932836) (lf 10134659219)) (node (lf 1482805) (lf 8264952076524132401176) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 90170356359204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315529777) (lf 1130531063107223622) (lf 7315529777) (lf 7315529777))) (node (node (lf 1261038683667202056) (lf 117660831105064) (lf 17181818990) (lf 1261038683667202056)) (node (lf 101717107974297) (lf 123155772080156) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 140747891376140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105529) (lf 1153003977105915912) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 81373390077966) (lf 13355901063)) (node (lf 31339370061833) (lf 963886881576763476) (lf 8707746009480191049784) (lf 31339370061833)) (node (lf 9445602264933595545776) (lf 8265105209906579554348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 16845832248) (lf 17248821471) (lf 17248821471))) (node (node (lf 3154255887) (lf 3440993) (lf 8560172037099036901396) (lf 3154255887)) (node (lf 131404458746023) (lf 7379562399781945344016) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 878307490654584856) (lf 135251071254566) (lf 99516339626131)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 1130494775062216712) (lf 5436448841) (lf 5436448841)) (node (lf 1675403390463148084) (lf 1130534362313244752) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1279072875734867980) (lf 954857684640038947) (lf 1153018272636338212) (lf 1279072875734867980)) (node (lf 417835) (lf 1008901980485435432) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 891797947900542990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953151) (lf 6789140484234552836104) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 6494001586253917896712) (lf 90119)) (node (lf 990895282651873420) (lf 1144021519279570988) (lf 7305793448880598712356) (lf 990895282651873420)) (node (lf 1548443) (lf 954862082686615592) (lf 1548443) (lf 1548443)) (node (lf 1843415) (lf 1130531059349127182) (lf 1843415) (lf 1843415))) (node (node (lf 22541666230281) (lf 3391789) (lf 91268994875406) (lf 22541666230281)) (node (lf 89464347826477860678565896) (lf 14362001475) (lf 1153035866164822072) (lf 89464347826477860678565896)) (node (lf 565315) (lf 139649520484396) (lf 565315) (lf 565315)) (node (lf 843877) (lf 13288562758) (lf 843877) (lf 843877))) (node (node (lf 385039) (lf 3162467) (lf 8707800032884510294036) (lf 385039)) (node (lf 8781505959783715651726) (lf 7527172381168909221904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13490495625) (lf 8265105215404137693238) (lf 13490495625) (lf 13490495625)) (node (lf 7047028777) (lf 1130531061630828592) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190661) (lf 954870333587488792) (lf 114361021104176) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 774704900767809564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 663625) (lf 882790748243132424) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 140754334384208) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7305739390291907379208) (lf 1335443)) (node (lf 29140078370853) (lf 12080930868) (lf 9076590809066900946982) (lf 29140078370853)) (node (lf 4362575901) (lf 1008916274136809512) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 882790749048438804) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3350935) (lf 8560027918612425900046) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 6641512492847125954576) (lf 1153035866970128452) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 7527172397661583638574) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 2097307) (lf 1925315) (lf 1925315))) (node (node (lf 26939175837705) (lf 3342709) (lf 6494001593950499291158) (lf 26939175837705)) (node (lf 3288703017) (lf 85772107743256) (lf 3288703017) (lf 3288703017)) (node (lf 59928551710789) (lf 8265105220901695832128) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 1130533261190987832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 878300893853155356) (lf 114362363281476) (lf 47832447000599)) (node (lf 105015777091751) (lf 95667980976156) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 1130481581190922252) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 140753461534830) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8707908112678497615880) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 918839888039215168) (lf 7305739412282139934768) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 95669054717996) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 792718756635082774) (lf 2056395) (lf 2056395))) (node (node (lf 42334217805837) (lf 3375433) (lf 1153051256509267982) (lf 42334217805837)) (node (lf 130303739076749) (lf 819734300642836496) (lf 8781713142954398154832) (lf 130303739076749)) (node (lf 963880284776317062) (lf 7527136372163099492404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 140748495478820) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697043081) (lf 3539327) (lf 8560181045397803286550) (lf 114908697043081)) (node (lf 105564995960976) (lf 8264916047727113371672) (lf 105564995960976) (lf 105564995960976)) (node (lf 112713566560397) (lf 9371909871923351961676) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 1071964473856475204) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7896026202252887867526) (lf 98966985670696) (lf 134154378182736) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 105563585773596) (lf 31339772813353) (lf 31339772813353)) (node (lf 1744981) (lf 936833944040112140) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 7674512142180183867400) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 127552744914956) (lf 2617434119)) (node (lf 26940786663433) (lf 13422362691) (lf 8560226095687728234544) (lf 26940786663433)) (node (lf 1441187619047702584) (lf 7896071249239915102252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1130538756467507222) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093893) (lf 3473751) (lf 135249863294996) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 7379481334988652527632) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12101532530700077023240) (lf 123157382692916) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 1144021517400522768) (lf 130852890460196) (lf 1220629)) (node (lf 64325255864341) (lf 100065759117336) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 698134917183275016) (lf 5436399631) (lf 5436399631)) (node (lf 1657385142991847472) (lf 1098987171132375110) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12416393367) (lf 139648916504616) (lf 6789149506826970382372) (lf 12416393367)) (node (lf 106115288703129) (lf 864785690750451752) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426780905495) (lf 10403037198) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 107761266884616) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1106053) (lf 17249067201) (lf 9002758780282980319240) (lf 1106053)) (node (lf 19193643030) (lf 11677319203) (lf 8707908128071660404772) (lf 19193643030)) (node (lf 1564827) (lf 900819985864507432) (lf 1564827) (lf 1564827)) (node (lf 15101239497) (lf 1071934784895041550) (lf 15101239497) (lf 15101239497))) (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 108861181181966) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 15033172003) (lf 1153049060304551992) (lf 15772000427)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 15570526312) (lf 942147) (lf 942147))) (node (node (lf 79174434898054) (lf 3211625) (lf 1153052356423565332) (lf 79174434898054)) (node (lf 26941189365801) (lf 112159850332176) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1130534360165761072) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 13087473688) (lf 134152230699056) (lf 117110136348821)) (node (lf 1499191) (lf 918820090991149084) (lf 1499191) (lf 1499191)) (node (lf 663569) (lf 936833943771676680) (lf 663569) (lf 663569)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3227913) (lf 8781478916191355863048) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 8781478932684030279718) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 1008918473160097832) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1130517865612050452) (lf 1827037) (lf 1827037))) (node (node (lf 900803498022609028) (lf 3473729) (lf 1153011674090078222) (lf 900803498022609028)) (node (lf 97318390292645) (lf 7526956208386795044880) (lf 1153052359644790852) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 8265060175009817395246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 828752501791981604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035244958226898321416) (lf 3309943) (lf 8707655918795945803798) (lf 10035244958226898321416)) (node (lf 35737416572945) (lf 819738698689347608) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130537659237564472) (lf 1957999) (lf 1957999))) (node (node (lf 5838659591) (lf 918841536836894748) (lf 135253084520516) (lf 5838659591)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912656949392) (lf 10403020812) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577650871) (lf 5239505895649074839560) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3326231) (lf 1153052355618258952) (lf 13221601413)) (node (lf 127005875364007) (lf 12885426211) (lf 1153022671488221232) (lf 127005875364007)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3440973) (lf 8559964871516177481748) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 963849490866176016) (lf 8781713156148537688168) (lf 8707709976289488486540)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413))) (node (node (lf 936828446616682632) (lf 774698305241579536) (lf 1153035863883120662) (lf 936828446616682632)) (node (lf 7717953587) (lf 7895990173451506008088) (lf 7717953587) (lf 7717953587)) (node (lf 121510062301325) (lf 9371909876321398472788) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 1107993270875504708) (lf 7449976913) (lf 7449976913))) (node (node (lf 13745439023113) (lf 105564055535656) (lf 130857453863016) (lf 13745439023113)) (node (lf 31339772715033) (lf 7896125283639350624284) (lf 31339772715033) (lf 31339772715033)) (node (lf 12544200348022960848916) (lf 1062934733606715404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105589) (lf 1153002877594271752) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 17181016076) (lf 10134560903)) (node (lf 57727112241161) (lf 1144024269602144328) (lf 8781695110963702595632) (lf 57727112241161)) (node (lf 106115691389105) (lf 7527172396562072010796) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 16845668388) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 6789149498030877360148) (lf 7526974222789667537028)) (node (lf 97318524510351) (lf 9371729694952907980816) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 7822284278442500816950) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 89620398538776) (lf 101166210285606) (lf 46731190542357)) (node (lf 101716973740197) (lf 105563317338136) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698319) (lf 1130484879457419272) (lf 7449698319) (lf 7449698319)) (node (lf 16443662547) (lf 140750777180230) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393353) (lf 810742501865848876) (lf 9002758795676143108132) (lf 12416393353)) (node (lf 864792845495992472) (lf 1008900880973791272) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430134471) (lf 1130494775464869902) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 129751499767816) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 7305703361494888349704) (lf 1597573)) (node (lf 319523) (lf 1144009973803499566) (lf 9003074047650059616292) (lf 319523)) (node (lf 2056371) (lf 12214255656) (lf 2056371) (lf 2056371)) (node (lf 14295834777) (lf 140754333843470) (lf 14295834777) (lf 14295834777))) (node (node (lf 79791760605869320014209030) (lf 3424567) (lf 130851414065166) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 17046683683) (lf 1153052358839484472) (lf 1417261)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 16846258284) (lf 1990885) (lf 1990885))) (node (node (lf 95667109314694) (lf 3457393) (lf 114359276273686) (lf 95667109314694)) (node (lf 35737416622121) (lf 139647641436176) (lf 35737416622121) (lf 35737416622121)) (node (lf 876619) (lf 7822338327135587500096) (lf 876619) (lf 876619)) (node (lf 16040943819) (lf 882806692436803640) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 89620666974236) (lf 108863999754296) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 6641602571436743295004) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395921) (lf 1062934733338279944) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086116386390070) (lf 140754334580840) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1409392645) (lf 3457291) (lf 1153029265873731592) (lf 1409392645)) (node (lf 810742502000967812) (lf 12214255651) (lf 8781587019075087368230) (lf 810742502000967812)) (node (lf 12685058205) (lf 14362001448) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 1130534358286712852) (lf 1810587) (lf 1810587))) (node (node (lf 13624254603) (lf 3178821) (lf 8560081961807954444302) (lf 13624254603)) (node (lf 103915728511141) (lf 702640709391581200) (lf 1153035867104346182) (lf 103915728511141)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 7674674279463350894614) (lf 10035389090457605734408)) (node (lf 106114751783085) (lf 1008889885857480728) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 117661166649416) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 891820488761327684) (lf 909359) (lf 909359))) (node (node (lf 118207768879251) (lf 10940022812) (lf 129755660517446) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 7674476113383164837896) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1105927) (lf 3375389) (lf 7674485122781442850828) (lf 1105927)) (node (lf 1035923583015338118) (lf 1144019869408149568) (lf 8707746005082144538672) (lf 1035923583015338118)) (node (lf 17114341567) (lf 7379517379178834346028) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 1130517865746268182) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3490127) (lf 96766955749396) (lf 112711552835723)) (node (lf 26941189316623) (lf 6715389541134645952528) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874311) (lf 7822338320538517733428) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248239752) (lf 878307490117713936) (lf 91270471270436) (lf 936845489248239752)) (node (lf 12282388627) (lf 6715425574329711493144) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 139652339056726) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449747505) (lf 936857584546742342) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261021641035644936) (lf 112161125400616) (lf 135255768875116) (lf 1261021641035644936)) (node (lf 35737953443865) (lf 8265105201110486532124) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443416773) (lf 1098963530625744908) (lf 16443416773) (lf 16443416773)) (node (lf 2007225) (lf 7305586267904576503816) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 8560226075896518934540) (lf 11208351879)) (node (lf 31338833158153) (lf 13690830915) (lf 1153052358302613552) (lf 31338833158153)) (node (lf 141300197728433) (lf 112161729380396) (lf 141300197728433) (lf 141300197728433)) (node (lf 193520556802128) (lf 11812167728) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7527046286980976582788) (lf 3318163) (lf 1153022669609173012) (lf 7527046286980976582788)) (node (lf 131404458762415) (lf 7084369458605781860368) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 9371810780636921724982) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 878300893584719896) (lf 127554489745446) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 109961363914776) (lf 103916265447589) (lf 103916265447589)) (node (lf 1504262754050588686) (lf 738675560167014408) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 1062963871671484496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 900827139401121836) (lf 8560081973902582349860) (lf 1269899)) (node (lf 1007677) (lf 864786790262095912) (lf 1007677) (lf 1007677)) (node (lf 14430036119) (lf 1130504671069667342) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884832075838) (lf 17180983304) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 8781442887394336833544) (lf 1597575)) (node (lf 1368227) (lf 900827139937992756) (lf 6789194543922755797030) (lf 1368227)) (node (lf 9224227824150015983770) (lf 12885426216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843353) (lf 1130493676355878932) (lf 1843353) (lf 1843353))) (node (node (lf 84122371432581) (lf 3359035) (lf 6493992582353198022670) (lf 84122371432581)) (node (lf 59926672416805) (lf 5756068777307456864272) (lf 1153030369411907652) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 7896071250339426730030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 16846323828) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3195253) (lf 135249997512726) (lf 44531361898509)) (node (lf 4362477615) (lf 7084252369413516525592) (lf 4362477615) (lf 4362477615)) (node (lf 15772246155) (lf 9371864829330008408128) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 936849887965347896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910035) (lf 878296495806578716) (lf 130854232637496) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 7822194192156302082076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436416017) (lf 1130537656016338952) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 140754334613612) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 8560226073697495678984) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 1153049059096592422) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 17046683688) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971))) (node (node (lf 42333143932939) (lf 3342661) (lf 1153035863346249742) (lf 42333143932939)) (node (lf 130304812916909) (lf 7822122127965194256400) (lf 1153052359779008582) (lf 130304812916909)) (node (lf 5839052807) (lf 8264961099116549947444) (lf 5839052807) (lf 5839052807)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3408255) (lf 7674728322658879438870) (lf 97316511015049)) (node (lf 864788446912544912) (lf 6715389545532692463640) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082885) (lf 7896161338824648720460) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 1044942876092203076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 1144021518205829148) (lf 17181491270) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 7527136358968959959068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1130504670935449612) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 7674485120582419595272) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 101164465455116) (lf 4764803079)) (node (lf 31338833174565) (lf 963880277192015939) (lf 8560181059691454447664) (lf 31338833174565)) (node (lf 1144019871287656622) (lf 9371765739143089799212) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101304989) (lf 1071941933532561430) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3424597) (lf 114359142055956) (lf 95118293082253)) (node (lf 34637770711055) (lf 94567664025616) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120437257) (lf 116560312827956) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 10939924496) (lf 108862657576996) (lf 12013707411)) (node (lf 64325255864371) (lf 98966247473176) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132620) (lf 96767426125872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047094321) (lf 1062958374113345606) (lf 7047094321) (lf 7047094321))) (node (node (lf 84122774184073) (lf 123156241842216) (lf 135256305746036) (lf 84122774184073)) (node (lf 12416639157) (lf 139648446742556) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 1908921) (lf 90169080578056) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 82472901722126) (lf 13356032135)) (node (lf 57728186064937) (lf 14228414548) (lf 8560181064089500958776) (lf 57728186064937)) (node (lf 1153027620231151800) (lf 117659287601196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305041) (lf 13154607172) (lf 15101305041) (lf 15101305041))) (node (node (lf 139279) (lf 3473761) (lf 8707745989688981749780) (lf 139279)) (node (lf 131403384938639) (lf 7527136352371890192400) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399365) (lf 7896125297933001785398) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 900803493190197272) (lf 17181229094) (lf 117110136283283)) (node (lf 103915996881045) (lf 8265105198911463276568) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 792718755695558664) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 1098992668690514000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 103914386137229) (lf 11544059948) (lf 7305739405685070168100) (lf 103914386137229)) (node (lf 11585104751533025017898) (lf 11677319208) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101255893) (lf 1130512367651176462) (lf 15101255893) (lf 15101255893)) (node (lf 141304358887615) (lf 8560027915313891016712) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 548875) (lf 9445881521099197104318) (lf 6789149491433807593480) (lf 548875)) (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 8560181053094384680996) (lf 8117414155484147122316)) (node (lf 2056381) (lf 1008905279020367912) (lf 2056381) (lf 2056381)) (node (lf 15101255833) (lf 1062934733740933134) (lf 15101255833) (lf 15101255833))) (node (node (lf 40133852274697) (lf 3457325) (lf 96766553096206) (lf 40133852274697)) (node (lf 3154485291) (lf 14362894422) (lf 8707908139066776682552) (lf 3154485291)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 942181) (lf 16845946950) (lf 942181) (lf 942181))) (node (node (lf 96216999387275) (lf 3309923) (lf 1153035863748902932) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 8265042144118633463824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1062946279485440048) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136316053) (lf 963877532842246168) (lf 127555160834096) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 783712100156768284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436416017) (lf 1130511267736879112) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 1062977065811017832) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7674674271766769500168) (lf 1597587)) (node (lf 55528894341157) (lf 12080144436) (lf 1153018272770555942) (lf 55528894341157)) (node (lf 4094074925) (lf 13422362664) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011))) (node (node (lf 900799099506311300) (lf 3375425) (lf 8707601871202370748430) (lf 900799099506311300)) (node (lf 90673421184014633310388236) (lf 6715299469142098378768) (lf 8707908145663846449220) (lf 90673421184014633310388236)) (node (lf 125908377247941) (lf 7896107279136445759534) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 2097403) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 3162487) (lf 6789149499130388987926) (lf 44531361882121)) (node (lf 35737416605713) (lf 9371648634557661675544) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 117660629778496) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833036972) (lf 1071957876786708536) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3691175955) (lf 878301993364799516) (lf 127556503011396) (lf 3691175955)) (node (lf 135802505339063) (lf 9371729701549977747484) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 698139315498287116) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 140754334629998) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 1153049057083326472) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 8560118009296671146032) (lf 88859811120682653817520134)) (node (lf 516151) (lf 9371729710346070769708) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 1130500273559961622) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 3408201) (lf 1153052356020912142) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 864770297587630096) (lf 9003074071839315427408) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 7896071253637961613364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559501) (lf 702640711203520528) (lf 1153030366324899862) (lf 114910844559501)) (node (lf 105564995944592) (lf 94568200896536) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510062301381) (lf 123158993305676) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 1130534361507938372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 963870386017198214) (lf 107214463729704) (lf 135253889826896) (lf 963870386017198214)) (node (lf 31339772813337) (lf 7822320292945868685340) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135158341) (lf 1130517865075179532) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577798329) (lf 8559955857719852957704) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 129751768203276) (lf 4764917767)) (node (lf 57727649128487) (lf 13423370312) (lf 8707800048277673082928) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 8265006130714777223212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114603743) (lf 140754333909014) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552835717) (lf 3490135) (lf 17181081620) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 7527055287578597376016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101532530700077006856) (lf 9371954894725486215220) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944596496403) (lf 734172511369134104) (lf 135250937036836) (lf 15944596496403)) (node (lf 64324987297813) (lf 7379562404179991855128) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 1130480481410842632) (lf 7449747471) (lf 7449747471)) (node (lf 1657384043480219696) (lf 1130537660177088582) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715094446217) (lf 783720904101576748) (lf 7305658340891777351716) (lf 101715094446217)) (node (lf 12953526453) (lf 900814488306286632) (lf 12953526453) (lf 12953526453)) (node (lf 1540295949585891398) (lf 16845488142) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1007723) (lf 108860778528776) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1138821) (lf 141304358772929) (lf 1153012773199069192) (lf 1138821)) (node (lf 19193643022) (lf 11678277678) (lf 8781695104366632828964) (lf 19193643022)) (node (lf 2056383) (lf 918834384642424872) (lf 2056383) (lf 2056383)) (node (lf 1843413) (lf 1130534357884059662) (lf 1843413) (lf 1843413))) (node (node (lf 79791760533807327459983364) (lf 3506479) (lf 114358739402766) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 15033720928) (lf 8781713129760258621496) (lf 11745452171)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 16846225512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783705509597364358) (lf 3309929) (lf 1153056754470141972) (lf 783705509597364358)) (node (lf 35737416622125) (lf 116557896908816) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638012041) (lf 139650191573046) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 1107982275759226928) (lf 7449960523) (lf 7449960523))) (node (node (lf 6641530511650192507012) (lf 1144003925751349272) (lf 135251742343216) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 954848888546983964) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 1130517864806744072) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 1130537662458789992) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 1153022668803866632) (lf 1409359877)) (node (lf 99517413499013) (lf 900819985864613942) (lf 9002839861568947552294) (lf 99517413499013)) (node (lf 12953559213) (lf 13690830888) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643))) (node (node (lf 1006739467) (lf 3506497) (lf 1153012773601722382) (lf 1006739467)) (node (lf 97318390292621) (lf 7822104113566684741648) (lf 8560226107782356140102) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1130504672546062372) (lf 1876069) (lf 1876069))) (node (node (lf 82209907429028706310520840) (lf 3342711) (lf 9076590800270807924758) (lf 82209907429028706310520840)) (node (lf 4362477609) (lf 864774695634141208) (lf 4362477609) (lf 4362477609)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 909415) (lf 1130538758749208632) (lf 909415) (lf 909415))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 17181474884) (lf 5838921751)) (node (lf 105015642742935) (lf 8264952078723155656732) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159329734800) (lf 9396248588) (lf 123159329734800) (lf 123159329734800)) (node (lf 140204310421719) (lf 5460866824533992112136) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 78074720927756) (lf 11074183301)) (node (lf 127005338427527) (lf 12886237248) (lf 7305793455477668479024) (lf 127005338427527)) (node (lf 1040447) (lf 8264952087519248678956) (lf 1040447) (lf 1040447)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3457357) (lf 1153003977911222292) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 9664004112) (lf 1153051262549065832) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 8265042163909842763828) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638247921714299016) (lf 878296495001272336) (lf 8707908120375079010326) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 8264925054926368129048) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 123159530176596) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 1130538759554515012) (lf 7449976881) (lf 7449976881))) (node (node (lf 31337759301653) (lf 109962102112296) (lf 135255500439656) (lf 31337759301653)) (node (lf 35737953542185) (lf 112160655638556) (lf 35737953542185) (lf 35737953542185)) (node (lf 14295916741) (lf 1130533258238197772) (lf 14295916741) (lf 14295916741)) (node (lf 17248985273) (lf 82472499068936) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 7305649320498383061004) (lf 11208302727)) (node (lf 31339370061861) (lf 954875276826345539) (lf 1153049059767681072) (lf 31339370061861)) (node (lf 141300197744817) (lf 8265042159511796252716) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556802128) (lf 11141341222) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 1153018271562596372) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 7084360451406527102992) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 7896071254737473241142) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 140748629696550) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 107212584583192) (lf 107763280150566) (lf 46732801155093)) (node (lf 101716973740181) (lf 9371810764144247308312) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449665551) (lf 1130485978969063432) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 140754334302278) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 819749701120606252) (lf 1153012775078117412) (lf 828746454143238280)) (node (lf 516157) (lf 11543085096) (lf 516157) (lf 516157)) (node (lf 14430134423) (lf 792718756098211854) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 130851011411976) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 7674638242969750470664) (lf 1138823)) (node (lf 352291) (lf 1144021519413788718) (lf 1153051257985663012) (lf 352291)) (node (lf 1400987) (lf 900825483422728232) (lf 1400987) (lf 1400987)) (node (lf 1745049) (lf 10403086356) (lf 1745049) (lf 1745049))) (node (node (lf 79791760605869320014209028) (lf 3178809) (lf 135249460641806) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 17046986878) (lf 1153056756886061112) (lf 26941055131685)) (node (lf 46734412161093) (lf 9371765740242601426990) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 15973179502) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3482023) (lf 127553416003606) (lf 1187857)) (node (lf 26941189333009) (lf 702645107438092312) (lf 26941189333009) (lf 26941189333009)) (node (lf 614411) (lf 7896125303430559924288) (lf 614411) (lf 614411)) (node (lf 16040943787) (lf 1130511270958104632) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 107212853018652) (lf 114361557975096) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 6715389547731715719196) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448785) (lf 1130533257969762312) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086116386258998) (lf 1071986464089030764) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 7674737322161552801800) (lf 2483134469)) (node (lf 1026919682631049378) (lf 12215148598) (lf 1153035864956862502) (lf 1026919682631049378)) (node (lf 12684992669) (lf 1144031961552699432) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 1098963531162615828) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3195205) (lf 1153018271159943182) (lf 13624270987)) (node (lf 97318390243469) (lf 6346382602065745772560) (lf 8707908146763358076998) (lf 97318390243469)) (node (lf 5839069255) (lf 123156980039726) (lf 5839069255) (lf 5839069255)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724190736521) (lf 3416479) (lf 8781478923887937257494) (lf 79724190736521)) (node (lf 97318524526737) (lf 10200875032) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939109294114947140) (lf 123158724870216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735147) (lf 1130512371275055172) (lf 8523735147) (lf 8523735147))) (node (node (lf 100615582834823) (lf 10469531676) (lf 130855172161606) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7718232147) (lf 1130494775330652172) (lf 7718232147) (lf 7718232147)) (node (lf 140204310192311) (lf 5460875831733246869512) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 90169349013516) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1144021520621748288) (lf 8781532981377116962864) (lf 1035927981061849222)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 3539279) (lf 101165002326036) (lf 86321394720901)) (node (lf 61026184060967) (lf 7084324422609508073488) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453641) (lf 8265060178308352278580) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 900827137522073616) (lf 96768029491236) (lf 1204243)) (node (lf 16308953267) (lf 7379508360984463310872) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 139653010145376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 1130517868967493702) (lf 7315726417) (lf 7315726417))) (node (node (lf 1261038683667218452) (lf 112163272884264) (lf 17181802604) (lf 1261038683667218452)) (node (lf 11511025036863824265240) (lf 117658213859356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14295802005) (lf 1130537656284774412) (lf 14295802005) (lf 14295802005)) (node (lf 2105577) (lf 7674521149379438624776) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 8707908114877520871436) (lf 13355835527)) (node (lf 57728185999397) (lf 13691805772) (lf 7674728341350577111096) (lf 57728185999397)) (node (lf 141300197695665) (lf 7896161321232462676012) (lf 141300197695665) (lf 141300197695665)) (node (lf 23623114832) (lf 16845766704) (lf 23623114832) (lf 23623114832))) (node (node (lf 1171471) (lf 3375457) (lf 7305793440084505690132) (lf 1171471)) (node (lf 131403519221903) (lf 7379517363785671557136) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012103) (lf 7896107283534492270646) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 882802294390292528) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 819738699561877528) (lf 129753513033766) (lf 86321931657363)) (node (lf 103916265447573) (lf 9371846792941266337816) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262754050555918) (lf 1130493675550572552) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2007157) (lf 1130533262801600592) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 918828892922937388) (lf 8707655926492527198244) (lf 1286173)) (node (lf 516139) (lf 900815587817930792) (lf 516139) (lf 516139)) (node (lf 16577650839) (lf 882790748645785614) (lf 16577650839) (lf 16577650839)) (node (lf 14093884496544902529086) (lf 6125057697579801018376) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 9002803816279254106120) (lf 1204363)) (node (lf 1400995) (lf 954862087988478004) (lf 7305703377987562766374) (lf 1400995)) (node (lf 1548349) (lf 918844280247222312) (lf 1548349) (lf 1548349)) (node (lf 1646745) (lf 747682760227078164) (lf 1646745) (lf 1646745))) (node (node (lf 110510650499205) (lf 3391803) (lf 6789140487533087719438) (lf 110510650499205)) (node (lf 59926672416781) (lf 684626310882066448) (lf 8560226106682844512324) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 8265006131814288850990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 16510050422) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854089) (lf 3228021) (lf 17181098006) (lf 26939175854089)) (node (lf 3288719377) (lf 7379400274593406222360) (lf 3288719377) (lf 3288719377)) (node (lf 1053954476615417994) (lf 7896161332227578953792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 1130517868027969592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910023) (lf 783715955829489692) (lf 135252279214136) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 94568469331996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223377) (lf 1130538755527983112) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 1130537662861443182) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 8707800026287440527368) (lf 4630814725)) (node (lf 1368103) (lf 1144014369366499382) (lf 8781713119864653971494) (lf 1368103)) (node (lf 4362592303) (lf 6715398563727063498796) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 16845553686) (lf 1728715) (lf 1728715))) (node (node (lf 24740957921293) (lf 3162439) (lf 8707908115977032499214) (lf 24740957921293)) (node (lf 130304007577741) (lf 85771570872336) (lf 8707908152260916215888) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 100067638165556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059465) (lf 3441023) (lf 8560172038198548529174) (lf 114908697059465)) (node (lf 105564995961004) (lf 7084324427007554584600) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323595) (lf 116561923440716) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017663206) (lf 1130531062973005892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 819738705199775878) (lf 94568939094056) (lf 127557308317776) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 7822284264148849655836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 882790748511567884) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 81372987424776) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 107761535320076) (lf 1543626759)) (node (lf 22542605918217) (lf 963880284506996808) (lf 8707755012281399296048) (lf 22542605918217)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3359063) (lf 127553281785876) (lf 112710479126669)) (node (lf 61026049777679) (lf 6641611572038928285712) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 9664225296) (lf 114360215797796) (lf 14161191059)) (node (lf 29140480991253) (lf 9371756720948718764056) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 107762542403652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479536) (lf 1130533262130511942) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10268893333) (lf 1335336) (lf 17181868148) (lf 10268893333)) (node (lf 106115288719513) (lf 783720896249823272) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426781003847) (lf 698139315632504846) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153056760913526968) (lf 91268592222216) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 6051207674188580175886) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 14227767363) (lf 8560226100085774745656) (lf 57727649128457)) (node (lf 1153027620231151792) (lf 9371909854331165917228) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821469) (lf 13154345028) (lf 17248821469) (lf 17248821469))) (node (node (lf 3154255887) (lf 3490145) (lf 7674737328758622568468) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 7822284257551779889168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 112162400469046) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 936845489918836784) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 900827138058944536) (lf 101166881374256) (lf 86321931657349)) (node (lf 134702322458773) (lf 117657945423896) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 1130500272620437512) (lf 663629) (lf 663629)) (node (lf 1675403389523623988) (lf 1130537660848177232) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 846763051944411276) (lf 11543273516) (lf 8560118002699601379364) (lf 846763051944411276)) (node (lf 1564861) (lf 1144009971319816232) (lf 1564861) (lf 1564861)) (node (lf 14430150857) (lf 936833944174329870) (lf 14430150857) (lf 14430150857)) (node (lf 140203773386943) (lf 8707601867903835865096) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 8560036922513145774088) (lf 548883)) (node (lf 157234323701774) (lf 900815593925050414) (lf 8781541981979301953572) (lf 157234323701774)) (node (lf 1564851) (lf 12080021544) (lf 1564851) (lf 1564851)) (node (lf 1761481) (lf 1130533258372415502) (lf 1761481) (lf 1761481))) (node (node (lf 40134926016521) (lf 3359023) (lf 101164599672846) (lf 40134926016521)) (node (lf 11745468587) (lf 1144031961552699459) (lf 8781695115361749106744) (lf 11745468587)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 942183) (lf 13959913552) (lf 942183) (lf 942183))) (node (node (lf 96216999387271) (lf 3342691) (lf 8707908119275567382548) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 109960827043856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638077641) (lf 9371909859828724056118) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 1130533260654116912) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 10939990040) (lf 129754184122416) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 810733698323644444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794705) (lf 891797947497889800) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 1130533264412213352) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 8560117987306438590472) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 13087703092) (lf 8560118003799113007142) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 1144024264971190312) (lf 4094074909) (lf 4094074909)) (node (lf 1007691) (lf 1130512368053829652) (lf 1007691) (lf 1007691))) (node (node (lf 900803497552822404) (lf 3408193) (lf 8781388847497343172622) (lf 900803497552822404)) (node (lf 90673421238059478307651596) (lf 7084234350616960499728) (lf 1153049061109858372) (lf 90673421238059478307651596)) (node (lf 125907840311429) (lf 109962840309806) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398541) (lf 3211639) (lf 8707610882799672016918) (lf 44533509398541)) (node (lf 4362477613) (lf 783709901133512728) (lf 4362477613) (lf 4362477613)) (node (lf 59928551710733) (lf 9371909865326282195008) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 1130534360702631992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838659603) (lf 864776894858919964) (lf 129755526299716) (lf 5838659603)) (node (lf 101717107859607) (lf 7084360458003596869660) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 698140415009931276) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781975) (lf 1130538762775740532) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3162391) (lf 8781713103371979554824) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954870336271843392) (lf 8707691961886615994416) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 7084360466799689891884) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 828747553654112278) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 82473304375316) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 900799095143464976) (lf 1153051260938453072) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559497) (lf 89619861667856) (lf 8560226081394077073430) (lf 114910844559497)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 139651667968076) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1098986071620747332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870385950048390) (lf 100059182333987) (lf 17181573200) (lf 963870385950048390)) (node (lf 35737953558569) (lf 109961632350236) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023609) (lf 8781316786604770230280) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 130851279847436) (lf 4765048839)) (node (lf 31338833174537) (lf 1144024267454660680) (lf 8781587024572645507120) (lf 31338833174537)) (node (lf 1441187619047669808) (lf 105564659515436) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 17114587351) (lf 11007123492) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3539287) (lf 6789140490831622602772) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 7822203192758487072784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 139650057355316) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 1130537658029604902) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 702645109250031640) (lf 17181212708) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 7896071238244798824472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 698136016694919176) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 1107994370387132486) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876937) (lf 878297596391964716) (lf 8560036937906308562980) (lf 10268876937)) (node (lf 12416622745) (lf 918828887084204072) (lf 12416622745) (lf 12416622745)) (node (lf 1540278906820018198) (lf 738675560569667598) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2089211) (lf 114358336749576) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 6789194527430081380360) (lf 1204357)) (node (lf 157234323701774) (lf 11677491246) (lf 9003056033251550101540) (lf 157234323701774)) (node (lf 1466539) (lf 963870381587218472) (lf 1466539) (lf 1466539)) (node (lf 15101239449) (lf 1107970730014720014) (lf 15101239449) (lf 15101239449))) (node (node (lf 79791760605864921497911300) (lf 3522863) (lf 127552879132686) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 15033172035) (lf 1153051259327840312) (lf 15772016811)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581))) (node (node (lf 95667176464522) (lf 3285391) (lf 101165136543766) (lf 95667176464522)) (node (lf 26941189365777) (lf 117657408552976) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 7822320312737077985344) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 140749300785200) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 1143997876692082712) (lf 17181311024) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 1008892084880736284) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 1044920334828765192) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 1108013062084804712) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 7674728314962298044424) (lf 2483101701)) (node (lf 125906229502117) (lf 954870335600754742) (lf 1153022670817132582) (lf 125906229502117)) (node (lf 12953559197) (lf 14227767336) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635))) (node (node (lf 9814001136676590682123) (lf 3522881) (lf 6789194530728616263694) (lf 9814001136676590682123)) (node (lf 130304007577771) (lf 7895891089861657165840) (lf 8707800060372300988486) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 1153018271696814102) (lf 10035389090457605750796)) (node (lf 3288670225) (lf 900803493189976088) (lf 3288670225) (lf 3288670225)) (node (lf 59929625468997) (lf 9371864833728054919240) (lf 59929625468997) (lf 59929625468997)) (node (lf 1040495) (lf 140749837656120) (lf 1040495) (lf 1040495))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 114362497499206) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 98966515908636) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159329702032) (lf 16845471756) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310421687) (lf 76974940848136) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 6051171644292049518604) (lf 13221666949)) (node (lf 819750800901554310) (lf 12885450816) (lf 7674728336952530599984) (lf 819750800901554310)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 1130512368188047382) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3359055) (lf 90169885884436) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 6420241635954756255760) (lf 1153052362060709992) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 109963242962996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256140) (lf 783715955024183312) (lf 1153051257046138902) (lf 936845489248256140)) (node (lf 12148170899) (lf 95667712540696) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 139652204838996) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 140750642962500) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759301641) (lf 109955995164712) (lf 17181769832) (lf 31337759301641)) (node (lf 35737953542169) (lf 7896161312436369653788) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295916693) (lf 1071941932861472780) (lf 14295916693) (lf 14295916693)) (node (lf 2007273) (lf 6789077433839769534472) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 7674584201973245181964) (lf 13355786375)) (node (lf 26940786647049) (lf 954875284275494988) (lf 8781713125362212110384) (lf 26940786647049)) (node (lf 106115557171377) (lf 109962706092076) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556802128) (lf 16845684774) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 7674674278363839266836) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 7822230214356251344912) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399367) (lf 8265006136212335362102) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 140754334040102) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 774708756306296856) (lf 108862791794726) (lf 29139004465157)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262754050588742) (lf 10402988040) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 1044949473161969744) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 878301994438541356) (lf 6789194542823244169252) (lf 1286299)) (node (lf 499763) (lf 1144008871808172072) (lf 499763) (lf 499763)) (node (lf 14967038151) (lf 1130500273023090702) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884832141422) (lf 134149546344456) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 8560081958509419560968) (lf 1204359)) (node (lf 417827) (lf 878301994975412276) (lf 1153052357497307172) (lf 417827)) (node (lf 2056363) (lf 963875879145439272) (lf 2056363) (lf 2056363)) (node (lf 1843401) (lf 16845537300) (lf 1843401) (lf 1843401))) (node (node (lf 84122371432583) (lf 3211577) (lf 17181032462) (lf 84122371432583)) (node (lf 33538393350181) (lf 17046683715) (lf 7674737355146901635140) (lf 33538393350181)) (node (lf 55531042086981) (lf 7527136368864564609070) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 16846274670) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 3506545) (lf 129752439291926) (lf 9346855575561)) (node (lf 3288719401) (lf 6641530511643681980440) (lf 3288719401) (lf 3288719401)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 774708756574732316) (lf 127555697705016) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 7084324429206577840156) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223433) (lf 1071941932593037320) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 1130534364192292972) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 8707754990291166740488) (lf 4630618117)) (node (lf 1026915284114751620) (lf 12214362166) (lf 8707908129171172032550) (lf 1026915284114751620)) (node (lf 864795044384964764) (lf 15033172008) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7674737325460087685134) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 6641530507245635469328) (lf 1153049061244076102) (lf 130304007577765)) (node (lf 47833655336967) (lf 9371954891426951331886) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 1062939682415673380) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316511015053) (lf 3359103) (lf 1153022669743390742) (lf 97316511015053)) (node (lf 106114751783057) (lf 1143997876691861528) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344237589254090412032012) (lf 9371954905720602493000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 936856485035114564) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782161559) (lf 13087506460) (lf 134153707094086) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 9371765730346996776988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151123) (lf 792718755963994124) (lf 5839151123) (lf 5839151123)) (node (lf 9372058511608756486326) (lf 78074452492296) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 91268860657676) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 1153029268558086192) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1130531059885998102) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3375445) (lf 107762072190996) (lf 95117487743109)) (node (lf 61026184060943) (lf 7379472327789397770256) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 112162266251316) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 918841536031588368) (lf 101166076067876) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7896017195049270280216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 85221547401228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726385) (lf 1044943975603830854) (lf 7315726385) (lf 7315726385))) (node (node (lf 1261038683667218440) (lf 116561319460904) (lf 135255903092846) (lf 1261038683667218440)) (node (lf 106115288719541) (lf 9371909845535072895004) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 1107970729880502284) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886969) (lf 8559964864919107715080) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 1153051256375050252) (lf 11208417415)) (node (lf 57727112224777) (lf 1144026463994478659) (lf 8560172056890246201400) (lf 57727112224777)) (node (lf 869299194305118384) (lf 116559775957036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321425) (lf 12349300792) (lf 15101321425) (lf 15101321425))) (node (node (lf 1140973579) (lf 3408225) (lf 7674728321559367811092) (lf 1140973579)) (node (lf 131403384971431) (lf 100065222246416) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490512009) (lf 109963377180726) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 878301993096364056) (lf 130853024677926) (lf 99516071190675)) (node (lf 101716973625493) (lf 112160387203096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 747682759421771784) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279156) (lf 1071971070926241872) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1279072875734867988) (lf 918841537910636588) (lf 9002803831672416895012) (lf 1279072875734867988)) (node (lf 1007679) (lf 918829986595848232) (lf 1007679) (lf 1007679)) (node (lf 135804116164759) (lf 1130511268139532302) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304358953199) (lf 6493992579054663139336) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1153018270757289992) (lf 1335435)) (node (lf 1466531) (lf 954870335466537012) (lf 8560081975002093977638) (lf 1466531)) (node (lf 4362575925) (lf 954873077803057192) (lf 4362575925) (lf 4362575925)) (node (lf 1008923978503880856) (lf 792718756500865044) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 110511187435657) (lf 3473723) (lf 7231862345302922264590) (lf 110511187435657)) (node (lf 59926403915789) (lf 6346364587667236257808) (lf 8707800059272789360708) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 105564793733166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 16509788278) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 3277173) (lf 6789140491931134230550) (lf 44531361898505)) (node (lf 35737416605737) (lf 7895909108658213191704) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 1044936279022436408) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3691192343) (lf 783712101566103580) (lf 17181376568) (lf 3691192343)) (node (lf 101717107957927) (lf 7084333436405832597532) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 140754333794312) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880247) (lf 1108016360619688046) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 8781587002582412951560) (lf 9463472261)) (node (lf 30239724216359) (lf 1144021519950659638) (lf 1153051258119880742) (lf 30239724216359)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 3211591) (lf 1153049057485979662) (lf 42333143965709)) (node (lf 103915460010125) (lf 774698303698042896) (lf 8781695128555888640080) (lf 103915460010125)) (node (lf 127008023044231) (lf 9371765743541136310324) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 1098968479434702884) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559503) (lf 3473791) (lf 1153029266813255702) (lf 114910844559503)) (node (lf 97318457409680) (lf 7527046284777389129752) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724082829) (lf 9371900864724097204300) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 1062957274601717828) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963853893275631750) (lf 107213926793256) (lf 129756331606096) (lf 963853893275631750)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 108861046964236) (lf 2617368583)) (node (lf 57727112241189) (lf 13422362659) (lf 8781541988576371720240) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 7527136367765052981292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832803997) (lf 1098963531296833558) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3408215) (lf 129752305074196) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 6715398548333900709904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 117659824472116) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 13087408144) (lf 127554355527716) (lf 14161207443)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 130852286586990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577299093589848621104) (lf 1071965573368102982) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 101715094462601) (lf 548904) (lf 17181884534) (lf 101715094462601)) (node (lf 12953526455) (lf 810742494416699432) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 698140415144149006) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 96766150443016) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3457321) (lf 6789077437138304417806) (lf 1122313)) (node (lf 57728185999369) (lf 14228676692) (lf 8707800052675719594040) (lf 57728185999369)) (node (lf 1153027620231119024) (lf 123156845821996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 16845930564) (lf 17248821457) (lf 17248821457))) (node (node (lf 122891) (lf 3514795) (lf 8560181044298291658772) (lf 122891)) (node (lf 8781505959783715651750) (lf 105562780467216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1130517867491098672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339658901) (lf 918823944382414872) (lf 107763951239216) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 123155503644696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 828747552714588168) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 1107999867945271376) (lf 16443662549) (lf 16443662549))) (node (node (lf 990878240020267148) (lf 13087637548) (lf 8707691955289546227748) (lf 990878240020267148)) (node (lf 1548467) (lf 819754091852234792) (lf 1548467) (lf 1548467)) (node (lf 1761493) (lf 1130517865209397262) (lf 1761493) (lf 1761493)) (node (lf 9445881521099734106334) (lf 9002749773083725561864) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p38783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x503c02d890d012220be479882ea867078403580a687771be403784c687730ee420383ba912b084444a5429842650a2a18c2d10e8550be2f984c6a85b003c00581bca857002c0df54298dbe018c12244c1891a1302487c21302ae07341c78245035e21e4424c90f1091509e28680a8a84b01d426243898f461e940e0438587120ffc1c254238fc211343f89421a5de082a9a3c07b268d507e2f884c0a83b3324a0dc41f0842313a0e2c03f0142005407641c1838a005c0e053898f4a4e22a0cd4192836457c1399196a83709dc13f9156a8333fa47f082751fb547768ee916706ca4392a0bcfbd1fde0d947ed5415843201241195413887e4e92a08c15903191ca600e80d126151c9639486910e49221648a8884a81f1b74382540d850a0b921d2c6d504750e861d283a10835502e22a83b2a81305640df54078d1e1a4439f5405a4fa4a043a4927ea8071f9c3a152ff85ca1f8497f54018d9a24da113c211006a0a7c11353ff816203b23b8d32908361dc41ab5263a4ca499c3a49262a74311449d048a192860fec45888a0a7fb24f4449c92f1125080e0f78202a7f707cc0f780ea8b7316e43b9491b9266246a9fcc0b102154fde3fb873ca7eb08741448026a7e70e4412253f188a211da9f7c2d10e814fb600c86aaa7d71bdc3a053e985e21d029f3c2f30ff61cfa9f2c48500ce12f248fc90f123d4f8e1a6841aa7c3100c20a82c4a7bf013c0c753dd84361bdc35553dba60a209a2f6c15f0bda17029ecc6f700da094a9ebc08f10d321a49eac93310514f4e9828908a7a3023c45ec8bd1262209a9e7c4df09a636229e6c28705f938de795835f1c6d236e49788daa797122c28193c9808a12ba9e3c6ab0fd21dbc32353c58012219c4988812a78723dc338449b8906126a9e0c93111794efe9df93c122e609648af53c184e209948a953bfa2aa461412f9168a77b18cc3228556a7770e4460553b98422089a557caaf035a2a929d9c7e927654ede24186b309b2126a9dac83910d54ece3b58646912b0d7c35a8039045121ce1ea8873126222529d8d3b1024e046484653b1a09a048483053af82b2063a079c5110c9a14da077c0ef001a03ca9d2d3a50ce1128632e84a10aad4eb63f386670f6a200a9d5c445033e082a9d4c449020608329d3c673274b11949d1c8fd11fe22b2240c66509014e86143833306054e7e325866c89031f9c4068453100911fe2f481979042217a0c8c191001e065a055c48107fa11fa054c0ab001602a29cec06b01514e6e02784aa9033007400b810a902f002440c8816a7331c4c28e5397816614fc07647f38ce61fcc9cad2ed11e94e4e199932e909f24bc427539188b2201a9c7c6c709514e363648708a7171ad41135369891a4da29c4c45710014e1e10d86f104a54e1632e855aa7070d341da5381809e064a44bd371112d4dfe21092e4900f1f9c4034899921e2262261c48d09854df6245821900a2009a9bdd3770e09207640e8920a6f338347048646a6ef4dc448553758daa0144256537391e622e29b8c93310d14dbe1e08b28898717cc27784c2a6db13c49b5c6ef26c54da62f984ef098d21c60ad841a903f207c4384845903e211205bc1f3016d4d9e17682e908354d9624684c2a6c7123426253598dfa0bfa9aac48d26b10dc61b886d30eda1e22412c8650ce62094480485ba6aa216a9b0c72b06054d7e2b8935d90462182980c8f50ce5234698088d0a6b71c3c39e53598dfa131212bc21b04ad4b7e32d92dea6af10d41005355927223d2100c65f0401132624684c8a6a7123437e84c8a68707bc9a1535184361bf412b534f885e11f29a6c809101634a2494c8b7107324a441c534183de4d02467c939119d4d2e32c8556a69324cc45a53478dfa095246ec93911b94d1642a88f69047208c4684883926a220a472c8ff11c9208641088e0a68719849a0c42f04054cfe45c88f310dd4cf62169324a5c3198497052e78d1a4b9c45948018fce200299dc705267322d4499890aa66f07cc08549378e1e1c823b0c9370ec14cd614382fea6671a6c350873ca6631a3c348873c926f24dc49c89109227208c48947ef8fc21cbc3f7532f885a11da996c3e325d14cae1de840f060d4ca610e821f08354c9e31188430ae6209446a5325850e0b2a972c7e10e5e4b92991c25f22c94c864118841025d4c7e4538855926a2152448c93511214c7624784910c8d4c6e2d985e8a6330cc42325317869a4c4a98ac423178d4c4e143843108354c46193833115ad4c3e219817f08d14c36218834305954c2e10181ff0866064a984c6d1095d4c1e4339305926221ca971c10326091d1697184668e871d0c34c8744a60b1ccc849411181f64bca087c10f002a0442981c94308c222be41288ae911f209444749038fc21fca40ac81512061a3297fd2ff0fe54c0648a893ea5ff24fc445c9151115221e49c8886a5fb056401352f38fc24bca97dc331087e119497cc20d25ef229497ac93910b54bce397844d0fe64bc610692ef9282218e47f8862a5db24e449b52eb87fe0ed2974c42b08ed4b9e4988902a5cb11043f9846525c724dc49c88a4a5c307bc07392df886a080a96ec0bd03f204bc42a8935107d4b6e2c38672840307bc0c0820088d307bc100446788d20fb423352d98c9e108c0fb52d7887e082a96ac5170aa94b4e1e4843b08cd) (ReplayFast.packedGroup 6 0x53b484e50a98f8e42a2a8bc5d5095d54561698242aa270ff41de5511808a1b1c25651e58ac64792a87c6370d01543636f86e92409542e2178468aa131f540555489a91247f48f1826523dd41b62b1906caa0f01b4a3d51218ac64482a71d4e32101541619392e4a9c753fca71915caa07055c01980ad102d481e2b28563240d54062eb9308a9ff01bc9b254fd80de4e2aa7dc6f10e1153e628c80b6a9ef3ac47598646a657115499554f58d861c22a79c06b03c206faa78c75b213553be840811b20a953b63ec90aaa4131f6490454eb80be0b4c36f8242a9d31bd4263520d8eb61d4c9065443a8865152a73d2eb08f1539629593b6a9c7158c8ad54e18d9a12b2a6fc45507695376375870910124cc2a6dc75b2145534e0648026a99b203c05554c98cb610cc10154b380d60784051549d8cb607fa853c5630ac2429aa46c665101219643405489a91247cc13091e6a91309a413d91e0a8f70bc4a31c6f704a55146359940ea86f47c43ad9204a86b1bf4263538b8dde131a985c64f0ce14b7626b9434927307bc985493588524b72499c6df296524c602c9488922b122ca69490780e65332167c03f059d241603494c891ff0154a4e48fd80b25232479c05928a11da6245876891e3019ca3148ef890a50da476c06728f522c6108938a81e715ec079422b842208aa114c2110451127e241849e848f084c12342418426090225ec4850979090e10982428feb1f843fa47f18fc21fc2432c8b110c921464588850908722c442148d391fe23f2451c8ff11a520c64518830903723cc40d48c191e62302057c915015d233648a88cc918f2454463487f922a21fa420c915108120ce49a8832902724d440948c9926a232244ec939113920de4998836801324c4004468d920e1a32475c9050d1918a6478862891d323b4314489f91de18a244ec8e90c5120ce475862887f7227c1fd4813913a0fea057c833015d002640980089037206c00454d98d421c82a37c1ef28dd535e37a84c0a84f07aca13545580ce51521ddc48d077550962469424874b08641d245b98fd216e2113c6bb044d17b624885eca733123c9cc489584ea22529cdc48b27354e4e2289392898701e4261538f89164e3a9b4c07926d15356378938ca5bf07bc96f416183e205823b9c7e90ee50a4610e82908fff1f9c3ff48038fce200a402c7e71009094e10d825284a3086c128451d891e14720fec1ef03f907fe0f781fe840b07bc102423b843208ea11cc219047108d610c8234846f086411b424f8436093a255c48b095512c624584b0898f12342634357843e0d5a2e0c4910b8108ce10c8232895b122c25644a9891612a2a34c07328d14eb622b93aca6a301ec9a8537589164dd2030c06100ce4262a69c5490959534620784090769533e013869d04a54e7609d939ca99b04ec05242cf82820282122c6df04264f4c12242c98592100416754cb89da4d8aa64c13b0141531e09d944ca98b007407454c380de530637a9362a7e71c3c38f53d98d9a4fca98bc455262d0956036821b27b21bdc17b82f904a952fe37b873ca97b0d640c9487d914621f2a30c26928c152ee28c855a84ab0954a5cc39f083552de0228503286552d63339390a85309a4a1448e18c5223842f454b384d202549e9d3d30e0952c6006810ca95f1efc05554ad8726178c67a54ab84360ea437d8250a953086c12a8253073e4d9a394c6610e51516e10d945aa83f1be4a0f54a78b9223dc46cc93511b1529698f845ea94701ec9a9449d89061272a50c2130489518610986df28c1527e08b808ea68f086c9a3543d842650f2497c62911c3238449788eca68f0e9c9a3549d8dbe5142a4dc123011d52662e588d9126a23dc33654978d62503aa2dc6fb28b54fde38793f6a92b4ce4a07548583ca5212a49d3db0115524643e868d1146241aa17c079285d243e031890e898b1bbc246806f0989523e3758708a91b07441b19488a9171af42e3877aa913099c1c888730129521e0f394858082029a9eac6c727a9520e3328680a7ab17549ea489b9272226c1fd54518426098ca28548181ce063a425c8a3109551fe3618092a8fb1a843a0547b871e5152a3cc1e70082028aa3bc48d0dde13e4262547584364d1aa39c7ab077151c60ed80a6895f122c257546f8cbe07faa36c6910e81211e4988846a8c30e3c12253f38916012ca30437591824fcc3cb436d86ea0db420d409584260252973c70b25cd51ae0ab81aea85f1bbc24684f5285d51a61779386a8cf1a7434f8026a8cb0b440865463890a0e64a1b94552887510c46054618aa612b22a8c5510a86191aa2fc70f0e7a51763cd86aaa7e723cc49548b98436095240ec81d117124964988924812b1b9c9f940938e1e1c8a000c09300020252a2dc3a904a9516624180310939514e3878740a7ab122ca2948b590aa21723ccc28f08351e569ea88b48d0f1e643438794a8af084c37383990489514e0279452a8ab084c3748244a8a71404257545185a6090aa27c2d1022551360f580a8a8970bd40875449921a1c12a14c38f06c621cca1454478baa063aa22c2b9055a106aa21c8f310f5510631b8554a87f0af42a980eca87b0b5412153c9891a13b49e4535580f64d523b4c7690da21aaaa1dc6d10ba64f2a984c48b261150e61cc9428a0df00bc015906ea86f1b942f184bca86b)) (q (ReplayFast.packedGroup 6 0xb14b16c6cf047158ae229880b085a0fa423d56298b2219b2b13c17f070557de21683332bed58962888572ac4706141c156218e621d82aefc6932bbd587e1f480aaac3b01a4089561b8206083ab0cc4532c2f202c23e47618ec2240ab0ad35d0ae5584e22783df08ed584622783df08f5583e22692f10fe1583637c84c091a323442b7560b8a22580ab04c1ad096a4d7c107560782d207dab02d42d2865580e48188d10ae5580620782c6abff114c406847cabf7203cafd55fd831611a2afdc3e5015557e619b95f788a211f2afac451060557ce32d950aabe31e3c3f855ef901a114c32d842f0406051423e55eda662523aaf5c6f104a1223e44788d4abd3233442c48e591ca2502af3c6d30469579628e8646abc7036c101484d90aa2132af0c28b0e3d577e350871ea5d3113c1eb92e8abbb0f7c05555db809a08caa66c3df29995766226820f0fe2575e0cc878b076d57563648234a683196c9a055d3846a08cc347800b04a5574632d8202ab9f01e49b255cd889e0f7423d55cb90822182ae4c45529720c1aae3c6c12a9d55360ed9408a9fb1b2444bc043046d0fee136954e872f13e4a7e4395aade0d8444b429780aa0474045429583a255344348000815f08442428829104e4dc498293c12772515425e8297052a0e5c1ca81a907f6205c28a80aea5fb01c497e55c58dd2090aae1d54f02464f5a0adc15b06ad5706417890d2a3d481e039920688871ad40178829104e4dc498288b10452157c2128285088556fe017812327ae5662adec2fb0225110e36f80590abe52841a3844305ca222c1fd55bb8cca200aadcc0752981546e2e3951aab6f4d2402c821300621acc40b849d09361454adac6510ae6227e411889ea14301cc8504aa18dbe1c12440c10315410b6e35a802f0dbe0154414882726e24c14458822911fe157ca508347084a0b6416d889b11020a9a9f7d3ef048551f634d947cab67012411b55b188da106aad7c8a508c9562636a9588ab5b20bc0475575809a55d2a30c6c128c156ae0058238ab53054407755a78daa0144a9a55a58cfe16b2ad1c077074e22e2ad0c04d0da60df411c559f91be1792acec04b0955545e2749516ab371ac401681d125b9566635a954eab2f1b5402884b08c5316cc314559580620242ac8c07b2b21564e323815d0b815646264860726c5563e36c8704aad30bbcab4549f80560154a4f558d8be613a4a1a558b86f208e2ac4c051095d561e2f785eb0c8d51264179448ab0b139c48a55838d6655eaac0c5d5273555fe36a84fb122955f6360849b2772147c14993fe89fb1b1c27e8914aa03013ca80491580962452abdc49d093619442d995798a72233444f55778d7e553aa1ec6e3287955d6364957386ee08e2ab7c3612add55c6360849aaabf1bbcaaf55658dc600ac08b9564aadf1afc114556d89fa1c22ab5c34d076d55a609f833e912f225c1ea55678dc6016408f956585ba558e0479561a7b6090aaafc4f12849557609f810caab75564a54868f047208dc1b582ab26ce106c1d1824eaab30acc1b98232aaaf1bf412955558556106a45ec8bd01190afe1b982beaaa701b405355518a5630729a9c069026a02c49a9554f806a0a649dc554d80760d7c114554b8a1a010ca19554980c60e3ca5048e991b623a2a9cc03d099e54e411454eda9da242aaa3c34d08aa0edaaa2c68f26c5550e3478236aa8310c4992553f81be15620d9c1b302c154f613282d317e954ee3648236aa734dc4485940eaa6f22ec40f8228857f0afc11955359172094c11c9317046d54ce36a8238aa63066c0045525885a11dca91c4090595547636a8236aa1b0ad411b41df80d6077c05054f1808608caa76d3710451538e0379476a9b7011428280a4a97b0efc1dc838f181d52560bf94658866198423454638d6a1c12a30c03d093a08a42e194bc8abf1b7c13582428ab31564317855ea86f4c149a99455003a548a9a9c6e900ce4c14a328242a4131acca4a94e4a40f0bec851c6f704ad428617d9462a0db242c9a4857f276d0186836806129c6457428690a32142541ca7850a1a0da4574a9290a72141480e1ee8476a3f7147c38f51f1889e11e28f2c671106623da890c159270142a61a6837ea14b1bec12945b986aa16e2147c28f0d5541b6a8e906ca13f175c25850998d321c7a836d4e320da426284dc75b22b941b68ae875b20d9426627b850d240941b6030806d20da4574030806d28f65494903506da6a647c2030d06d22ba538c030909b0a1a536a83ec6eb28a524a635c80ad006e0a740638929093541b68ae856300c2538c8ae850d09ee50da827c529276d0186a71850d29c64574a92906d2132428c850950d00c2140c84f86b30996187483e8141209e4794a72509d88ae106a83ec6b323ca539482790a512124c149e084bd059e01ac83e94610bc642a484e50a58eaa503c8528269057a42ac890909ca3cb4d2448594ed281d41b6a9294e322ba140c8f285632a1a132c902920320da48248fd512188ea0d12836c6b304d21c14485890926924484a72806b03c20b3c836552f90aa4b62890c05f260a5184890552d80c65182a95c1a7102d54a63598704aa4f2424a07552589ee538aa91c38b038554860bd8160aa3f1ac438254e5806e5392a8ec56322b9546e35e849c99eb06840cf8cf4aa33068c25e54ed84d2) (q (ReplayFast.packedGroup 6 0x2f9c3e485331e9d0f5637588b92142379c05683d4905b07ccade43d584f2048c14e802907163b74414882d106e226406385331d5e013c70c8f0507aa0d8c76187c91d7d51ae7b986eb0246100c20a82cb03e207cc85088b928d64df4aea94d507b6132c6f88f13125314cc494546b8fb63aaaa17c78107053e562e3836518953dce3ab874d1f121f547d14f3f874e50b2782c1f1039207440e58eab1c7e0e9c0de4edd824600a4322863b0c66190476e808f00b6015ca7b942f1c7d3b7609196ed0052191431d86330c82132c76e82970116379c02d805729ee38fcaaf9435036e156c8ae852d167d3b760e881cf1c3238fc027942f1d5e13447584eb78bb60e2c702c057039651aa6e5c1f32ddd364e2998be693cf044c9bc499b8be20eda4a6c403082a0b2cb7e8e050806105416581f1081607cc78296ff2dda27d44f3830305fe086c013894d13361d346e7499b8a665c224a6d6ed03de266c2458dcb1d6e3cfc05f852b129a3dcc09e96f304de364a4f3d6ed03e207cc4f396f71f2a0b5476e94cf8436533ab7bc9e703e6044c0f881f32e0e086c013848b2ded5c26245874d1e855bb6b8496ed1b955bfe7828e0508061054165864503e2102c31981f30aba122c013821b05fe55b4b8389e72e125bfc6e5570985320a7475b5707ae0e0b5c1698ee0ae0f191431d86330c8237a416a9378aadb07cc0894f059c0a100c20a82cb0c8a07c4205863303e63c146db8f091d525c2414f855d0916009c10d82ff1d8a279c16e81131bd938162018415059619140f8863303e638147828db72e0e3aa414f97090ab61574245802704363b1434f8697137a097cab68f00ae133aa414f81f103e627d429685331dfa3bd4245802704361a5c76284ad09fe35ec12e89bcae0f100c20a82cb2df95c1676682d31be95bfe6d98da11b620b4c14d89e6adfb07c40f996fe9c0b38142018415059607c40f996fd05360a74b7f8db0ae0707cc089933705a20454ab15701a7b6023ab7fc23704321a5401356fd8806105416581f103e627ec4ff8026adf7108c4fbc43f08c527d60f881f313ea27dc01356f9adf214b42948dbcadf3370c2998f36adef27dc0818df50a663682b7acf850a0a513ea27825904de35daa27cea704c635ca7c2cf8504e209947534f859d6a096476c4f5b827a4cda702c403082a0b2c7c281f103e6372c76e8e05004e086475b829904b226f2702c403082a0b2c7c28edd1b9607cc245848d1e7e3d6c01b86e900ce513c75b82990d8209649dc8e0510cd513e34a82369c0b4c14a8a8243289e3812b77c13d02113e1632281f10c6607cc10d802709161a542ae96ef1b963e1411b8eb6ade3016c36e86b32892023a7c2c48b1e7e1a5437b829913ee14ac7b996f11f0a5bcc13787090a16364ab79c299137d5bc613889beaddf18cc322848b0aba5bbc14d89feaddf1a5424596ef053a27dc29982371d5d5bbe11b8db093cf07c40f989e713ca009ab76c29b1b615bae0d08208ab4f1bf403d95a6add30de411a56e7818607e2af4c57b0c9a030c0fc95e92db55b963f587130c8d5b8e10e821b05f95b863279606adbf1f84327883284770df411d56dd8916123c2aa56db8c9a598ab6cc321010604ca97fc28501fa4bfab6bc64f2d755b562b896d39046238a97fc30f08964bfab68d3450ce15b3e2c496cd8c9e5aecb65d3450ce55b2607d8589041a5b1e42d8674ad8b19d4097884390862402b61c321010e04cab60c6d12a0212bcb5fc0e304095af610682a990b619c2152c2a907e20a92b5dc429017a07e281dd29d2076134495656b989b6136482256b7a54640cc26f92a6ad6b03d40a7567d889a59f2b59c17f07095ac67fe920b04d647a211dc6d304755abe22c83058f46199c4014301860a102418056ad830251bab44c4332d115a3e3da968ead571994404845910095aa632d930ead4f03740ff569788a62034b4b56a58df60942b51c449050a5a8607c92ff8e624bfab4fc3e9101e11eab4ec3e92cd55a6e22692feacff11343c7967ead33196c217846908a620340f4847aad2f10ac1f1847aad2b01cc1275693850a040c17256918e625a32b47c1b7076d5a362268902ad17114419b8476ad1305fc0fe56858e325a12b43c6cf046d5a162c89620ad07112414287330a22040c447c2e5111e15cab33c4512ccd57be3b785c0a907196caf79482ac430c44b105681885611eab3fc1ad0fea59f6977820ea9072034a41536181ea4d82b3dd67105c959e61f2847aacef01dc12756758d9e08d2b39c7a5100559c6431888cacdf10bcb08566d885657321b4c32304460a8c1fc8368acd710bc23d566981ba4d0ab33c337265959961428311054d598e2888538acc31104b20540b8492502ab2fc81b11d5480e227920291cb168caf245e991ca17a2b2ec43501b607f40ba817d2bc618bc04b802727ea58c409d80b6acb74bb4b2a56598a222272b27c0d72c9d595e143833508b20c0ab2ac44d2c6959161e69644aca72294b28d2ed2c69593e0658026ac9b18dc2ad564b8a32156cb24c5572c8f1b342575645865a1182b21c829011959063978760a7fb1e3c1ce93fd0fe114d62888534ac7f224c42f563d8dee0942b19c4352c6558ee9768902ac73097490f56378492041c17e56358e5e240ab19c65b2bc558c606d81fd05960b140be962cac5f) (ReplayFast.packedGroup 6 0xbfc4f357278ac23d0ab92c2c50e495c8e3ed8d7eae431b0c20886410e1e1aac3e887c50ee55c7e04793db28795c563a98f36a9270164a49943cae1b3b547668ea70a560a64635570b82922b02435c86b2e134ed474555b584f23c7aacccee11da215b46f4556d88c64e8e9d192daaa630bfcab654e9805600c46de53b58faa3a8a9acc26f04f23aaa837d3b5018d3d3e20184112baa5bf402683829dbb0f6c1c14e35805e00ac6d8423b809a08ea6c1c6eb0e79358e6b184d11dba3d5a6b1cf3b0faa3d3a435c0bb082a07c420181f31c6a4d64435894b26fa0b14b79494b899653044a584dd09ae5bfa4a5cd87099e360a435c0bb26b21c3c71a84cb1ce210540f8840303e65694366937d058a252c6b18d731b160a6401a82712b32134c4358d87107256e46b3894d0a3e1c9a4a5c403082a07cc0f88e352b4a4df41629359099639c413e84df09ae5c2c6e1906f22ba3d4c10882992b3256e4a74886710de05346fe85f3105e252c05680551ca254c414b55a5ab4a137426f8f36ab4b362c26c8d82a6b35c747384fa38ea23d0a7b5c415081607cc0899359284938d673881f103e635bc13e97152e1a4df471a802b02463dacb8496f10dba016c0478829104e4d249e096ef2b6a1d440a48f430d66126c28f95a51f4556d62bb80f50ea2357c7a186b3093a126c2d985252b695c763a88e94ae133dac6b78e712e2a09f420a840b03e613bcb8493630dfa0bfc0898148ae37015402b93691bbd5bc63a88f5e9ed75c540f981f12e1a4df4b7896ff1ade39c471a8123005602ec13e8f6b18e25c6c36b86f71da20164b81808f1bf2209c98288feae371acc387874127ee3d9c36d94490056527c0478df900b20bec7684f6b98e23daab7fcc711e655bc66b78e712e2a5c3471a8123005607cc0f8937d04fa016c047882f121a5bc4a0786b11e8e1f2c7a756f19ade39c4b8a970d1c6a048c13e802b2de14f46417890d2a5138d60f981f126fa39c413e80bb0e2e36f401896f91b9e31c4b7f8e351b7e1b7402d93d12ddd38d6018857718e25bfc71a8dbeae1b5c542bb8e711ade09f405d8717082a100c16287512e1a36c46e7802f18e236fc36e805b2dfe023c41393c12dde38d4b8ccdbd2de71b34b794e3580b6355c13e808f105238d49a48da10ad2560ab86ce710ea25c546b7827d2e325c3402d95bf1ccd5c666388e94ae2f13ec2a385d309515bfe08a93372dfd5c5673897138eb63a1ab87c75b2e1d5c46a338e48ae1f1d447bb570d84fa191431d86330c8253dcadf875100b201547af8ed1214237e2b85c1290246370ab84d33709de39c456396ff823a048c6d056f98ea239c2b7bc2712b315bce2a380929f3f3e7c37b86f31dd13e7e7cf86fb1dc15bbe02d84bcaddb07c40f7804d031d57061be8194ab7b1c3c9ee554f84be3aa2a35c6cd1e5122f645e88eea8cf07c42f981bea89f1acc35a8ef500a23aa29d8c6db0e093e5611682c49ee757040474f2f8d9a13ec794c54709593c4e2ab87229e0b07c40f994669dcb37b42b68f089d7f3afc77c4ec39df2158477e4ebf9dfa158c6f64dd38fb63bc205dc0bb1ce12b66093852b15b102ee05d8e8e98e313bca604c4980ae072c045494d815a046406340bb88061054165894d1ee602ec6b78dd3008a39ec3198645008a15740208043053a14cc6248c710eb238a2638c5330c6619142ae840308221424a608c6b1c4a133c71687cf070e1f6c75f4c49967e1424a608c6b1dca2e6674084cf1d152cfe77280450086010476181ef17322f9c7c290a11e0a2cfc0b4816b18921e1c6384f0581364ec456c4ee5808a010c02087cf1d8707bc5cc84030c66104432083870bb231240b88c709ba7358c022804300825bb43ab8dc71ba61f246ec4dd39b4a36c46de84030c6610443208dd3070e17647ca40bb81761d5c6e387d51bb138d602d81f302260bec6d982630dd25c0a05dc0bb07ab1d5c74541658996137cadc8f568177048c14e8f73129a00a42018415059619140f7863308220f5411082110d7609bcaa7886710de20bc3e78e350ab63b0c242805b2b86022c26884d51e6e3dec02783871c520d945c98c49017605940044ec38c8a18cc2ad826f0d76553c437882f10d620e4433821102460a7403f8029080610541658ee509963b0c0458f05029a56e476e4f05805207bc56c8ab5129614b4b7c80bb009e00240b28e289d87000c02a80c70a5a3b0a772c26f0d76553c437882f10d620e4091829d2b86527c00180c70a5a5be46fe8f5309d656e271ac3d504de1aecaa7886f105e3dcc4a6802903e64db471a95c3293e016c02c8df92b7a3b4271ac4030f9e09bc35d954f10de20bc091829d005210541658edd00b613440458ee51e8e013c71a87db03a23ca2772c7db0806088420883811dca0d846274ee58faa3cba76ec7d51ed53b0e6fe95b91ea53afe31986450aba31cc2998f131e8e388c1b18c4e9c3b1f5c7614d93893622663ca808e87ab0f5414e807f080610541658899289e2fb244cc29d129a100c20a82cb0c8a07c4319864103e64df402686c92baa157444c8d932dd217645f682631d9a387477285330b8e31c26c9c29d1d923c4c1318d9291330a742018411077e09e444c43d5853a3dcc4a68403082a0b2c32281f10c6610440f9946b077e09e41ea937d009a57542ae88998706)))) (q (q (ReplayFast.packedGroup 6 0x86c03d8026a7af1b0401e93d727715cfe3089596ae730bbcb9c468984ba023a0d2c213260a090c1208689034a002230cc6190c0a1302b9ecf0526c5059626a8164ae77002c089573983e65cde0398112ae6b3c3c1318eecae673c241318ee0ae634bdc23157299e02135c77c572782062fd2aabc07b2aad5c8675d82771f115c7670097271edd5c567388e8b04ca39b2a23c1f103de511ab86c40b08220fac3e383bcadeb5bd4762827d1db15bd6131826b1e0133e611f8cf8addb191420a863b081618cc32083031582040c6f68dfd26f25c1c2b0807b1bf1483613c8ec89eb7006400d86eb2e413ca61d98261071e2fc24a3c6f528a521ae05d8e711b5604640918de300d235ba05dc0bb10d602744df89469b97186c2d74b99807a1b0490695c693cb1a5434b8026939b3aec2b68de6937f1b3402284ff1e51251e4f289bf013a21ac738841508062e6410c821b058a3e144de9551128e0a647ad821b1b66102cb718da105a627024a3c1ef13261a7c10c8db1018602f44e989470b424d8cb7689cc988b14240544b999b96100c20a886b188a010c16289e5137e027473896f51b5639ec14c850917ca2e64a60971cadeb010c7334dcb90d6311402189e51ce209c47334c4593ca39c40f981f1004e311434a809d10d61424132827104f6372c05356ed899e3ac26e5cf051cce39b473b823907b222e2622c48d137e0274435850913a22cfe5cc8e7a93cb3a2c4dfc09d10d639c405d8415080618ec20586c30a161c2437586f10dda3c1417f88070086372c1629707137e2ff45ee872f1b9e0a6475d49bf882a102c17f8323188a1cbc75d82591dc1027643580bb0c8a18cc4f2821b2e1a155c04e8b3f137e5c547b749bf90d6279410d970d167e3cdc6e1809d0dee39c405d81f103e6428445c8dfd023226fc36780430472009c2468f53099e5bb413d83db1e355bb60f881ef132a25244e8809f12da5bb44eb85fd037e27640d08e50addb170c0b596ed1c5126fe59f8dc31ce2279404e90a11bfa0464435821b2e1a3cdc05d870f0c8a18cc2ab8415080607bc32082c52dea457413889bf17ce0104ba28be5092a1c8c5f486cb0bb1483699f849a967f39c43ad80bb13ca1914319886b04365c342ab809d2e2a4284738920d082a07c420181f31e7614acb94848d004e010c02082c51d6a38b414c8b3eae533804b93c5631ead5c563878c6aa41b279404e80bb0e1e1914319886b04365c342ab8ad91b8e31ae361871e95b31d6c73849f58ea2373a04ec9f51ce202747bb87511edd027643589e5043607c40f9809d0086009c2468f12813b39c443589e513ea4834322863304365c342ab80bb082a100c162973118d61bf4b9d971515b202749b15715ae2a3d0a635c6450c66155cb9497270a562b6404e8c6b099a13647ab5727ae4e3ccab98c1f103e6009c34a86a30e45483614996fd241a5bd2b7ec0432df95c166e382991d694836b9d829924195bd66e1829922b95546b9c8dbcaa631bc4a7a53bd8f560eda4fac86b0a1a27d2789ce871d02158474a49f593ca1bc4a7a80ba93cb2794a9889e513ea21ac7898e8109da56e2789ce7110d63a1cb998403082a0b14b9f86450c66155c6d58e7b1d161364aa84a098c8a18ec31986411b7e0a64a7b49e588061054b9982c51d0e21ac73880bb08160bf478989e52e0e41f47c28a0705322824b7b886f26e64ef4a729704a77b01144df4a099c020b4c76c4a079d4e0b4c6f349e59ce23c4c205841505fa27d42019733058a21ac0f78a070d3e27944ce829901863ac450494cb2779281e7438e711e26049c205841505fa27d42019733058a21ac0f881f32e1a5bd4b9884cb004e281c7c28bdd05323abc26c8eb4940f191431d86330c82281c9b59734ae1b07c40f9848b008a009ab7ace871ce23c4c093840b082a0bf44fa84032e660b14435864503e207bc31d86330c8207cc2ab9731004e5bd47c2970d09f25cd6b9a8ed0ae1b3e14322863b0c6619049b5970d2e6b0964a7b56f5ae8a2fd2789c40b082a0bf44fa97331d0e21ac7388dbf1b6636846d8825902420b4c24681f103e6281c4e08026940f191431980450aae2b0404e8bf50af22fda4face872e7a5cd420584152e7a0bf43228f1308065ccc1628e8710d639c43199741140e155cb9b852b13ea5bd414c8c6b013a2b624fad74313e9281e205841505fa5d040f881f3008a3c1401386a5140e1d04b83574385325bd62b18de6940f281cb7a89c0ae8307c40f984cd2e6e011478280270d4a1d04b8389e50532429ab9ec403082a5ccc1628e8710d639c405d86450c665cf4a98973f2e86155caa884d3099a3ceaaa8cf85024e07bcba097452aa239eaba2c09d15662b240618abeae833e14ba057439f0a0114ba0ce67053226fab9fc0bb08061054b9982c52e5554c620a840b2a615cf6259875b1b8e5cacb94573b8eb6371a789c403082a5ccc16280bb0c8a18cc24586950d463c4ab9cc2991d5d5cde2b18df4ae6b158c6d057339d0e07cc0f8937d0c8a18cc2ab821910d6010c01397311ce236ac0f981f10432010c013937d1cf614ac2668a5713aa39b4132850d1d155cc62468e80937f07c40f989bd137e009ab97c73d0fae200ab94d7291b7d5cb60f881f31c6a4df4a74572b8d8624dab94c5611b9d279e32284150c76102c319864103e6) (q (ReplayFast.packedGroup 6 0x3c0426e8ef49d331b8ca1e82431c5b0b746f64e1f9db238763a88ee09ba7139c6b94d979c0213746fa4d8fa93e36aa6bdc40b017601d420a807b05fa01e40468e8f1d8a37b47808db71c863bf401584df2ace527c78488270e1e1bd498294391e1a1cfc3fb8f0e9ac702ec03a886b00fe02346bd8f011b1e05346b196ec9b1f36dc05d80751bda01ec7628053011a3a3c6c795651ac63c226c7c4cb09ba35cc77a4d7b8176102c03a841500f60bf4435807f011a358cb83970a9ae7151c9ba4d63881602ec03a841500f60bf44a38e8e89eb1bd43a0409d9daa0b4c6fe408d9d1e13d404e97552dea35ec6bb80bb00f60274baa8d7b0d9e35dc05d800b046e0a4c6b9823906ee5bd4039807700a621ac046827d1c5a371c72a8e01005a072c0568f570d9e15b42b18f891ede1c3c38f851f0a8e031c6b188372c85023604e97552dea35ec6bb80bb00e61b3c0058237052635cc11c837700ee014c43597291df237b470f8db71c8602b42b6802d03963c24046870f1b1720a441b8d7fa3f6031a6bdcd7b1e0209dc7544d7b84fa09bc75a4d739ae609fc13e8ef09ae756d4780409d8d8635cc10c8d770176006c6bf86ed28be02746b78d8b1af63c2413c8f249af702746b98d771ade362c05d8d7b00f6365c039856d1b1d365e77c82791e2d363e6f882791bd9362e3e28d7f9afe02746b98d771ade02ec03b807900e235ec7ad97331b1615b477c82631da1362e6f682631bd1361e1ed83e7038135fe6bf809d1ade1bc46bd87d72e6935fe6b98d770176002c3618239013a35bc6bf87d71eb60f6cb9a8415081601cc18182509aff1b0c6b98d770176002c11c801b013a35bc10c84150816104432083b71af601cc12883030e1e1aac3c087729af735ec9068ec49af7098c1338ef09aef01247c24d73813a35dc6bd8d73013a09b4b914d779aee3aa470e93589aef09cc1378dd29acf0144b4344f59d1e191474c863328b6365c74c809d1aee5ce47558d8b1ace35fcb8a8d8f2a6213d42b18d869d573a6404e8d971aee5ce47558f1f1be23c6ca9884f50ac63c5a755ce99013a365c6bb97390c8a18ec319864104e65bf48ae953109ea53dcbac90a69aef3aac6b98d7704b635fa6cbce99013a5c343ed8d96ae1b1914319945bad0e0adc02480512e19365ea2d97392e5e51ec6cb97212eb61594b96572fa8b601ecb978d8b1b0e158c6b3572faeb65d5c2b1972da2ba09dc7b7571d8226052ab74c04f288d365e6c58d670aca365aa2dd72f2e3a363a7a7c7b507793b26ba58d6e9d335d4cbaa975d1d32141c2d08ec92e5e3d3c3478253066a1c927a7d75d1d32141cbaa8ec92e5e5d4c2d08f4f066a42641294f4f9d325d4c2d087249d935d4c74c85a1056e1c9274cd75d2eaa5d4c0a28ec90d9e5a1c15b804d1d321f6c3e78f4e9d3308d41ac81f303e24df4b968e7b1d163854135827f09ba39b473b945b2dd23a7474c87672a36207640e948a9d933b24baa575daeaa002cb43975d1d935d2c3ed8ec8aebb5d54ba9800b2d0e04fc28384ef2e5e5d5cbac97210ada5d6e70082771bcd5d6637b82f128a55d5e7ab82771d615d5604e8d6eaea702746b797530d9e5a1c15b804d046a0d141f2840308220e0c3e78e7704fe3a2aba9d74b0fb6141c764d5311d573aac13982671d4d3aae764825d1d555d2e73382771d153c7e78f82771d555bf613f96fcae5f5cbc76c825d1d695cbe13582771d4d5c766bb825f1ae55c5613a827f1ae55bf66c782731d69372e6e580a8939b2734a7b55a383b602827c2c6cf058608da04ed5a3013a1bc428694f4813b39b404e8e7704c2096c7c255a3813a39dc745827504f63e167338c451ce102760f5809c9e2715349fd4f05a66e04d409d80ba813b02747898f0500d201b4037806b1c82390c6ef8e4d04ca5c52782cf13013a02ec01f80a71e0a5bf42868f852b4638fc72182711ca95bf616196fcae2b39547ad856d1cb53c4e622809d03e238ec03581bd074e5c72622c0432d0d027604e800b00520114021803f008202ec78986910d325c541498dab1cce39ec3608c451d0e14acb97822b10de4dccab894e509961c24745572f9c2a0d943e98e98ae2b5c5404e4f13813a3c4cb8ac645008a18cc01f800b01763114b86c5570e4931160a38c449e27027478980a9001613dc2848e81266e3a1c2b18de29e270274005803f017601143228633028e0ce419a85571e261a3c38f4f13813a0104021800b0332100c20882530e3e1b2c1c3970c813b1914319974b013a5c5405382cf01425cbc281855713ca1c8c19a80a709ee3c14a298f12aea3063c1c349e583e207cc4f2572f83e207cc35186a5004d5c5603697152e3b1f6c7338e6d04be3a2a04ed715013a01b43ed8f84813b5c54ba580a70142027409a971d0a1a3e12b8ecf05033210540f8863b081619040f9821b28b6094c0138303091a1a8c2fc80611d7e09c4b97971caa9f158c7004f859f0a3c04aa78ec4ae2b1b3cb43823705865c52ba7c6f30e815d3605d806900de3afaba5cc450286051cb8ac0bb00da1f6cb8a5687856e5a1aac5c6d32b155d1e1689746ab83016c018808f1052209c2b49349278255ecb7745d78bae5702ba4c7db07055d1e98282428483098c16981cf071e0a5c9ed8240905720e4415574590d22252ba1c143007e0292ba0c1f103e6) (ReplayFast.packedGroup 6 0x2e40468e8f03de07cc02d86dd011e20a4413934926e24f0425e87511abe355c4fa8f430ed2154c458829301e127d6359875b13ea126a6abcd5f0172012c0248f431d761accab8875b13eb1444abd49e78a9a154c79b49cd9d1e00a4018802f0ea21da60f781f31e861da475d416582ca01f478489cd1d4d23c601488f0939b01cc761868382724cda0b2c07d082a102c17f81651df23c242b686831bd923c6018802f1dea3aa43b4c553058603c2341cec3035304e4087416582ca016403e80b9011a1d446af81a9001600a4024808f1d760b6c4f341a98ea2357c02c80b9011a3a3c0f781f32e1e153478980f102720b0c7048ebb005e0b6c04741659c3a3b1203ec0bb00fa01cc0b281a91c3e3b120d4c08d017601f403981651d1e358c3418769035200ac4fa8db6835302ec029886b011a023c41393050abe1ccc05d8053011a1b7c435808f104e4c14a5093c110521054205807305fe01c407a800b00fe3a3c7af8e5b1abe121425e85df0352043c0a985771e5e56dc7a147698176014c4358f011b8e3b647c4802b2e3d1a0e05d800b1af61a0c6cb8f568d07135c3b441659ac602ec0058e8f02ca1a0c6bd8ee10ed23d5a341c07d1d1e1c3c05d807100e6358c029886b011a23c43418dbf1da23934015808f104e4c142af943905a25d3c7b34683811a21ac05d80531ac601f403980711d1e1c3c0b288f10016273434186f327ee37624e6ce8f0e1e03d4046802b011e20a4413882f260a4f0448689cd1c82157c168974f1cc2525c04a8e5f0fa6391a4e6c6dd097a12142bb8e8f0e1e1cac04688ef0bbe27342af945505a206a4ba78d612b6e3cbc7a549cd8e563a3c7cf8ee927ee3bb2478cf571b8e3b6472a802b0dd223c40478f8f104e5d1cba741659d1e1c3c05d807d00e201cc6b1808d02ca27346ab8f571db23954478974f1f1d355e6b1807d02ca02ec029800b10d602346ab887b105e023c00094e9005600b40e494471b49355e0468d6300fa05944e68e8f0e1e02ec03880732e9e355c7688e4d28723d9a6abc0bb00fa01c4039805310d60234341802b011e209c9e08d570eb63b5472888f11efd355e72188ef1e19273605d807300a60b444e68f571da2355c2af49cd8176014c43589cd1b8e3b6401586e92ac5273605d805310d627346ab855f0eb63b126abc0bb00a621ac43d882f011e00ac6d549cd9b863b5401597010abd05960b28f6f09ae3d4a341cdc71b4e36cc6eb84d711e101f66b1868300fa3d5c6fc8ef9011a36fc7478769293e20a441b802b015a1b3c05d800b10d635fcb78476989be3d4c26584dd1ae63cca03ece8f0d061b3c6b180bb00a6002c435808d139a135c03e8d570056023c4148827105e20dc9e0890d1b1e37b43b487511c111da603b8ddf1bda1cac3ad87689b1f02ec03b8e8f0d9e002c43580ad0ac615b43b48e5b1aff1c3c11b82931afd1da60298e8f0d9e00644778d8f1b4208f47cf808d1d1e3cdc7bb8f7f0e1e1da4a4b8f7a9b4308f47cf800b00363a3c7978f431e961c3c39e879b27b9363e04694509aaf1b7426b808d1d1e355c6d08d8f1052209c9a493c1097a15a42b18dc31e5e53a4ac18dbc80fb02ec0058e8f00fa53a40158da10ac63cbc6e1407d8816105417e807f017601f436e84d700a621ac0468e8f0c8a18ec3198641011e209c98293c1097a176c6d88ded1bd250f4a2a937907161c3c0e08de72e9e383a6f3c08f104e4c1404a81e31be136c626b86dd0176014c435808d011e209c9e084bd0bb64c1441493490816105417e807f00fa002c747856d1b623c24762870f28aa0e2cba781c11e1a02540f18ef09b63023426b85631d1e53acacc8ed50e1e3cbc38f8ecd0a3e362e359849a94131ba447949cd9c02371c05d886b0d063a3c0058d970ada3e2402986cf139a0a4c11b49cd9d1e1c3c056802b011a362c04746839ac602ec029886b011a3a3c20a840b1c6a35ec0478829104e4dc49e08a09090a273417e8249060601dc6d88f011d6a371c7008e550422570c05688170d06069c25e4db1890a21ac05d8053011a38d4047882727824f8436e84bd1dca379c6d88e3f015a069c0d689c700113b9643580bb00a60234047882727821b7425e8485105208447728ded1b6e390c056952a9dcb1ad404686dd1d1e56fc3ad8d571b425704b8c8dc294133d5c77c8a0911623ac26bdd3e10176002cb948d7b09ae365e77084d51edd35ee7ab84df09ba3d4c79996f32de127369f08d630176002c03f808d1d1e35ec6cb8ea7139a3b845048df902062f72770c4d709a23cbc79d49cd811a21ac6b18d970c8a18ec03f86330c825c2c4e6886b0176014c71a808f10524dc47538733062222c47c44ea79dca3be26cbc07f1ac635ec71a93e10176014c435808d1d1e1c3cb798d972e523c0477a808f0d6620a49a4849b0e82147c34780929b2f01fc435808d2e164f84435807f02923a626bdc86b011a053456081031bda38043ad8dfc9ac721ac05d807f011a1054205807b00ea0bf46b193e11b2e05346bd8ac11d330c4455f4d97817601ec6b1840b00ea105417e80530016023474789471b9e365c76c8ea71d8a36cc74c8ecc9b9f139ca354d978176014c6cb8f091f123aec6e78f431d331374adf4d979c6a4f8405d805310d63a6443d882f011e365c16e8bdd1d56554426e97049d57))) (q (ReplayFast.packedGroup 6 0x70a0b2c1f103e605924a5c6f50e7923fe1b2822891e71b34b8b486b871e0912434c5470e3d1f8e038811289e31b0427845678d8200f443440018fc6000403784f70ace5cf23f2c0df0e3d02760cf8e3a800300046b787e5013a3a0474385631e0a378a04ec7e52e1221ac04e875b1ea502760348de3011a0274b8487e510d6102c036841500d20bf403580532e4e12140468e8f099e134c79b8ed51ca21b349e593d9042653ac2ea8dc310ea540c71448f182062b8a435c0691d7d1f962b39709013a4ed47478415081626fc3f280bb00da01a417e88f110d639c2478c0691bc521ae0368b3f2a7a39b204ed3b50fc6140c2848567013a3d5c7b7886b0ac63c14700486b80d2553a2b3c00b007e02ea04ece8f082a102c2b388f110d602ec036806905fa0272435c1ef03e621aa478c09911e202ea04ec08d1d1e07bc0f9809d10d70b0c074409d817621acba6806915821d6c04e4567811a10542058567017621acba693e1013201b40348e9905fa2b022b3c4cb011a23c42b381ef03e603ac28f80e9052623cc35984f1213523ce3ad8f3689e300f427845679d523bd401e856691e304d4b898ebe90d3546c1b29536813b027477e482d8dd2019c98293ee8fcb050c78947e3800235ba3b4c03d0d824ee2000d3b500011a0e00d93ec8acf023474781ef03e603ac074851f05260b0c75486c109e3126c99f93b885b70b6c551816b156d0b6e0b8816d1535022e27894f480fb219c42381ae800301fc0468e8f082a07bc205807d0002132c9ec8eab1d16135c26f84dd2b4a279c79982db001600a402380491296388c7578f431ed60c0c35a8df500aa047416b8b850ace022ca498829104e3b349b888470dfa50d49a8822926d2176c1c58167035e39222b3c1c903965c4216dc48d011a3a3c0f781f32e823c4c0788ecd02720a4c16186df1bea3abc479802f260e22c20b2c2190092009a000ce8b00fa3a3c0f781f300022b6416d8029006200bc4f3816501e21f94161915c85b72b64000807d1d1e159c16d87690d060b6c24684b32e82012cb7f8f368ed301f40008567091a1da4ba0804b1f463bd23b4c07d00022b642b382db011a3a3c3b487e51eee1d4477e47699dea3b343f180591dea37d408e8769011d1f9636695848ed33bd4b8387e485b73a3c4f380b9011a07bc0f9800b00a601ec03a80f127f620b416181151b9e3abc0478d5d1d9a0b6c6fa456795b2000403e808d1d1e10540f7840b03e61da42b3800b00a601d417e882d0a9a251c78980f1022a0a4c161808f27ae3aa450387e4905b3bf44348ed48acf1da456c800100fa3a3c2b386838d063b5402c882c8d07105420589470d060bf2416c6df105921a66fe811d2e0223fa416c08d1d1e105420589472e060bf22b3c76915b2000403e808d082a102c17f85671d8a3bf478484ef1ed638b45fa45678fc65c1c2b380550fca207e08e808e8fcb209c982855f1c3d1f8e07a85678ea2159a3b4cad9000201f43b48e710fca01ec08e87e28fcb01ec4168c711dfa04746fe4769811a0004246974100fa012403d8ad900fe3a3c0f7876910524d249b8881f0fca20b4638915d11620a4cad447e580f6105420587e50606555a3f2c0f50ace1d443418efc8ed31bf403d808f00aa1da441687e3adf2159a3b4c0552e3637f22b3c6450c7618cc32093790d063dda0b2cd771d5d000603e8e8f02ca159c0008029006200bc01687690aa639ea3b4c1ef03e603c41618eaf1c321b342ea84b08003023474781ef03e600043ad87e3022a03ac78980e9103e0a4c16188bb0ed245723f1c75b0002023474787e500b6023c41493490fc6207e28f8d8b13cd1f8e046805b011e20a49b893491d1e02e40f781f301e20a4c16188b10fc645747978eae8fcb023474781ef03e63d4c2a68f13027203c46fc829305860154758808f10d222c2000ce8f0e1e02340058047103e000428f80d90fca4d246c5875b13cd207e02480470016023414980d70fca4dc44588e668fcb1f940f88829117e023c048811d03923a0436e84bd0bb64cdc0df8ddd0396377a3f2c1f300b6016402a8ed11bf20a5617d810880030124023804b017202340f780ef022a1f94414808f0002016c02c805703923ccc7128eb11da2393435982951e7e3c5a3f2c08d1d1e4dc43f28e231d5e1ad4114872306ca1b2c7a347e5a692023435987e31c4a3ac414a951b1e2e1f4c7b147e38d66120c046805b0dba023c41393c1097a27d43f187e51ab2084440a4567811a3a3c0f781f31df2016c2b3881f011e20a4417934926e2243447889cd01e2513ca0749cd8a3e15342a98efd276e3bd2478c08d1d1e0a4c16188b11d51207e0f781f311e1159e02d8e8f03de07cc08a8567005200c407585531de9159e08a808d1d1e07bc0f9856701d63c4c074851f0aa63bf414982c31dea4edc75488bb0ed3207c4584567822a1b746ad80b9011a07bc0258049289e3bd4754856701de0a4c458886710de4f049b984bd093614442bf95828acf3a3c2a6858b1df9059603e8e8f02ca04543b48ef91e12016c4e680290acd27367848f131d85159e36e8d5b0172023474781ef0096012477a8ea90ac23bf42a680ef052622c4433886f27824dcc25e85672b051da608a8e8f0c8a18ec3198641023a04a43a893791eee3c4c005933682cb01f40b289cd2de2) (q (ReplayFast.packedGroup 6 0xb7e1a6931708aa1fac762412b8ca211043f081c91e8e03e443092f510ca583c420888b114a1e2c232846707e20b7c11e8931077204ac09881b70a4218a46a853379b7e0bdc3f6881102fe10cc7bf8d450b2a34241f38115186e0f1c2d69282a61b0fc422f4f898f0e06141c24dbf97b2108c17b87af86624b9217bc7af07ce545408a8d5508b23e241a682f70f4a2f641db81b5087e3bd407d885d1b7e4c5c99b8de29f13342421d83311dea4bd44528da1186d36fe63f88551b7e358630a8d4c9ab31cec39c8f888f5f0f9c3d7834d1aaa32d422b87a5063210f41da823d01f250d443092f51116229416f83f108c91ebe3d78f571aaa32d418c8d5918fe1084232843302fe358445388832cca525438c8d449ac302e406082050cc235126acccb5063234240bf84331eae0f9c7bf945d1a8a03e4a1f8d590e3e1a643878d61017208143158805080e0dfc15b8c372a22094499f4d5982fe10cc7bf8d45022a32d418c80f90b2a34247ab83e71ab202e4a8e812e9ab310cc102930d0c563562a1fccb5022a03e40bf84331efe35141f3945d063234247ab85952a3a04bc05c82050c563564986871f0e1e1f2c6848e4d2d66101c15b8807186e5a94a1f4d59a8ba2a445468d09081e1024145837f1ab20aac4038c372c7a50fea88933e8f5f3d5c65a831917b2108c23288a525ea50d465a42f7869a07bc219951508aa106c98b817f07b20dfc72686d31aaa2a443d783b505ee50faa9bc58b1dea54ae07d93209ac316546b0551d907a210497a88871156081c2338465071e0fc416f53efa7de356aa8dc58b025d545e1a1917caa2b1f9c6aa5511986e08fc65a4f01887e514423249439e02250aa86c3252135540e97a92ed0fde575c10554fb843e3e3a9b0d68d26c20832a40ce75290153de7518ea5262d53ae45294e9a5ea3daaa5ac0b90e2e5502a49c62b2c9952067389316a8db1924987546b8fd60a2c20d5467886208bc3c28380a8c301a40524f7f81ce3dfaa2fc4b5235d517611787850709516e97a9434a6434c844305451a5ee082a989c1f1069e4c4aa27d1112226158488c5447830e5afa857d0af2d2a486aa1fc34d03de10cc0bf8e4d06fe1b4c3d78237272201249fb543581f211241065429a10e5a548b54885910a2162a0fc07704a54fee0bc8187004d4fde3158204a7df4c7c23253ed8042042a9f0c8a5276b4bd49d453b18d1e51b29acc04729014cfe1e3921aa5bb06b45bd520d82ee009a681cb610342340a3b9c3510ee548261249408903b207471251fb805a074413f92dca14f0e041c1804d046d427e3d194b4a13711947d1c8a51f3f4bd477a4f8f869e009a7c4c43126264ca41a886aa9f0b4ea4224967a9eff198410247b385fe3d9c18147af88b21f9c3d987af051d3dee8de915d04be45c27b1c4691ec6080a147d329051e106a7bbc319064a31027b7c0492a753d5e21e8f569ed710fc77a4f6780e622e27b1c04701d93d7e98f84669eb703ec8464f57887632427a9c6830d5600840864f4b86a2106a7a3c0f904193b6676c838682e7106c994828b0d55001e00381729e87043c07d90849e7f08bc1644f3bae624eaa79bd2f708bd3cce218836b2aa93c9602584b09e1321047844f1f80da093a78dc5ad0b16471a78bc36b08353c4e0c582049e1f0ddc1644f0d8e761aaa784c58b01f604c2782c57f2cc53c0645784629dfb03ec97d4ef981f2067c1034ef581f60832776c8af08c93ba6024950c9c3b10cc70e4ee5835a082a770c4310316039c1024edd87a6119a762c6ab1d8a092c1da4ed9881e0b3276ac36f05993b4621f84649d9b0b24166828706853b163cf87a90d553b0e21984689d7f0304b6c4ebb888a582275ac44b2c413ac613795c29d5f36f4b2e47f38fc21fca755c50b29f53aa61319492848301641204ea7885257a274cc2712b7d398636095389cbf134c9044729801a1ca26ecc7871bb1370e3688dc29cb71ac49d848ff8d7e23fa72ac4572d1d39462bd96da989300b46244929823224a2726c4332c4d392621396069c8f012ca1f4e4380be5452720c1cd2851379e2148de69c7f111caf84a9b80de2a6a71ac03d2ae138b603395c49c5301e4a334e258076546a711c06b2a99387e21a95e29c3b197cafe4e19809e545a15fc049057d383e03c958c9c130994a754e01891a507a477c06511dd0806217820093cf1b444f34dfd891a5d026fcc0512a3937d628295109be301eca1a43a580a20e926f6d655272a4b6a6f4c64d2c51379e32a96e69bbf161cb204ddda6ea4f641624189831208126ecc34d03163b726ebc66508ae200a6e3c421064a117a6e1c4a90cc25b026dfc6532d75356e32a8d5a9b7b036cb444db791ea19c26d9c0dd2d5936c60cf92d69b4f1e941db4da58b0e19d223fc47f041536861e384669b2f0834ae581309b1f10cc1004d7f8342082a49ac329126935ee3f086730fe623d439592f5274203d410647f18ce24e543f84d73886258041c04d638b2a04ba6b0c12f107a357e97a820c9abb19841014d5b817e07e26acc7a128b90e361fc843b08be0e3416f4d5780da02922a7c5410a9e191a5c2c6cb2b792b662d996d50bcd2a8e01786b525b9157e02c855e953713ccba14a078d9e0b0411b49f5a6924dc4a3049e7809e427a262c5050989127601e86c109392736035815903b6) (ReplayFast.packedGroup 6 0x1b3cb9e483f84920bf2150c6c9047104be07d858b025e20f441f92f511063bd41fa82a0a9a30ba4a68573d808608e2173d2f525da516c207936085c70b9c1fa82e28f071b24164477f8f061dfc7864f678de23d9ab9cc4270ca605c40fb57358876118a9b0c44d26c13b962228ee4ae675a94b1e8806ae5f21540fb553380a254cab1fc1ad073a58fc105572dae5a32ec1e68ceeae5b0f0c1e38cc6ae53003c00b80a0ae4f0f0c9175723803e00440755609ac12465a3bec049008e0dfa3bcc11f1fbd1a163be86850ef15c862209634ae3f10841514f0d8e723c32b8dc00b031d5c661c1804d07014fe618182ff00e64fe2b80c015001603b29dec021002603a29a6c44d04154cfe226820c9e1319742ae863d0bb12c86219971482573c24694843f164231fc192842102560efc7a1cfa308bd04ae7a1933f08aa0d347848d2902562dfc21f8b2118fe0c949a688a51eed4d36694843f25ea35fc10593bd1aa14cfe784933f1a513c267a1845d0856114478483d726993ee6b7e804306fd3c265908d092e320f8c7dc97011e115c667a18451085611749a6c47b269a5c5e0888d54a77b06649de571582fe56ccb4457138382443a5d9cbb319de2da41e58c18ae230f2c887570f8e4a4752b86c26920195c2e1789388ae130a3406894f8ae0f1b243628384ae0b0cc41948c64ae07213c42f570198fe0c8461b4231830e08c41c249439286240a3aec9130eb95bfe3338806873758fc1cd52f1ad1a113497856fd86fe5b0411b56f98d9e1c82b7ac78f0fe95bce1a687850f023b123ccc7eb0f315bc607d858b26425902b76c6990e415b6e976968cadab41c403b82fcac83111477a4f4b8fd23d2a838c30305fa1bdc45c4fdb9fd23f7412f8fda9e8704547a18b2106762c84b2096da9f735b545bf4f4387ca3d0a7d8cfb11f72045c08f9070a88f198421994469eef10842324f43822a2c847bb8341196a0c747a156e790be520642781d49eef52044058f76ab675b04ad9837ea903540c2249480aa07044465b545b889a540a7bbcb2128b63ddc08a83412db704547a1567388ae59cab60c37f0da60e0a7bbcf772d823272b47c2851f09516ea2d84332a722c84b478cb525fe3552b50c4492d415a3eb478c40adab020c61b56c186320c3c6324885910a0a9ab5fc071037955962299564ad6720448c741338b3604ca0e9c857109e074a7c2c7331f09357e2248d5eaa3703eca8d545b964232d418e80f92cba516c41e951aad1f5544640567b84ea487ab2ecc7f017a2f627fad0051fea09d4803564daa9a3f848b5826b232d590e0f68609038d5906b20830f062a2faab20cbf906423102b1cd31f08c558862d891c6909b21340ec51f38ca658828f0c331065e30627fbcff723e658e480b4ff79fee09ac13b91e0ac5311146cb56278ca6108cb10c16b03ed582612f916aac0f01a403682fcac0316b48c155fd836a502a1bec43106fa0b0c1024ff79fee097c80155f18d3a1a8c39e55e9802600940c755e3822e416aaebc6f70e7d572e13c827d04c6489aadad5b510bd16f62de879d0f021dcaae2c5af1eb5570e2d9847e9e1311147848ef4ab8303d49795421889a5084b464f099e122182adfd17b0722467a81ac4cf20694e462269390ab6f0d341d955b5909e075aad4c1a3223556960509051008207f2858d169210a0b748c45051807e02827dccfb920a204948585599ab1a360413d8d90ab1b35f4779827f1e053ec67dc8fb102364052ac2c2751cc1560e7798ec704ce35f2abdc40f058955c601f80a29eaf3d5c8064ee18cbe3b82ab3cf311f2609fc6cf5565901611eaab1c44d1c7e06b4a105551889250faaa7d54f04e6099c8a9554f9fba096c7ed554daa9a09a41338fe8aa9b45cc13f8fdc86df0dbc20d5541a45e403413991ecaa7b09d48a950ad869a1e941da4b21964234a41f290acaa73114c23d50ada15a2c8469492e9164234a4856844f069a0ccc65a8449287e355440587a527120edc1da951d80ee51ea856d0ad164234a49c9951ca7230a1c17e933501ea1cac9c8820c9ae708bc6b9551d9a12111461b8cb5213603e418a951d10165202a8ed2252d2a42d2856cd09088a2c846948333196a50fc6aa8453269a426c8569517ac7a5a9440050ad996a03e408a810f2159545618182fd0dee544603688b8a9d74bbcb4850a380da428aa40cd55287f1cc47a39391a5de5a32590c45d16420f6c99fcd09087604ac5bf8c3707a60cc47d18466964311740958b7f186e0f4c1988467022a4cfc22e8a91151a2c840f782df1a1210ec7d14d5988b2356299fcb7f186e0f4c22e95169e27197c7894f57a002097c8224b2186622c8216fc34d28ce4c5c3f482de96432c845ec8ef988464b925d9cbb307a60f246084bb396c20f1c5994b2196420efca758466964335545d987e708b22c841a69317290218ec3d2939105e20ed2590c12b087e3e8c5904bb382562ecc1df83db08ce3d5c77c4bb3825604545d94ef9914a4bd45bf8cb51df234225d9c34322fa2dfc1e98c369643119c232842316420f245d95337869e0e0284dd5111a1136fe3da880692630454314c10f0a4303ec84b42f78e864762095c2f7025631fc19284210882426a095c33107ce36fc0bf945d08663dfc6a281ef15222a3417b8359266e0d346ec8e4d1a9a1e0416f812b1969))))) (q (q (q (ReplayFast.packedGroup 6 0x10a40fc58058c3a18242634f8987ce3e22078c015001603c2b1cd63903f106ce0bb81b2b007174c1c1572d81f25cb2c00c43f1afd3ece03b94089f573ec408e811902423eca093c129024e3eaabffc079098d5f1e00a800b01d1479e8f386729f6f1bf43554f258aa63c923bcc7792f8e3edc094908ca4a34944268925a9db33b6425557fda02e40442679012aff71a3c26357f9885207dab1dd63b11e95fde20383fd07015fd600e800f01d95fce2999060afe31e1c2ec57ef82ba063abf0c2192fc15fb67fb8f171e0635f41358ec6ab3311043f9558dab325632bf5c64d18594fc621593f0afd3193c55e57e78c9e2f1a789c4331e2554862dd9520afcb562415a855881cb039476c8558ab33566413c827d1e4140169fd8468a007401480157e3884607e2bf0c21d058d5f7e3678726836716fc0d94c5d98ba125463057dda32a46f413f8fe6afb74dd4254939b0da20e12becc6c50d920e020c3c18709555f5e36384aeafab192c68f57d3a5ee3dda5e4c64f0c9a192c5e44ed980a23b62ae5c64d0c9629ba0c3c433030e012c0fe5005ab965f4c132827b20095f4eae5900704c2409abe8c43329f60e0c1c0821927f55f3e0cc91e2af9b209410457cb81b2009aa90c34f2a415f263278b90912f1b3c44b41b3869e06ca154c2a904115f1e3bc811d02423f9abe2c64f0c9a2f32be1c64d16155826b04915682e710c40b957c18c9e192c5e857bf99e23b9469257bb8d9a12a2792c6cd1e494836020920d014d0e1e1a78386af73108c2108b9ca10f421c8ca811b20b5413682697b92f764182bdec1ad23c55eee08b8fe6af73046c08f8faea5f301bc8fec0430149479e42d820aa09b423482681251f6d1de684287792305478e154820aa13b10fc97c4f1786e63c5a7fdc7e7069a42727facffb23ce478c12f82771fe9479e7fd827f04d23fd28f1cff904d6478a7fdcffb23ce096c1398ff4a3cf489c12e90269ff747f48f382671ff53b66218804b009e3b62801d7b92436487c13f9002af735ee480b8269201d5ee6135826724895ede34d85c0ab6f01c403995b6af6b096c8aa4abf884227ea189c313157d5ece3268d189f1f4bd49d54c3f886607bc5f1d3291f1e106a56ac06f02a12b1616b82d322ed2afe55f8ad5158a2f8a55fcc3f17e60c845704313957e0c4a6aec0dd1ab95e6e21f97858ce6216c106576584ca38b2b96c4492d792b16185830f15895c5e326864b1a792f7621f96bc959f234c33a431386262b3c18f8ac0957f0c9418c832b17b90c4e1868313157d2b5618a830b15a94d8697692f5050e0cd422a9360ad7f197c70f565dae7222d477255e3802e002c0ca420f835a083a98fcde7263e3ddaaa6c3fd100554e62248d7e8ebb1d7449f507b85960134b164f1b84460c8c8fc439b889a067c1cd93aa85c31cc41a384470fc20c44bcd82851276217444487f504160e64170412f9e3604ba40cc41f1df90bae0da8249077104be09781152cb904be0979717085e114cb3c971708a604bc217847d022a5c5c09781ef085e114caa682eb2a720fa418281c11a0603ec83d4771a82a576c0fe42eb8fce043ca2582eb10321dc4400554d87be54e2365c6c30d961f7278dc12f022a3c6a96ec1810409340e96e8d02aa735c5c097842f2a713d4ebc38f52a16f12d485b54f3af0a5afa96ec19f25b94786b968c11180a0f0460c493181c205f40fe412f825e4784498918e8f8b1f149df412f926204bcb8b84532ec943c6006800b021543ae02180a0a1cf43ac878825f21cd24c64989717022a0d0c22c94f310020bd429054f38f8e5c5c08a8c3712620d0c22c812b025e5ed440082f105ea1ce439d97b32e2e0c1409583b50772087c1aa835329e65edc15a95e32a9a1b2435580130471578e84395e31fc15edeaa7916b22ae0974a798fe0af6b5c5c61b893102561e94bd9d72d233d24c6097833312615d4e1ab841aae0b02f4ba9563f888a0f0c1a3963eacbb0d14b82412f8256338c61b832f17b231fcb2e8427044604bc63f57b184463062bd7c24f1e3e01dc0f657ab889a165407d97aaaf4319840be97a0af5b4c0c71f57ab8e5e582a9fec1ad27f93dfe21a8f7e8313197c21a80e103115ea610295a105895bd622396f49e8f112c7a357a7885a5842173c45505cd579eaf39675282a0e94aed8f08af4b088c8aa4479889e11e2bd1c3ff04055e8607181fe9e374b8478d579fa5da5c829e3c6f9278d5e76222844d1a155e6e142842510255e66006801d03255e5e30385b0aebf03d4baf57958e4a4754bc9cd450e3231fabc8c4231df95e3e97b9734af1b145cba7578b858a1c3cbc4c6cf0e3d5e1e00f801902115e1600e801702194bee07c92faaf071e94403578190165842bbfc33108bd5df697a9746aef7113479d57799dca35424a1c44112855dde2d791c6aeeb1d5c8e757738d3e1a9439e5771a5ea4bb49b04d63863a358ab50c31d2d414fbe21193eeaedf0f04684576d879e58e4724447987be11e2bb5c72f0e6632dabb4c68f0e7d5d9e1a983b6aecb10b423e576390b22104a8d5705ae0a463abb0c0fb2dd55d7e0cc878b0e564caa6dfc4571b7d5d7605e9536aeb71134a9b57578dde1aaabaac3ff076d5d4e21f9536ae9b115c3d2974b9016200aa73c44f10161e94a735481a902215a9fec44727f95d1e2268ef4ae83) (ReplayFast.packedGroup 6 0x31a434c68d0996137c487870310d135a603d8c7090d3123425987eb0c86106431c8631043235a436a953330be562437d93c706b21bd42e18d6d10d23de47d085d31f3a1d9c3bd8919260a23f6a1c84c31cb921a610c86d50df612cc3a4875110d2359c47e8f9b0fb23c8a6b6d8850e923b8a6b4d8811e8a1d243a88f4130f63bda487c68d0966132c48798571e91243ea9995890f0e628239ac68d1b0a617c37a8d99099662dc6c8874f1b1a617c37a8d991bf21b54c5b8d91082e10146e9891530fa0b2a346c48d0fd6105c32187e9083218e420686310fce104c10c848331721acc26e868d0df64f1c35586d70dea243c029807900ea01bc25f8d6d077a0c1c6b48d791b3a36641cc82dd0426323c64a82470e6a1e34a48490fb172137410c868d0df6132c26c890f1af21fa43f5848d0d561bd46cc86390c62190c20c93c71b3a36342068413098635b41de839930fa36646bc8417081a0bfc6be82653169243e10c87e90fd6123435586d70df6105c32184130c7e010c97c80a7046e50cca4381eb02c2009cb2780b7027604f4a7f8eff1dae394c7158f1d0bb609944874d9ba90e07ac1c1468db172137426586d30d9e1a3c3598483081a104ca12954500a601e403d806f1ada35e46ca8d9b1ad21b7cc408d990e160b743468d9d0f8e0eccc3b468d84261d9c1cc868d10fa091ac5cd8b71d19483620b8643082618fc09e8143016e009c906943302c162de10c86c92ead62d616a8bf0b0ef1fa43f39876933751d44cd8df0ab2b015c0e79594b1671d5c7ba5339a6723892c24c7673091413e018904e9f6f1d6c77d46fb8fd61fa42468fb68beb17d437d5803ab121754c0158b18fd61f9ca5f48698fd63c1c4348efeb15f1d6c3a78f0ab15b158474b58abb09a62a699c98a28df71fa43f386fb07621edac53c4cf1c4962963f5875b0eae36344348d94b1471acc26e9458aaff014420b84052afd628635786b11f323df46e98f648e8f1fac3f38746b13f4ce4550557faafe3cbc165589d9f221f047c95865b0be3c0c37a8f8b313a37241619864b13b617c37a8f8b1e06105c20280b90596374cc4dc7531ee162663ea8f6ca887510c9f258978faa367ababc7eb0fd21234bab53ff80920ad409b93feb12b0bd43a1559b9f3a566c71945d780a2175a47ed85f30f6124c7698f5d00b21abc3a48f610de63da449984cb2b1217542e98e2711fa3d92249d85f0daa122c3f58643083218e43188219278e1bd42498fa10e92474a249d85f0dea124c7cb8ee30d5e016449984cb2b1261bc2e98e3311fa3e72249c4930e921d3cc428f7509ce5624c3785d31c6223f47cc5893805604940474ca98e5e32a2c48c7e72be1623e36f80591212243498293c1105e515425e81a32b296236c019588b11714cc24d58898c2a5622c43d87b1d25621676b8ecf1da6374c76f588380b224cac3dc7eb30f562063f5987f8fce252ac3ec7eb0e923654c3dc2b72df161de37c9876ab2b1374aca587980b212343f587e90fce0864c2f86ab0d5a61e4c3d987710d6398ac3dc7e90fce61eac3cc7e90fce61e4c3dd8771f2161e63f487e709ba3d34c3bc5f10f6d61d62ea9588b0e30e642f19870b0e73d442688d9eb0e30b54647586f8daa3862c36c75b1ce96176c2e8ef6b0d73bfc3a88f78b0d3133c7425867b0ce134c26c8f34b0cf3d542678f38b0cb1d347c358638be6573ac30ced700ce3d523a3c6f50e8d617e3f587e90432122c36a86aab0b312343f587e90432616435586d70dea54a4c2ec7511e89616e3a88f96b0b31b3c36998590dbe1d5c76f58598eae547c7cc58578f963d42c2ac7511ec13d2635986b11e914c1e37482591c864c1c3b4585385364ee28fec06d23f9614633d9586b09f1c64585584d8d66133ca07584b885e07f2c24c3631039611e23a833cb08b3f6c13b826b22a552060b5948123e51fce39887f2b08710fc9d3568f82065a3a6acc7e71ab1610607d85892f3560fe469930ab07b4d14985574b88a65d2a35fc19f27560f14b73422b80721afc115547180d60104a385541822a16aa43bce43129a20e443b487390e65152800d54104ce096c800549b8056098ca4d4689805e1a22c1dc2b51bf160e602c8263011d3dbe15a8f6ea89704eca2553e58dd24f92c1bc38b2a2160d62cb858f185560ce1688e2cb063455c8b5825d1fc160be01e822ab05b19742ae582b9be20eca9cac673272a1fbac14c22307a247ba8f4d1e91ffa40a412d9008a3d360a4139826723d160a68ff825d24512c0e2cb859d1605609e0368252b04b051c055571b802e5c6ac11c71917d960860cf844523c522d672488b51afd607e1938f76ac470d341ec9622b03b0c9c230581b959e22b2c0cc22322b9605e37784c0b02b4e5433a561582065852450c7e1050a2284b484f8582063e12c09c42703ed49460399386a49b494426e84d7249956ae128824f0d1e56aac08c233046a002c34788b8a15b0f6c8564aa384ee2a8a394c1ef0e51083e222820e9bb310cc6ec48ff807223fab70c4272dc1603e20a80010e2e100c1655639805e4572057c067015d110e13584429af711346bd543780e250daabec03d2af9069602e81a486d310941b45631886a58c2a5ec199297935ce21196388d8b1b146b9563bac7619c2c06c5f32ffd602e1c0950106fd602632789b6b00f)) (q (ReplayFast.packedGroup 6 0x2424c264e0d80ce24ca6fbc7eb0fce0bc4aeb4df3822a185c28f85ac9bdf010c28494328053248c3468f931f4a3d446f78f9b00521d5c78840299bde3e6c3f393310051077e0f58d8480531acc00380291dd2376c2998d8b11664d249e0890b11de503c7328df303be547477741df84d209ac7988d9f028e077a6f9c7eb0fd2004c02193dd1b3e09ac7774029805200dc11b82b51bb537be35980070fd61f9c6bb86cf30f61c7cb7c8ddb1e22147c1498037093622cc45b93051072253470990a10e863bbc16897649247372c49187510e923c44c3d8f9a9ba70134ab949239b961f9c33f88110fb2248c6e94deb880a103423b4dd38e923a4a6e5c68d1d19248e202840d124536160a380a88d1b141c3464cf98ec65b6c488468d8d1a36146e98dcb0d92523c03f8007082e10343f394d505fe378467c8ae3065e560c3eb8f1099f301fc3f3873116120cbc04195831d8e2dd41f08cf89bc3309c3988bf49ba71b24a478e969b97323c2d54d858d92523c74b84171b0a04fc364948f081a4e3437882ff0d1a001c73a8e6f05aa49445fa82631cdd3616364948f1b351a36364868d0a16523c6c2813d1b373a5c2b68de49b0b1a342858dca8d1b3614c3d85071afa1b240038417081a523ca6a8d991af20bfc16a8bf504c21a326c2d8970a1653f46e5891d882e101448e4a9b8e0e1aaa346cd810fae367a1dec7eb0e3d001e34680072a66132cac493d51535001e346800731321a341de87d530e5323e321863130f63dbc2ae4ac38c8618c42ab8d770aa92a6e20284130f0e5d22346c68d1d191cd639a8e84924761ec23b4873a79e363426b8f548d1b0ef4346873589ae35c2346c0071d090ef600384cb082e1014021868d077a0a84119953304721b3c39a8f5930ce21cc054891d8286051c165487380da01ac5618e4e8e6b0ef4a99804305421a34034806b00da001c265873510e6248c0a180a91cfe103420b82fd099e3c0c7018edb05a607ac54d4873800e0ef4a99804305421cd4346806900d601b40a38873099e3a32439c4cb081a104c79e8ecf1bee392ca26891d1e290ef63468069000e132c1de8873191e35b439a86c9291e36142668dff0ada3de26c2cdf70ada3d126b6c84526e91cd6c338734991f0ef40038c8f0d921b54c338f58991f001c4398c451eba0ef47aa80430996190c3188237056a156c9ba98671eb2523c3a58f6090e7001c34683bd081a105c034806d05fa1f9c3a188731eaa37ec2b28f6090e7103420b82fd0fce1d0c4398dff0ac23832439c7e70e8615b42b18f78877b001c2658417080a21cc0548143028e3a141de84cf1cfe37e44df82ca877b001c346806900da01ac43984cb0152051c742840d082e0bf400d87eb0fd218e431f8219077a395c72286c90d561bb437585f90fb6323a1dece850fd61fa410c83bd1db637ac36486ab0dd615b477143bd9d0a103420b82fd0fd61fa431c84130c7e08646b68e031bde1b2435586ed0dd60ef42fc8e1130e238326b6ce850fd61fa410c8e8d0d921aac375856d1d2d21ce206868d00d201ac036801b000e1fac20b87e90826086404b88731bf63b4c7278d851eb21b246b686ab05fa3bec37682d3077a3da41cc80fb15bd3616346806b000e393c0368ac39da601a46fd8097081a104c48e81eb1e3124761df8269071e0ecc07d8ac290e71a340e4835900d601b448e84cf1b360efc6e98873080a104c6c28e4a9ba710142098ecf1b0b079c6c24873871e09a44394d9b880a104c0f581e71e2a3616a1d8382923b24747468d6d8d1a025c03680690996105c202840d0d92523c18385af2d3e0d0a48ec68d081a01a431c806b00da001c20b863f05fa247474686ed0dd617e41f38c8f1e1615b46f74c8f881a104c1de8c8f1cba15b46f04c8f991e37ac6f98d6d1c21323e6c28ecb1dd63b8c2f1839305ae323a6c2c56d1e4e3e846b6c2610bc652f254dce571db610342098f291e41247620684170d1a01a403682fd012e006c3f587e904321aac364822f1e064cb4189468d8086001c34686950472132c05384050826366c3e587cf1f2661a42458e7e90d33d6439acf3d099a3dc2346c4cb0086029c20284130d1a2474a99468d8996010c052868d003a029c20284130432521c0f587352c9e56cc11947358086132c0538643082e0294346873503d6521c3f584050c62104c05b85570276248c7dc96c10e3e0b2a39ad743027a02da346c0430996104c31f821910d1001e26584170c86104c31f8219091a001c39a804325f201bc3468141027602dc434c869004d1a3626580070e6a010c03780a725f2123420b864304321a3454d813d016e009c49181b329fd248e20b8405046608e436782ca90d350cca4381608d1b1a3473f84cb0d1a001c39a886930be1bd4c57986a923b50ec6cd4869a5f262dc20b84051e7a37e4c2f93750dea037c7c588691e060b2c4df989a90d3051c42240078d1a62dc26588691e7a4dd4ac4890f1ace21147c380070d6e174c7c6490fb16e61946fc48458c8618c46b3983b0ab5001e43498b70d1a3cf436a84cb122a3724015985f0dea3e2c6e98f870e1637e410c86fb1db6084c31c848d0c621fac3218419278e3e44ac485c326ea147c36b953306b20a4cc3785d31c5e3e343b3877b1232248c0028815108a021400340059232247440a8839000a) (q (ReplayFast.packedGroup 6 0x120c24680070fd6190c3f484190c7218c410c93c71ba61aac7c08e2b0dea1d9c71292e71ef107160148f55316e3dc424687eb0fd2086436986ab0dea0192024c0291eaa62dc7b88ac3000e01246e283771eea3ce429981c50a463c72297c27b04fe09a477f8d8d2a0e3b5a291cc2d1a5a09fc27b8d8c86ef1facbef41c58fb23e0a024cf39000e0124a0a823706b21b4c7be81c506ee38ac40e87671f021f047c141c580523d54c5b8f71009208dc3698f7d1aee3dd479c8ac3000e1f7c78e81c5184a30b427b861d0c22148c29786071b1a2cd46178c33039e171449785e68a1b4cc47bc41c5809208dca0a840508263c74b60827f04f6363477f81c502823742032c7491ef100a66e587eb0fce62b46c198ad00522b0c4a480651f0e143454dc7591e0514363f3989515350196c568c011bee00a4561894900ca1d5476f826b04d23654791850d1c6130060148ac3129262b40328417080a1f9c6068c0101720b2c60e8043266208da60ec75511c130363f58417081a1f9c39e87430dee0bf2600c0652142300460e8ec704fa09ec6bc8c0d1d953076032826b04ca09a46be8ef3181b01a409a81eb21d530066dc82651b692a6e2b18e02939b1fac36782b70e4d143602181eb12090196014806515861fac28697891e81143601480651e7214343aa8f3c91334f04982945527ca1e3c61d450d8d9200a40328f390fd61fa410c874b1e8a1bacc4886aa80cb00a456180070fd61fa410c889900ca1b24286852915363072286c065005237ba032c89900ca058c0148ac30c6218fc28686d30bb227343aa8f7d0b8e30ba4e6cf711f1a14a42e38c288a1b22640148ac30a1a27347b8450d91321d5444c86b90052001c6008ee91b8a14346dd4c01913200a4598c7571dfd22660148ac30fd622644e8d7891ee9226603280291586309c6b28d9d1662308435e85c712923e1c4e888989663058c2028631017214ac1028c291716171c0b8816b1f1a300459883e7181936760328d65000e397cc269339184135963e587cf1f26397c7cd8d771bb5309e0148ac3000e38bc003857b124718443068c228a1b4d24485984c80cb00a456180071246372c032852b1c5d01966e58d9d124600a456180071c6614340328dd306ee1b3caed8dcd1f0e0ad4597c75b1e0d0196ad08c210a1a2cbc2e18c270c220192613cc271b2a62ac7c34c27800e35dc6b28e111b9130867cc8d771ba92cbe35986bd1f1914362e195a1009a12cc15081851c7214346d188991aee1af47cc450daaea001c31c840d0fce104c31f850d2a96309c59787c30bf20edc6108c0b03421e3c73148998d92001c6d18d771dd23654783805b0062516409488989c73001c719c5291c5f184460e41c5856a05040e24e11b152525a54dc9d5153537be3ea8f829247248c6e54dd182fe03ba6e5c0291d1136ee01b988a92931facbc449239b3a00a456187eb1bde14a429589230d92252438f89d18d92001c3f587e90432274435586eb0ac23e5a4e8c50d13a12526026953b0d92001c3f587e90432368c6bb8ee91b2a3c1c09485611f2e1bac355802513a2252406d861d031d368e36487eb0e3e3732491c52b0a52001c4918da3183e125c24c80651c5e37246b2805b309a36a6486906d2b59019600394711c5e36ec6e480651b51368e294852b1246568402680290966001c28781e71c22372c9d7818f2e5238cc6dd8dd51b9236a435e806580ca21ac2b08da31b6a42846e84e339aee04d4718c5631c0d372e2958529009a372c05080691b4638be6bb8e929b47158c6d14dcbab4201343188dcb0d2a387c11b4e11809a18c4aed81910326387cb944923805212cc0038dd306ee1b3caed8dcd184a143c0f4892301b606426f7c029158630b26e5c4050c620264be880c90405303679589d50fd61fa4206841304321b2435586f10dda0ed47738fa7072230326cecd9d0fb238e26cec029158638ac6ce8dcb0f9638e26e5c0291c5612cc00387eb0fd2101420982190706309411c801300861aac28785610dd638ca6cec6cf1c6227362948c2c91c3365413e8f068d1b0e2c2ed89cc8053367472785091bde1a34ab38d9d1bde38bc6e586b1005238444708f309c23393c6ce85091b3d238636e80070e0a24249e0890b269224347a8882f0fbe23826cece4f0a1238bc6e586b11bde00a400387df0f7e3d347968e111b3a613472bc90b121224349a493c1105e2382727cdcb1bde00a40038ea5184a1efc708cf2d04fe09a413d8d9d1c223baa717ce2f1d35238636e803128b25654b77849b0b66144432888e09c5f00a47174e4b80b600b40e880909c5f1eec7504e118a1247f40a38e749bdf00a43e387d91f51248e021837703ca5ca40c94029800e1fac3f38923005237bc7088f450f961f647a494bf1c5d384601487d91bde00a44918007080a10343f38e970cfe204423b8df71cf21acc7068e6e9bdf384401489230f161a3425980070c721034209863f1f161f647908e4b1bde395c2fc83b72959392e790878b081a104c6c898b11db639161da82672775384601489230f161a3420684130a121f647088f8b1b223c84c588edb076a099c1c88c129c23248c70887eb0fce52fc74b4e1180521f2c7a487d90a12248c0038e2f1c22500c7938e0d1dc538be7678e0d1e2938461688e6f1c1a36042af826b260a) (ReplayFast.packedGroup 6 0x62dc37a98af1b210b5616a81c50052617c249890f1eb23bec37587531ec1124e16a81c51f6e0bfe014985f0dea62ba16ac1c5009200a436a82191ace3d746ca8f23316e1bec2498f86838b15dc014852f0fd600a424587e90daa07149ee985f0de262bc16a41c58052617c36a81c51afa62943a98d910dd636620e2c0490052001c0e2875b0ea6126c7c582ff0b0e14044919588893700a4c2f86d7000e1f9c3758f871db635dc6e4802b0d0507162e2805b009200a4c2f9533000e1f9c7838ec71aee36e401581c51e0662bc24d808f104e4c14c198742838b1bac0e24683a86214322e2c049025204947838d771b7114be42295970c2235b2291c4e91ad90bfe78582631dc501262bb802900920bfc3aa80290092140454d449b80fe105c20c840d2b1a09f4bf642ff908a5cfa16ac5611f1501262bb80291ada01243aa890e809300a42bb8d6d00921d6477d81c58ac23c2a024c02930be1bac2bb8d6d30da3a32014c8fd00521bf4ac84029838a23f4c5b80290092001c16a87551e7a3c0c76d80310d7214a4094852309350b560e288fd316e00a4024800704320b5479e8edb00621ae4294821300b2126c45988bb10620bfc04782671e421f4c7c686831f161714371852e8d0712343f587e90fce1bd499886aa8b8b380c2b28f8a8a5f3cf435c84830a5e3e2c38588150ece6272297c2f50e8d0bfe47e98b7005201242bb8ac3023e049470193ff1b910b562e281c591fa62dc2468029009215dc56180070fd61fa410c81c50e7e3d047c380310a56373416a8f970dea1aac3698f9905fe3b7c36f826b00b21d6c78393ff1c0e047c7b942ff8e7e23f416a8f97316e3e1c024807b28f62cba16ac73f11fa62dc37c8f86838b23f402485771586105c2068219038a3d0438386cf139a1cac37d8ef70d060bfc76782d517ed071647e98b7009215dc56181c50a5d1bb616a850c838b00a401880490aee2b0c9db88bb269220c448589490d661bb400381c515423b7a0e2c6ed11fa00a400382190df61b4c7cc8e5b23a61f1c2fa81c51e451bb647e8029009215dc561868304d6273476f807b28f61d3c7cb46838d0623f4c5b802904323c0c783826b0d9e1bec763468391fa62dc01480490aee2b0c13e852f92923e1a014c0290d0662dc2978efb009215dc561875912923d72297c683005262dc024857715861fac3f389cd1eba1d2c2974683809200a43418f590e7e1d547ae46838d061bb437c873f0fd661fc7cb473f809215dc56189488e0f12343f587e904323d047a286cf0dea1aaa37cc74f00911bb6341848d009215dc56180070fd6105c3f4840d04323e1c79e8d911aee1b3c4e68dc90df61aac781852b1db61bd47c582ff05aa13dc65146839d1a17163aa804880cb07ac05340498052012403287170df21a0c3768f591b2217143a687de8ddb1b24c5b8d890a1653f4a47891d0e7e3d82341c6f9009200a440e8f590d061f5c7b6468380521bb438380291e321b2403287eb0fd21f9c10c86ab0d0624bc77d874d0e7a3d82497c6c900523cd46478ee913aa14cc6e0468384321fa43f586c90d56004ca9d802500421a0c0148f3504f2099c77d8ed3191e51a477494cf1bf6370419a8533022e255a376c007271a3c6420684130dda1bc47b48e451da5207637c98b88f2b1d3478146f98f2a012437c881d11fb00a474248e180d6568a40ec7df310236623efc4f329863a5a37cc795009200a437c8f6100ca1abc01480070eae3db477d8df71da601643ec8f1912661efc7b446f98f2a1be4c4087d91f491be63ca804900ca1abcc4084ef0e02001c20684131e4e09fc37c936913360ecc72e8ee318160e4cc3c46f98dfa1be477198831f411e56024874900c91cfe021872b000e105c20691fd28c23b4c6fd830705ba03ec57145c586ee39d21dec2d50abd019601480651e6a3d746bb987b1b823bec01b83bd1eb261542e28d89112e0a4c6bb8dc1006e0ef47ac86b330f63bec00389490a3e362c45b93491072242c4a68dfb21423b4c1328aa08b8b35dc6e08037077a3d64c3d8efb000e1fac3f381230ea23d844a494bf0a3e3b4c6c585238f2a60e21ded87b1df635dc6e086cf000e1fac3f487e704320ef42918d890246171476986f129aa1aac2d095f112c61cbc7b045c582461fac3f3826300b260e44139305287a14be6c18f608a473bec0038417081a1f9c2858eab291e3b4c7b082ff1bc209847b687d71e31019600387eb0fd2086424698b700ca3cf47c38d770d9e61ec6e486fb0d563c0c01b8edb0dae1bd47c582d50a1a3644021806f09e64be490682388a1b098c09180592ac260e2032c7eb0fce252cc43806486ef13cc0a392f880cb086403283770df61b3c9aa84f311c10dde73a82651cdd0196032985c838b565472c4065800e086403281c530b61b3c37d9858838b1acc003958f1e150196003890b269201947838d771b7200dc6c5851f129101964849305091a1fac32184190c7218c410c87511f2e1b3c37d93c71dc623f47d040498fd62b0c4e880291eaa62dc7b88065038a3c740148f55316e3dc40248f390d66001c3f587e70dea14bc3ab873f1dfe0ad41788dc51dae627c6dd41c580523d54c5b8f71038a3b5c03d87491ef251ec59841c580523d540e28f7d1e720ddcc5b8f710fce1d242864377b16e3dc436f82130d66)))) (q (q (ReplayFast.packedGroup 6 0x7bc217934f2bf211ec19c83e512b30a44ba94951930a25dc290c1ad2239062e2c3818b0a42202c52845218b0e062c0ca8025003614844a98453060a06fc4ac89c512a25b1c77249ef91ea19d24e2c4530f4a0f7c1db83ff1389272650b89c9044627ba0c5c95f0662275c0c589b693af193c2119842831719ac3f381ef1dfa107c513818b180229fa4e2c80b0d461a743d2938907be11e49f483b8921f5b2cb9c4195832a187430a8609121d21162458845235926562298dcc832b29e46c185870c122a1430a8ddb0cde23d497a8195275228420cac6151bb619bc47a92f511ba3b9430e869d0d2a1234012801314720f844e289a9135a12d42d98de113460654384899504721c0c50d90fe938b0f8433788fb118e23dc42a88f511ba4bd453c861d0c2a271452c84b513ae30a4b33819925ae291a4ebca1f3026287c52c869d0d2a123400987090472275c3818a1ba4f60d7c90249c587c2187434e8695091a004c2d997391bc2286c25a8709138a08e4381920524f609cc2714de187c229e430e8c292cce066496b85e7096a29026edc64f0c9626b26eac59d0b2e2552581c59116053726246848b1b9240ec2678dd189ae40ba6e6c80b2d3929e630e866b0b5e182400d8021021629e44ac85871eb529e653c80210036042c30e866b0b5e187424685871ba2202c5208dcd12a5374624690bb256603ec25a89549b9b03ec85b4a798c2a182453c861d0cd616bc30e848d1b9625542c3945e9b9710fcb644a7992b229e407d864b17b93726246848b252e085c9564dc58792443a426d1f302d621326e0c8cd11f5243e246848b150a299425a890f234136ee25a856e9b732094c004db58342478a6b6c98b30022a124ecc51123c9062e0c58d6c92db0094009848b09220f943e987c7031a1764315974a916b5f244ca89c912da276422288b513891afe0b686be9b4719bc9a296e09b4307bc330931c9b3f115c1ef87a52eaa11e26cec0072a69365604481d89b1b009400984351b19364606e85569b1b036cb5f819303f936262be96629b071a8c34a848f0916198406e855d1c3e1c826bec81123a935e606e8f129adb122c248865f2fe1359e1eb91f09acb447c1379128981b10ac6064c8f8cc25a9a614c34d08ae369a613c4d11fd130867f0919109a2464a60ed1f723d6098c7ff4c0d869a0f5c1c14a6f87ca5a02422c48d2376211426791ce930329bc0b58980981723dc464853498073a94751931c98032a444af89e10c961674198979b0ce6610c07c8901083e108450888af144e27fc98b8da114712fde7f9825d22f52e362ce8672970f088c8b04b31aa9e60c2597c6a30d2a123c24585550aae0af43904ac3879a0cb42334a9b88ae42b24eac19925ad274608190c4939b07bc32d86f293370ccc99e49179146245a4b1cf871f2e1d44783452180360084085852092af15b4861494b8036004c053494987c64fc2499c451279924be35d985292470a6c3b4491d80364fb2487ca7f092a29d247ec44523cd22f639791c091331964b6e4747891a226445e87471d02133439f48bd891a3a1426788451d191d1e37d87470e7d22662458e7f235a39ec37d48458996207634e86950e1120563a387d50fbf123424587df2342134c8d247df899a13648d84747891a122c8d684cd2375085e26e9034842b085410b88128e7f1bb47438e890df6471a383c33725d11bee33e867926391be6215847c8a5b14b48d346f38fce199498e46ed8cfe3a8c33f86770cf63a9498e449f8b8e127a369c4dd0d66395a35cc3a329711a0e0b68169171917166018b8702d62ca2297c06d2909148e02a811f09be023a280d30527825464a50449b80ae22f2249d24d2ff90de635c8dba85ff158c84a41c582ae4f12024c70f2ed21c7a014c051000e37f4ad34007805254cc2028413038a001c27d9802800f0bfc02480071ee10bfe0e280292a661014209850127aa6232003c04905fe3df4358800685ff01243e58f82800f07140248f1d0052617ca998007080a104c3ba838330de17547aa9597108a3bfc3a88f790dee1bcc76b8e0d1f01071602480290daa122c3f587e9038a4f7417f83791ef21d247ba87511ace3bfa1bcc029038a1fac24587e90daa4f743ec8fa50052014479787d905fe1d247cd42ff8052617c0e286f11d19071602480291bf20714abf82ff0fb63dc217fc7c7009200a46fc81c52afe3e04a9983791efa1d9c76b86d51ba638ac77f985f0dae0d6400386b104ca2a844858909121a246c98293c1105e1dec70494390b8637fc72995892796078c2748d8d1eaa618401696ef011e077e2ed8115286d07163e380292a660de43ed8e8d038a13ec3ec82ff03be367a17fc0292a660de43e387db1d1a07143ec8eef0fb63a3401484fb000e09ac61241c580520124a998359000e1f9c7be8ed71ada21147c086b10ece140c27495971b1a3d542e1826b0ef6226448c4049805254cc6fc8051080a104c2bb8049038a140ca1d85d526ea35b41c181eb014e02a403480df029d0b5627694fe838b00a436a93cb0093012401486d5038a0b546e9849305fe126cc5b890f1ace3e1a24dc02930be1b5c0038f5d1eb2389c6bb8d670dd61bc40168dc11df63d843768ed285ff00a40e2804905fe3d746b38fb685ff15dc014852305fd124e01481c50092617c6ca8d891ace) (q (ReplayFast.packedGroup 6 0x4cfa010c95f0042122c3768a91031627cc2288333050e60242ce88bc93e71bb45488021031627cc4d08a1513ff193c6f649f380421bb4548818b0dda2a4422480f9041a4bd447a859d0ce650fc32789ba93c30cbc041813080431bcc24580210036042c3768a910b0e123497085ad211a47042b691ae8aab113c2aa49c987ae4e0a34ec44b0fe5004e24586f30d3a004c2288333050e29643d94013804a006c0098021299d262e2288333266925568bc91d705ba42524a8c0f50de62844391cac52161124606d82c48917122c2bb86ed15221c8c248864f0d461a5439089ff2d96379cc038a75017228c2248c491136d1c8e3768a9103161c8c4a88a7e8e471c8c4c549518dda2a442488ddb091615dc33788f710aa23d497689b723e60fb42149635140519a621491f28aab0f5cab544918aaa59a424586ed092236842d78a910316181c334455594721bb424589510b5a1a8c34a87210aaa1c8c24580250036004c0108147066e051411b89e1299e612c8f483e503252546376848b0b4e10bcb098a390d461a543908723004a006c303898b0386254488b455592aa18442aa49ad889a35fa4d4cf5704ba09dc91d496d97ee459a4aac6112cd225524b1d48912c609b41388259244d258e59f825b2cf5228622588a08e471874391895589161bb42d748bd95325dc498047238e4622f423a801b004a004c0108337299e122c0a38695046e1a8c34e872113c23fd48f487090b4228e245ec48b0e46051c00d80250026008419b94cf07d2004c34a823713c21f7e800919e8e4f114c40047238c3a299434a869d0e121a8c39086f313c21c0c8e591c90e9a46122aac48b0dda169a247c6ed12d9122e3768a910316122c50186ed15221bcc2c388bc89171bb454885870e4612442458da10e4e26b2245c7230d461a54247848b0c561552393c72312c61f7c265851f0de61a5424680130916468c8d791c10e4e045471a803d117620c42b6908d026a04dc7f3918300b60c8c04747df8fbe27cc391896301721bb454889a912aa375419486ed15221bcc24691af238215b4b6249a981721bb454896691352193c21481f910aa23dc376867115211f7e34e86950e121f7a4b1c48b14a215624a5c42f24051c8e34a80130f2a1c8c393c23722b91c8e245848d12c61a8c34a87230f2a28e44a592af253e4af43ec87cb24fe1c9c962494b8d461a54391894a92c71f5435186950e461e544a5ca39258d2476820825d24691e563768587152118e66cd8e84892318e431884910faa300a248c6a30d2a1c84248891d0de6252c3ca8f8a92971bcc3ab87491e1524763798962892312444a5813f12391c9e1b0958489231a8c34a848d09221c9c51c8f5d0de63e5c2b68e068923123c246894b0c621bb4245849114a215747ae8a17091a1bcc7b085af0a0e1d247ac44918c72123c37986310d461a5424889c926f21c847038e130faa1d2470149c9891e252c318848b14a215744e48a17880a10340a284770fb211f24e4c0070de615b475e894b080a104c3768025002616bc7d285070a121f643e58f8b1b323c9c1c0861d0c2209dc0c9959a92971a8c34a86310916123c4a585558e4215524a5c6ed15221a8c34a87270b0e28e47ba46ed901e1bb240ec417142d1bb630d861712961bb440e89c914c9207630b881c9adb037c2ab49c9891627226b3c60d03253006137825904e2401a59fd21b04be4912597c61b15212a1630b895494b30f749c94a579e6e600250fc42b1acd27368fc921104ca47b24d5d03314b240e24d2c0b9029d2606295852920c91bceaf886f312d92266247848b13491bce50f85772be2273437989810afa26aa379c6f31131260630b95f1143e186c4e6848d0916295c2c7860d130257a486b84cd21b1295e50f857d14ad29e640486808de71a8c34a87170e3e196459780010de529be21f981e94b3133c8224a518d461a543904a3993fe1c6453a4a31891e122cc1643d580020f547384a2f867228ba513c42d144d28be21695fe944f0cccaff4a1fabe2062c39f8a909437468cbf991be942f001c16349c99b925ae4b5b49c58e323a9a499c333126526b6351869509164ef43908558934b19846c849a3885e11da4b6c18b152125a604f85a6916b10fc21193188317006c0ca8025031606f44b488b48f8b5e3c772418b8316065422b896d060a1f124c2c64f1b45260ec0092f713ed1a9e353980092ef068488e496d831606544b687c492e7161c6dc496d892212343d286670bf206643ea86070fce25b4324867111ea4bd40c592d714a125b6246848b263a2cfc53247df8fbe123424591a3235e133c8de4969891a124433387a30bf125460cf81a1146122d60c587c594a235b4353c85b1b49062e0c5845310161a9c19b86f91016062c353833701561f9c0c5845310160654012801b060a06fc4e28a1b077e25b43e2898512ee260c4b9965d12d11f1645a87c5146228bc50b81a1084e520245ac9a513461afc4d647c58c9e6082353c80b08a629bc405818b032a114c1828025003606fc4e287e70d461a743a0880112a2201431d82570042044c50d869500261a9c1ab8239143e22d44e487c501552726216846f13912546012801b037e25424e4c0130d2a08e43e1964d2c12051c03083cb1391287e351802108fa106c19c829094371a8c01286a70042) (ReplayFast.packedGroup 6 0x18f4a9986d504323804c3187732a421aac9be84bf00ea052c8268a9d158e2b2c0d091131f9a137c88a42eda35e46cc3aa91b0800b4dd428c853b0a82150c28f95890b8637e4149953306b2174c2ea8005296e54849be805300da01bc034916f235e417c8d991b721b2444484582130d6e00cc0ab80ad0236031c41a883b0012247c345877a800b004cac485d50ba64dd428b85190a7615042a186450c7a147c2e18df9052654cc1ac80510daa001c10c8a1105da3804ad398630ee65484355937d0dae1bd403a904d11e23fa47d78feb1f7a3fbc7f88fdd1fda1abc0198767000923c6478826b2396423c2b291bc91e345dc8b8856521050bb600391af20be3f948d8827d04fe049413584df2302464c8b7955b1e6601cc176908b029623c2508c0132b12174c9ba85170a7615042a1863d0a3e170c6fc82932a660d6436a821914221f0c8d7905f23663f948db91b90ee600ac09286b70ece1aac36b86eb0de246d48b780058e16084c002877a9423004c9ba85172a661b5410c86ef0d5616f42604869827a518239ac06f299518e60ee85f300f250222fac3db2705105e2ea81dd2241104e3068190881b284420b8ea50f96001c2098405070210343df83b51cde39ac73c8ea114ca0e4465e4417882e28545089355081a104c2fa806d2a0e2a1431c81e1273917d650888690e6a28547528a5126aa1f2c0038413080a0dfc5238c870fce334451585f500ee285ca3d8737146128ae0038413080a0dfc0f68e3d16aa35c40e58e16942f001c50b8f191d663d947b48e2714fe396a50bca39000e503c4859371142e35d46c088951ad5285e39b8a992b363c9a434cea51422001c2028413132221a4439c7cb070121a67528a1114a2285443487cb26aa1c0400394191d0a39ac73f8a651cc121a69aa840d0826013c2ea84af0d1e21a49c0801702b2095c3df83b690d3001c0e48e851cd62a8c6b84735942a284452893550e0221cc39a840d082601b454281e1296e3614434487390e628547528a5126aa1c043f587e7152219fc3068a2b10d2575c9e586cd142d2a462028a11081a11dc5484a998fd61f9caeb48739d4a284452893550fce21cc33f8deb1021285620b82f126aa0bbc31c44179d4a284452893550e02101420687e708ee105cac688111d4a294433f88731849105e2068a11080a11dc00384131d4a1f2c1c0806d290e291c00384170c86101431887e7102219fc30d80a7008a00fc1628557142a29747494a919d4a1f9c4084a89808a12aa542d0a5076e093a4fac15903b601044fa4a7fa6ee225253ac3c12e6929ae19a80a494cb39e41b08e9a94bb335c38c8c4e94a329447464a558fd631aa528c7d51d4929261e4977a948f001c5238ead1d820d8c70d4a479c6e0d841b28e20948b1bc4a884a41839a2d4c0d68b56936f013c4db468980b21a2251fc141289928e600386b50d623b02518c0071d7a09dc6cc4869b0ce21a2515cf031dfe134c77d4a17861262bcc594a15800e105c32184050c62155cb924a118fb23a924f9c7330e5e32ca4f7c733195126ee0a19570936f17540c949a1808201ac0ed80a2932301b4a43483f879e260a3bec01308aa0a1c1a69317262607ccc07877d004e56dc41f497d88a65bfa152c2230549257e00980cd2f951a0e00980d529a517168878fe103964352245c6830b89065600986cf2b79059600981650175006e007942a8027122c548801b032a004a4a9d69125de4ea240ac3d92a8d004e00d861d002629922b5c56b23c9084610886c1007a597a009c8150026122c548897d1531232e20f964483170c947bb40138026062c52a801b089a186c5488615148e192c3048a490b661f848f296bd0ad658ea3a3c34d28b51cfe46d88ca891f1674339977d11e9062e0c5801a8917186c00d418b83162cba00dc48b15221cfc2c5848b15221d1c00d8a848917122c009818b14aa006c4a9859d0cea23d4976895f091e240a4afc0130316113452a448b8916062c54c448b8036122c4af498b9f1e23d24bed79f13dd122e220859d091525e642a88f712a3167433a48bd8882108c327889986624e92422d52f11ed1e56143833506051bee20f83cf08c500961ed945a8037004c00d80251522062c40888448de7165c34e448b8f2a19d2012c7470037009400d848b1522185c301897d14ba06fc0d08e3b1c7a1bec88e448d8cca1ffa245c01309162904009818b14aa12342d08a450d2b19346f6448d8c0e004c4bc86f3091a009400d81bf14920684a27448b8916062c53580130cd61bcc397881123b1122e30886950c0e062c33888f525ea4bb4245872330022a223cad65111e91c8e2c386a38e5e566234ad5cb1bb6168444c448f80261cbc52a448b802625e4b908990804315848e240138916008419c86f3091e1a54009898b0d451bb607a87228d47254445e46958916008419c842d0d461a5437680db2cd21c7ca9189f28ddb26843ca89b70dda2a44247867311ea4bd450893a9137528463ca89b70dda2a44247867311ee215447a92f50916008419c8d7b13224eacb708a3f25d228aa4ddd2ed2caa28524d0c795136e1bb4548848f0ce623d4976848b13765a446bd89a0936f008424586ed152219243278e1f136d280e38f82c893e7122c01083390d461a5406d966913463634c25871f1e1d22f654c8a1129d6))) (q (ReplayFast.packedGroup 6 0x434c14d90ce9acf11f460ec21d043e307420d847707ab1f5c1ea4c1d88e2086c10c8b3113b909be60e826f2442097480e49cd843608644e64a6193ba1a9434b8d6714c21a9434b821b04b21c848ba4d6784321a9434b872122c12986390918684df09bc12c900a943b0f7430d80110046287432d8d672a15287630b861b0c1a261c0118011031a1a5c354878913ba298434b80110032132c04480a7095e28726d7c6a50d2e087410c97230e3e0b323f2d7e10fca0b126d5c72f1451238600c8023037d0f761ee895b1b56183430d88e114f536ae30d8011004618340c98c8f14e2288c30d89870d2e00442588a7b02da435c30b849514c1287610c8fe31f7a505c7f785c714390f7608a860307ba186c4c34d718c2e16aa601d8451fb645cc12e915e93e310fc98c49978d4a1a5c97084350e3e5f82472c21b043e537a1eec1c914460f74526895b1502107c21f980125ea2294bbf48e19366288c213973910aa229c1ee89f71499226e352801f0cee23921aec1a118050cae19692e4864b194428895788607109cbb642cf8022008c10f821907020dfc3c3818e83cb10fca288a6e81db27ac4b78169132d028608a80a103ca03b44de83df13e20cac16740ed937a004400f832501d203b473c8da306060d12076c011003e03a40768661137a086c00c82192a9e0d7482889f1292a0f344f541e583ca2772181c1ef06050d760f7821b0022087c10c844f085e11eca8583b507664ca44708e6b1cde10346b884cb097e1ef474641e583ca028408a821b0022087c10c801f06420c9407480ed03de198419d8345089e10bca8583b326522384aa78e78867737246d143258436086482a905704b6416a0f2c0a1022a07946d78dab064a0c846f08dcc864b02840f2811507be272c192834520b1079608a8011003e03a40f281fb08660cec4e182190fa61f648ee433b822a0f7c19082cf868a37320f2c1150022007c07483df01da19840f7869f0d2e086c00c86a9043e0864234835d0642373419d8455051e39ac737825d1ae20794167435d822a0f7c0f7835d0d3e1a5c354821f139627041928455051e0d1473a435d87be0454008801f01420b441878dd501d207bc14283bf043a087c19d8dcd1cea39cc4e58421087a371c45292f511360d7420d84571e8e278a1aec21922aa07ec21990d306ba270a6eacdaf1b5641646ed833a8237045c7f940a181f60454050811b0032086400f810b12ff420414f909092cb427423340a1814226f214ec29f053a45521eec98714460f3c526411b8d4a1a5c39040a182360282181c44f085e4ca2050c1151baa0c840508dcd1b4502866ea8965022a02841ee83448143030408a8011003202846eb844f08de0c0c0418d711ade4ca2181c0b906064d0c4bf4dd7822a0d126eac115002200646ea89651bae02844b780831ae235bc6f0c3451bb7113c23793289baf0c241ec83dd13d627c421f841f1e85375608a8da3065e373610d91690432455410d93bf04ba509c7ef4da3843608648ab916b04b245f208dc1150022006410c821b2a9e029405c801f1b46045400880190432086caa780a5003e096c13a91730a1645c408d810b2105372610d82192f6a45a26d1d15304d2457c285915d021653ba183c455060d259605c81150436004400c8219003e5824c1880a50a16042c843430392ca02f44b740cf88aa0a1c18181ef086a106c1a98355032a033c07080269b4315f4b1241279f623eac0938fbb0246414a6cdd84f15b536666cc8fd5226607448644d999b323f0c0e790ee9b3307340e590249b270c0c3b982fc9b2304ac582437587260dd240ed77111e91fa64b189bc8d6f0d343be87e9000e207435b838081d7005400580ea9b1b5cc41054d83869a0f641c14d818a6e18942e54d758b0a35ae25a85749ab33bd42c4952a99a3166433a4a798cca29e2421c5b32cb104c642181308f63040c86047ad8f621eb42a04195850e0652659c2870f2a0cd40cac2fd264a06541624ca98cca20342298802990f0664635d2f525ad30fe33387fe980710fc5fbd6e704152f8eb0a93a885830684ae142b185620b0420d4b8587260e3c9114b3fa25a0e448914a4186be2902597c26328790a560398294959700c426d80591b252b1614e80c6802702c4023801295471a641ed834d0d361a3c3574a998f4a375a40fc055103d2a4603a9364852f38249ed8296950b471484a811f1fe129fe2ac83a522b92996325867094a316cc2f34a478cb2168c34048ef836206d44af437591de178c1ba4a398dee0bc435c82508027004c97e4a31802640120b9c01302e528ae00994fa942f004c5f14a15802630fa508c01327f523c600996f29077004c786477f80261dfa3bdc0131ab10a3e009828e85bf004c16f4773802656f235bc01317091abe0098ec48d57004cb27468b80263aba31ec01327e9150e00993dc8a83004c35540278026009a25fc6df00b21ad4139802f097e52842a08091078a53b455045418d6a512225fc6df0d6a09cc9e9449b8062134424d42ed80b2110c34442d98cce1e8c3ff4005a6ea146429d85430a3e37e414995892a66175400282ed296e54849be806d00de01a48b791af20be4364888908b006602b408d80c7106a069416982d91f090bb600293750a761504508988905da004cac485d326ea145c28c853b0a86) (q (ReplayFast.packedGroup 6 0x30ec0d88da69b5f115419a828705fa62c43ca4cb388aa0ffc1a983550d5632ca35bc4310d6d368e2108d729b3f108c9d24d73864e504a435c06310d523c61ed88f09acf36f4b1842b1800e0ac241fc41f107d356e00395a6893f202c6cf403b8076127a614c27f2b29085e26c8216983b0c44b474c0180b2526a597c059165d272622789c8970b0f6c6144b3f8d8260ba115c36504552a664048a9894c31b24b9e4a4389e6530a518c0071d7102be12c80ae88870164221438d87de0e32357c4550d5d281621a97a890d709a443548f188aa23c24f6d7bb1db127ae2198a3093b70adcbf242df87b60b7a4cbc0351d61264e003955a830f38740c346c58d861b124a8c0071e2d253e1ef94e691ab199c3d688028ff703ecb6396ea8ff3108477e459b83023dfa0c5c43f031511fe327864b17225fac617859b159a11fc61d844d0ff22cd40c082011efe1fec60d47f988fe30ec22687f91866166c5668d7f10e74bd447a895088ff1fe4619859b159a192c61797eb0c9e2e44310862310e62354405858908fd235659a8c1b087e600470e92f5180e229437d4873932a060460d8f7f087e1fee5f684212a191fe63fc8c1b0ff630ec400c45310160c123fdc59b02222b323fcc43f0b365b24566459b8c9630bcbf5864f17220374b348db31e26306c59a8c07083e20fc2ff8c328ae710f43118573111e23541f88eec88ff080459a8453060a30cc0d0847f18264e2439580fb0ae64d74104447f88a60c1461984451dca11fc430878b1046200439580fb0ae513c69da88f48923116420d42f3886a1242074c25f0f86473a04ec0e923b208640749163043645dc1fe821d0ff21144236809d23120b141798293132e5f8412c97871b5e154c2a690930a3e46a48e086ed09e2166c4a747f981d20ff43f287f923ae115c10d91770fb2264c8cd47e5902228743ec8219043e21ca074c0e90ff65dca179c6a50d2e087410c87e481d30bcc10c9167043645ec1fe86a50d3e1a5c008821d0032463c12c80e905260b14bf0871f0aa6147c06f854d235a471c27884cb09b613347f991bb300a028a074c21b22f608648b3918f04b21a9434b872101d24752179c6a50d3e0bcc3a049d38fae466a4e6c03520de4ee24e5c34727f9270e32a8d728677086c10c833b22f6459c12c918e86770cec10d82190fae4efa19dc21b0432368c19d826d04c2454a3a2c31b0e8a5a424e0d32322f10e461c8960e937b23dc5c64109822a5e1c10e821f01f24bec6f19085212e107420d81090681267618e87e890db109c6ad48058cca20123f9c5c12bc90c1e10d821d060d116e2ce87f2821311b4084845710210f762ce89d682130c2423686a50d3e4f9c1ee886d08b61fe45268019003e042410d895b141a255407c908312ca264e1c88a3490db11b422c88108fd350d407c932087bb1a9434f93e708da0ff4184821d04320cd43f4899d059a036c0a0814501be26f41ee89cb1326276c43689d2937b063c5028a4302061ccc2be90b8933b1fa419a86a50d3e4f9c236843906121eec4ce89bd25c628124ced2e3133926f62118465114a4bd49d48a0c92df161c4eb496b884619540fb491f8e625082436c59113ad1fa619a8019003e044a3ddc6a50d2e4b8438f43dd843608641ee475d8eba5a321eecc030fae2cc21d9c21b043a087c736917b1cde56c2167d83d2e71070e546818f8c06070c22e83dd1012199430d818f2a9a0b3a0c7c0110046086430d860d031e0eca167c2cf0022008c10f82190c1a1f4cba843b38f8e1eec1c241c38c3611741ee869f0436006401186a9043e070c3db83db059e0ff40df83b2838711741ee802300321fa40e18a3515022a544c3878f2b511fa610d83db11c20ee23e8c3c91e751a169d1846688e356fc8ef440586ca23fc436891f0d090a764578a6e85370a7482a829b20b10d7e3ed87d5233d09be8ea87d7233103b61af8a5c813b03b41f280ab080a02741fe80ed043e08641f2838108a2086c3e4896304de0c444e04405813a113c07683fd043e08641f283810fa2101410d84710f7202aa3e8c3e5043600640118219037a587c3e4896313b911c623887d1167e44a23e8c399170a486a238d249170a44b2202c09d089e28d2170c737020659fa076c09d08a2113c22989fb152a288c51a82e11419027604e840508fa11c404e86a50d2e1f5c39080ec88e30274202847687ab1f444fd40ed8436086474993bf1cd639d4074c29b1379027653080e9013a03b4215842f07aa086c10c896b0fb64efa1eac0e901da11c4b0f40ed813a298410e821f08360864733829b1ce10276074821d0032008c10f80ed07c64ba4215896f13da106c0de809c81db03a410e821f01da106c1ea847c81db11c421780110046587c0c680ed21c903a607489fa84df086c10c87e881d309bc23b842f085629844ee80ab0432086c4b187170d3e1a5c0088023043e007c38487bd0a0a142c1da8a3513861564074809f031a261c10c8a231b8e26ca4e1c21914ba088c1e1832323dd1f4638c8a7084df298460e8d67015610bc21589eb2c3e09bc4b589bc84df086c10c826f0fa23fdc60089cc92d7008c008818d0432264c4e1896b1b8f05a46e349eb93d6587c07682191b9127ae3ba801100460864b0f818d1b9a47744f54dcd843243a414d90ec9b93463c14d91669b8f) (ReplayFast.packedGroup 6 0xa687186d5005200cc01690691fe204948dc8563238a13fc48a40298daa014474e811d1fe206940368029025236720d2c11d1fe21b5403491cd22f2382443a8837024a46e42b191c509fe26fc9ba891523a6147c8348119015a2b12092c069239a1cd437a80ae823b1b540288069239a438c74e8ea1023a09f409281d10396467488d81a522f2382443d882f0a4660e48e284cb09ae15148dc85ef2b9d06961d3934700ee22e4094d1b90dee03aa092c125025209048dc412980a21d5c2b191d31e5e4712092c27d052e45e49ba935523721d5c2b191d30a8e4712075c56d23ad022e8dc856323890196032919c80d31f548ef406780be46340339069016204dc7238de080cf03d402f8e9f00ce3fc426f81250e9e0bb2033c05f231a01a409d8503008a029202fc0672372022c7f8805f235613148e6822101163fc403391b900be46ac26280ea8243290c057405f80be04848e2405f80be42540458ff100ce46e43a991d72b7213e4346412180be42540458ff100ce46e4aaf80eb94864734057c75123ad017e03391b901163fc4037805f0242471452191d726da1d448e6405f81163fc401e8067237201bc02f91c50eb651dc8e6405f81163fc4057906900be0b4c07a8067237201bc12c8309047a13cc52189bb0286475c180943d15c621d49b8892f23a61534572849515ce1804a7f40af80be1b040458ff100ce46e412c82992b8e04640568867139a4c14295943d238a290c8eb408b80ce46e401780eb235606948e686ef0252136c8e293692abe446c84a808b015e41a2094c1a5239a03ac8d586c1005e016403391b904b2265c834808b212a557c8e281291bfe2b2c9eb91d70a3e14a4149947f23a5022e08e808a834b03ac8d5806723721d5c0d4875123a60b444a391d681d7016403391b904b203ac8e681a5287a38248eb90952b72090627382218eb647120d2c02f10ea4c149b888772dee24bc265906927b2474a075c067237213ac36386ef00b2096407590952abe56e48e291d7025250f443d8e19301a20bc8718c49223503ae03391b909d61bbc017980d223609043ed919c81170b4c03391b904b21b04075892f0ed2474c14981a503524734a3f808b23ae471426d8b2e8353016412c84dd0abe4c1443b408b80ce46e4377808a834b147c2a68acb238903ae16980591d3a3a84433886f260a20bca1e8243103e475c36b84cb09b647146e684c12b0e61442a585a6815f00f416982592b8e02b40d2886680cf02bc07584cb00ce3fc401784d509a247148d584fd0d8e4f5483490e302461f6c7f8919d03a2523c75491d680cf03ac26580af0dd2019c12c81a9235600f426691c50ace509c8ce822110ea4dc4ab783fa8443090c721954905a2425488d8069296252ca0d4c0eb099602bc12c80450d8e12bc2e1943b27aa476c20290e281d702bc374806704b20c2411080eb1fe215fc8e285670a1606a48d589bf09fa474c16490690536089c56b8867260a0c7412141a9815e03ac7f8857f238a142c2b384b304b20e3c19240eb815e1ba4033802f035247140759069132e048c28686bb165e0b448e9907d23ad06a601780af0dd2019c12c85610252475c34486eb1052209c9b89305125e090c8e982d128a503ae01780af04b213f48d586c101d6219c459892f277238d48e982930a3e1c92075c6e900ce4c141218e4305a206a484a40af80ce473435a850101d63fc43ad8997015e4712075d1cd0a021d4412c8e9f0afe471407596f710ce21bc3ab930527824dcc8e98e0927ca26fc8d58b99093a14c42928da10b66227a280d1cd0dd2096426584d709a6133c7f891c52356159c0758045014a5bdc0348867212a4c1472140eba39a41a405784cb09ae133c7f891ab0ace00fc2a480a501d65c04ace865f086a175423440afa0d21ad4374806704b23a7c4168ff1005e21dc9828a090abe4254168813901620434038911b0a0202bc0484877805e1ad44138867011e0ca49dc482d8d6a0964a93930526a6382484a457f8afe1a363ad91cc8aff09642b1909500d215fc834803f26a604d443388b32afa536c8d5457f8ac2475c3ad91cd0dd609643ac91d323be1c3c3e4882d23b6219cabb45678dd209640a1813d20d2425414c80351c8621dc98388750a3e46ac9b88df5116247321c7c38f21c6159c1fdc7cf23b50e3e374806713ea21d445f94a10d1a4f92192d1b9284e446c3608259047a3a7c8ce83b911da0e3c43a944315ea4d249b885df093a38d449183fb0afe0c926ffc129165f1a249ed8b2e9bfb09fc7f84df79bee46726fdc4f70a1200848dc4df784ea459462291d31bdf541c6f5c74923ad37863aa91d29bb7004c8714dd78f3e0d541db4dd580164d926e6c0b30a7e4e622a2c4ad095e151429d85cd0c8d37262ea8f249b8f010caa94161874e0e7c0b04daf885a57e26d3c1f10d56603a659d83d2dc11ade22a83352dc60a1c17e8249196636bc6d3980f083610b460d8455066a5b8c14382fd049232cc6d780cf0f2a1adc395843f180e2e446e38c3b087e372461b945b10a65ce43068c2e9b9311fcb1d4dc788aa0cd4b71828705fa09246598a990f4a30dc1db847f2f9d369e22a83352dc60a1c17e8249196636bc35581f1083610b420e80df0172033c3ca86b7183630b46038b910caa07e44298655087e115418182e7166a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132cc498138805b00a4265919d04fe00140169069012645e436f84bf1802459441795a100d5024e01484cb012646e402d8e9902464592016c029099600b40498184805b46748bc84bf22ca35dc0164185a3721d448eb8029214242542b1813989f64712091c021231a09f404991b900b61b7401484cb000a3a7475086d50ea2475c09c90690056048c3ab808f23a620bc3b9890d2a3e476c4f3823b0eda1dac2a782b10ffa0be43a14139800a3724016406b921a547c8ed4021805200848eb84fb00d64712010c093237200a427d8020812700a427391c501260432094c27d28f6463208bc75b2319024e01484e7238a1d6c8c6806baeb23782014c005009e54048ed86b10052024c03581171fe204a48b2802f2ade4dc448581392c8e474c3a491d7030a503c8dc807b2981061626b84df237235a48e241398baa0012094d8750009045e0358991000901ae002950123b6024c35891790baa56248b2811710d612fc88d8ff103b601aa08bc0050baa56248b29179012600a4a8091db022e3fc426b802f237255bc31c886722364c14a964117a2f200142ea958922ca017c8c6804f2c8e474c049802903ce01ac88d952d10ea4dc41139069028202a2035c04f095e1a5c0ac806b004e013c9cd8729275d024e8ce807d8fb2477a014c0050052467401c916504ee097c7f8852f22f100e636a8dd280530014027827f04ea09a47f8916522f2371c36a9589030a08e2002c069239a00a48c68005233a01f401c827f04ea09a47f8916522f20114a1d8dc70daa562411b823900da0acc53596231e3d00e601c91b900fa045c88d8093000a4674014918d00d24734871812923b647ec7208ff122f20114a838d5723ae051c010412980fa00e48dc8005233a01a48e690e32876174c7f8958909ae392cba2916480fb00e48dc807d000a467403491cd21c6132c2818ff104fe392c417890d2a3e04768ed87cb23bd045e08b809380d2473435a86b122ca024c8ed4117807246e4002919d00d2473487191fb296e3fc201cc005233a01a48e690e31d3a13a401c91651ab656248bc85d323b63904045d863223500e62748005233a00a48c68069239a438c01c827501163fc4022943b23b6045c88d8e41039a45e41ca86fd306d045ea59980d028e1bd48e2810d8e9e475a045c07d000a467403491cd021a45e404584be821b13a49aa407d800a4674014918d00d247348718e9d0dba1b7c36c91b922f2475c2748d5b1c1e37c4a8382f122ca446c2ed8ff126a2225402b81cb02ae0e2c03e40058052463403491cd000a014636e811d23710016014918d1d3a3a840029179021a459402886d52ab2356c4c98237237201cc155909501d728e4075410d800a45e408b8ff100d2473413b810c822f011428181eb2aa5043608687d323b50436014918d000a45e403491cd21c623fc4338847021a045c26584d723724d1ca3a8df11d6e446a086d0e311fe4dc4485806928c64732002c069239a438c109800522ca097c09481391fe201640d2800d0016012c83487d323b623fc433886f260a20bc1218689293e0b4408a810d21290696109800522ca01a48e6825f025204e47f8805900523a7c0d290690352476c36885d3095e13a427d91b9238a15842b18443312506a603491cd04be1ad40d490e2834b00148b28069239a097c09486b521c606948ed81a9a6f623fa0d2c069239a1b442e984b1095e152427491c52372019c17f4139a1c600e4014918d008a140ca1d94c703d652dc0538a3f139e476c84a911b00a641a447f80ad038904a600291650052463403491cd0116045e7f880450251022e2658069239a097c11e8029231a016426b84df23724714045800d0016012c6389069022e219c982824305a255744aa4117a1c623fc11391db11e6474a045c029231a3a747508dcf23a6022c149829f20d224542a481450d1e5674b8093970ba2561c263408b9b9e474c03491cd04be438c01c8e9d1d4222c4433930504860b446f586f50e82130434885ef0a890016014918d00d247348718e9d1d42014436a8ee9046e41a414980330116132cac493750ba2147c0948ff104d6135c8dc80052b0e2a4484a9863022e02b488d8c491056031a094c4cb03d6029c6c2806f238a134c8dc408b80a200a48c68069239a04a41358ff10a06531c0f580a71b0a4254037808a825300a48c680510daa5a1c8e98ee920d2562c8ed8069239a438c0948ff10a0607ac6c280ae82531ac402c80330e0a0914484890d07164c1441782430122023ca4f82d10392072c08a909529e6446a08ec6df0db245e48eb807b28f5046617f91c481634d548bc40af8eaa4712032c27b00c900a603491cd044201a48e6802922ca00b40288f2e8127174cac44029805242540348093023a474c7f8805f22f2473405791b909ae1d6c02d91c51d321d4483491d7016204e414a40af80be45e48e680af0dfa0beca294093a39a00b44df8220805304640148ff109da13fc04540298232132c014916500d2473413890e30072015440f8e99024a20a483491d326e21b342a988b10526024c057412580d204763ab91cc823300a48b28069239a04747f880550eae474c9ec90691d3204643a884d70016475ca6091b8823b011408c811d20d1046613886b5023202b414c89cd0eae147ca7091d2823b4f64016c75723a5) (ReplayFast.packedGroup 6 0x47147f88021005246349aa83771381008603491cd000a46ac00984dd1fe213648e284cf2372290c8eb802d22ca0ddc010402d80fa467400984cb000a46ac03491cd09b2471426791b900a213747f8806f005246349aa814722f251e4871889510ce4c14aa4808a805301a48e680052356004c26e8ff109b247142678121237100863a8918c802700148d58069239a00b47f880310052463402f91c5002620a49a48d8b209e539428f91d320d20af4392401380d20014016802100be143c8e291ab1fe200c400991cd0a46425403a802f00b245e437e8042805f01a40108005005a017c2878ff1005e46748d591cd1852446c2f980310026471429190950122624c0e481d120d223846ed402f80d20084002802d00be143c8e291ab1fe200c400991cd007a36a403480050052463401791ab002654a48e6405f800a46ac0098069239a1acc02f91b90dba4cec0168ff100be46e402d8013000a46ac0188065011e01a48e680211be6362a032c069239a017c8dc86dd000a46ac00993d080bf13bc0104029805245e403491cd0ea2475c37b812523a61c3c02f82fb0e81017e03491cd00421d6c8e284ef23721b748ef867f024a0c2400291ab005a3fc401880131d3e425440f8829104e4d249e085693146362cb77851f0ca216cc2d6957901720522021c057099217cc88d402980d247343ad91c5004200a427791b8805300b47f8805900d2473436f8005235600c40098e9f00522424486988f0da64c149e0882f2236467470496ef011e078c0ef9094805301a48e68013005100b6016918d00d247343ad91c50a120082016c021005a010c8eb802109ee46e42b1944b2129010e03491cd00421d3c01640138026474c02f80431fe1017e032917900d2473474e8ea104fa09fc13b918d233a017c8b240438026474c01080431bf6475a032c069239a09ac12f82651fe24594622918c808701a48e68043231a01948bc826b04be3fc4622916480cb010c8c68069239a3a74750806500be541c8b282771fe1010e03491cd1d3a3a8413e826504e209ec7f8917922ca46740218a0704a9004e03491cd000a46ac009918d04fa0994138827b1fe245e48b2919d00ce41a4494874d212a42848eb4067804201a48e68e9d1d420afc12a91d700ce46e427980ae80cf00842b0802d8a124712009c02100d24734016917904d6097c1348ff122ca467402181eb09ee14244828012805b01a48e6802d22ca09dc6f78ff0805b01a48e6802d28f637aa032c069239a46746fb8dfc805b01a48e68e9d1d420054005807300da01ec84a8ff1237209fc8ce9559005a0aac075402daab208cc11b836b0d1e1a449b3825105221ae2010c02d1fe200847508e9d00d2473413e918d04fe4674135917904ee459402f91d30e92477c8eb812905e258f40059847073e0e8caac955480bf1b3c15b9687046a0034005837306d652a49b3869905221ae4127402180be00848dc8005235600b47f8803100d24734486882f00ce01948e2406780ce41a403491cd000a46ac0168ff10062242c9a48d8b0a3e01ac8c681450b5501ae486882f12124c1401091b9000a46ac0168ff1006201a48e6881f212a56e4a1291d70dfa0ef48bc406780d2473400291ab005a3fc4018890b2692362c28f890d105e00848dc94e5293e471484a94250dfa45e402c9541011d008600291ab005a3fc40188069239a016cc26890b121a4d244178d8b011e147c08a906d0041019629190952b72043202fc005235601a48e686b3281e1c148dc805180d2473436f80b0807b016402b9179268e446a017c06900a24732016c02d22f201b4a4390e3007a00bc8dc8069239a00148d5984d12164d24712811c807b00bc8dc8069239a00f48b2827104ea017c8c6403d805e46e4016917900da01a48e68043007a01948c6403da3fa010c483803c805f02c4016c069239a00b48b2802f04ca463462291d300ce46e41bb80ae80cf01a48e6802f04ca4634134805fa33a5134a63803d828e0462017c02d22ca00148d58069239a00bc8e98c45231a00f484a86b31c124c144848aa0807b00bc8e9802d22ca31148c6803d238a04f42d7867f23bd00f6034868c805f00b48b2804300d2473400291ab0eae1d548c691c506ee051c6c2886923722b1c0529095005e4d241bc9069056a5c04be39495046500be43a80fd1c5900b603491cd04be00b44858028805b00148d5803d00d2473412f934926e2362c458851f052600b439291d2805b01a48e6825f000a46ac01e937111624d2438c8d8a805300148d586b3154100862d591c48027471417f91b8800b001401080290026140c7f84013800a004c010d3d52399004e01691c5002645e40108116805b13ec0144013805213ec014806b0946004c002802d1ba64592016d1c500d600b441393050abe0b444149371002609ac03f805f005e22c4033918d05261d548ef91d308ea154c0a5834080d700b4417890d04d600a4265800513ce476c3588aa0805b00a4265807f005a459434484fb238a019c542402d802600e4002401384d600a42658005233a00b425f918d22ca0864049806b20d20ad41d2823b23b61ac4435911b0026048c2a481452b2e38740774123a12a47142b184e92371024e36f802909960014413882f260a2434a96951f2236476c0ac89e704764b842eb406b80b2)) (q (ReplayFast.packedGroup 6 0x122424387e111390be617c8a4e8753183453e43a389121214243856f2da6179217fc489090a0bfa1cfc72f0add09f6301861704fa296a1cac7e1052d0e3e19c92e886ef194429b873f0b950dce22482be84fb1214243858304f90dae28b8064852f1224242829684cb099454b42f98c360be2132c26514c50cee0d68ee5032f065c2f342658b06099217cc60305f10996242848704c90c9626093650d1e002c256430781f60a5217fc1eb2b3d0be64c4824115050bb647485ca848309040cb980085bf0c6c97242cd9baa12aa15fc10305290af60b1816d1d86289214dc34d07b2395214bc1eb11be179a14ac485090e4d7c106426584ca5c8213ed65504cb1cbc468425988a25a7a12ac1a10e5e5082122c74d1205090e12088e710ca07ac1fb8d7e8483122424281a10bcd08ee04183d103b1089e21593e284430ea41788806843f04ac588421da5164114133923a8437086c95384d1256d086e26e84d72535086605f899c83d7121c244883283c746448cb84cf2325042e03a938a82130424085409584b602520efc5472f75076e210981c838b0c9c4b741c3a03e099c91241bd9b2233320d4c435040506964f791d8831f202c39341859012123209cc139030a2c740b88b6e830b05a40b68bc482732ea45aa816b199500460088da68253004446a4125802223ba091c0110f59033e00880ce82430044551411d80221df208dc0110d050466008895e822f0044bab410d802227aa07ec011142103a600888f08163004441d40af80221dfa050c01105bd022e00886ae80d70044355406780221a2a032c0110a81009e008802680c7018ca2b401193ba004419d40518b42054a011d6b1003f007c91b825d2085007e13b825f201100662198d5c80230194352869f0d2e086c10c8019066e0ce43a0801f0022277404e80a10e421c2405783d50e96168448e915c8023007c352869f00ca006419b874106721a5c0a3813b0e42008c00889dc80474b1c96885652185004600c801f0436086400883fd08d6113c51a8471076603a48b3401180ca051c008801f00320ce41ea81410d2e1a94390855b0c86008c10d8219265211bc8cf916704b645ea008c06500320ce434b86a50e4205040a383d50ab2007c008865d095e141405840238d2e1a9439086330045007e352806500320ce434b847508e611b4035872113ba01440a38141003e008c994401f8d2e1a94390821b0c86007c0334051843608643ea8ff480471914046801f8ab60f5200cca4d00a2261c0288019003e2a3421f8309004626cc0f7843f01fa4bd4452846525a610740458a3481fb10fc10d821f27524eacc00820b141a28d4540819908b23d3a075c5870e66040c2b9979a81274eac97b92d280a303ac5468065061210fc01189b301fa2afc23288ad11a637a453892db1b66192c53d40238c9e108c18493a4803f063c404865b03de19943f380650022008c3408145113652742e7893880330064397801f149a0064bb98051143a10cc3f291d880a31104032830925ca2a346ef871700a22afa00fc0190e5e5dcc8ec8a4d031e204200cc019003e024c4f140fd8f760142075ca1d2d52063a049c065043608646018147013e3dec2c18a66803f294cbb9898d061210fc00f8a1327523e1497a83f12b5d007e21f806506120cd44f18a0107a610846c68965033e024a00cca532ee60194184869f0d2e086c00f8a13066a278c3848a01087e108400c87d501d626341e987c31b1a25940cc819f01ea4cac51d40eb88420194184821b0432027c3ef80eb077e0f9c1f084611b5628ec452822325ea4b5c8f683992431006634b869f00ca007c509870913c65dcc529821b0032008c08687bd0fae239451d83c701fa48ac948809f073206f489a410daee6476200fca532ee6019434f869705a21ccc19e89e30e12007c07e8147027613e408692bb2592158c862410d8d2e1a7c384977313c6294c19e801f13a503f610d821901421f5c900902b04ba48aa00fc065043e08641df83cd07a628a44c684310702027c07e8a130032007c08989d08217260482e4051843a086406d80508213286c4c0852c81fb086c10c87cd0f923fd2058c21b043202c2075c21904361f0c04e40b1a2ce473c12f917a815f086c10c923f242a097482440a184360864920921704ba412a04ec9a91eae47b41359210812728ec07a83068123112c22d408b8fce115c994406b8c6218cc994406592b60c240328a4d00d626cc1ee81c280d70194526808b0fce01ac22c895b0612004410e8019003e07bc50a93291446107421a8091151a16740508a3508760f04c0d84608123022c3f3806b08b2087400f80190022285450e406b80ca022c3f3895b061201ac5068109149901ae0328341141a022c3f38a4d043e063c96f81ef00d65112045ca950222256a032c95b00ca044454a406592b61a9434f86970d52114c045842d066628347a980648117256c18486a50d2e006400f872113f6028451a844502160864a9b80fb12fd01f62f6864680d71ccc04e406988b22012033ca311dbe096c791406581f2378c6f2932880bf4f842324051886a0b32021d097023641aa01ecc1911fa3022017d63d2d4a1ffa016c4412c6a0cb49814029845a28aa010c3ad0756106a009c15700ba0022002c005235601a48e680130996133c26c84dd2372) (q (ReplayFast.packedGroup 6 0x216cb20446d84fe5c321eac2ab0566106a172cb0f062a0b941988329063a349463d83d519610b96587846d161e0c545be80fb0b16185c54c8d331a0a0214b144241926a4c9ca8d42078482081c3c5886125ea123444588a50e560b92120c43f0792067c103886110be4bd44458893114a0902258cd5f107912b60548ff480ff067c0f2401380fe004a108c07f0421002603f8008893b01fc475448980fe206a243c07f102d1216a6281be8213042450d448382d205ac66c4133810a04ca239d59d27365272172d30d05c911c63278bd4862b2c3c18a847116f6348c095843f19ba3e8c37d4471862a2c3c6e58d2488b736c468243159aa20c542388355161e11cc2178b7d18f61674619845b107a4bd49d597811a0911ce1aa844288e32c3c236c1111aa511ae97687ef0f164bd49a6819907720924a2d835301c5116eb6c8ebf01724d0c6a0444b97aa354c327859d1af5110e5ea96cf18f50d5640595f6862b0c5458742b188a6202cb3c4195a64a0b140ca835505610c565be8cb10b3a30cc07c844901060c546cb443d8f1615547d989c8880b202cb0f43fb8e6e15ecb0543f38e66040c9d4935d1b410f761f3945c87ab203cafb43bd884254121d9c31b087a4e9a075c31b01d5017e18d805e875313c46f443a388a6203413e8ca8861b10fc18697d327510e763b89154872b23d46f443778f16155219dc33305ff0f949f842f990ba24ec3f7934d0f1606642aa429f901e58420eac7a3000901fe03f82f90c9e0e541bb867107ee23d447b91e325ea21540cc829f149e07544c481a11c924eac5418a25146e1ed42aa41d58c2a075214fc07f05f2193c1bb81d507e619c447b885503ee0fdc8f182ff039a18544c441d580fe0be43278671120222bc0ea829f14de27f214fc07f05f2193c1bb83f30ce223dc42a81f702c629f414f8a2511b2122424185c90eea075417f91f3131210c46c189df078e28da0eac07f05f2193c1bb867111ee21541f98a7d11b2122424185c90eea0a7c51281f702c60e545278c0d146e0cec0ea4395952e0be403f864f0912121cb6f93c286e71e1c60643078672587a14fc2f900fe5ce40b8885711b60a7a15fc7a70f3a019215ec423035a363214bd4010ab50a5639984492d2505f621a812981b60812091c123025230fc22c84f481c70344071802680ff05f403f8a8284cb161c0c0d8152ca901fe0c0826500fe0be4226829514e659a4183895c852b01fc17c87e10529099614b807f05f21f840c08a4f1312099453982958c9a0dda132c7ed052a29f42fe8264852b198415e8294853f120c244864b0b950a5e03f82f90fc205f4541860114fa192c1bb4295890612241ca407f82fa2a5c03f81d595062004527407f950610fc03f8a8f0b0e19d415f88f5141e233c84f872b090a121c2b74181830211340c0807f13621214243872f120624fc41185870add06060be89af1372060440089a6830326e421f807f1362121424396c90b0e25141b98675052a267c47a890101ea116446788af0ade29bc3958795133105f64da81d5073a05f403f8483091225745398a8f0b26193414b81630302526453e429780fe2a3c32685930906121c14b866f11ee232429b80c113fa10d40fe429780fe2a3c32685930906121c05c829682fb07540be81811b1e4d5cb5685db067628dc1f082ed03da04d414f42ed836206d408d429f93fa28940a194f100c2088c4ef417d873a075417c83a90906121414f89fd086a036c0fe8a7d02c605f41d182ec8753192c3268a6c853f0e7417c8db70912121c44e83a90906121473e8e831b5a565c2748e692f760a7c74843a98906121406a83a39cfa3a0c27484aa873b075403f8661073a36cc06e930f0406323c1ff83fd151e058c2ed8483090a29f41768e7d1d060cec274841703d260ac51b439d83aa0e7410082f912ba293c21f83078b120c1a1cec2f914fa0e744ae433b8912121419d439d8c960e741fb839f971a3e7c47a439d8c961224243883313790bb62418489090e192c17643958c96172c46c93c283ab07544c4438d885e5e021bbc489090e47920eac1a103a90bfe24484870ce20bfc47a83f311390bfe24484872ada0fdc8f242978cda370429b4241871a0e720eac4850912179c473885110ca090410583f7052e19244da820b089210e410480fb149e542c0b181d5077e268c507833712b90be603f8a8e848701bcbfd93c883d70f6cab5407f85f2180c1ee807f048607ac54389af1952114c13e41eb848601fc1ee83d505f20ea430b8485090e07ac53489b90cb64d04a85842f0172058c17f8a771aba258407d8ebb15b228f40d095cd131d0bfe2418489090e0dda0f5c3d503d60be213ec7c72cd5090e12186031505090e03f8a970752194c17c848309121214654878b0bca237c46c82431312172cb4b8171144907ae24083a3195101fe13e87e107520e7c32981eb10ba0ecc42983dd05f2185c2268d7f00fe25ec7729739145a59b450c407f873e113413e87e10752194c0f5885d1afe0ecc46b88c303ea0f5417c848309121214270839505fe172c03f8199035a1e2c0b183bd07d207b21cfc3d5090a121c1fd88e310460e7a1fdc27d07ba0be424484850bca1e3c4da966f146d0f7640782f887ab185c2c18a62877b0be41d4896712ea05c42aa897087471cac3c583a28767) (ReplayFast.packedGroup 6 0x3b3416380d305e2009c02980051d0e470c8b887670dce1e44493892d26e221f4115809521b60db48ca46bb8f461fb41ac82930bb61a5c00291c323461d9c59f8867124a1e4436d87d523791abec1f89408d5713c496d46a98d52064c57f46a98c0e1674335810f2b89064e0c9860707251a263a491ce8327064c2e7c66b10210dd61a687ab08aa0f6c0db956b07065c649d741938fce064c01d8459262616f484f80b10c1210c42ff87d906ea5174a33871d26b2173a2d4c587159d064e3038193072719ac2c397768327181c01d86090b7a038434497e9086219ac3ec88110cce043c2c385af1d0e465484688810792064c1a68dbf08ae2a6ca33946b0a850dd61ac85db0cd617fc30385a90b622c0c34b87bf0f961f643ea91c3234600148ca91bd0ece1b6c354891912424f04492937306ea1e5c8d783930be6444a354c6bd0eed1a96a1693ae8d3f19ac2d68587238d1a5e25486d113d91a262ff86888d1b1624bbb468b8b7e3cfa344c0e12f826102322d7e925b500ee30380e100765fa43228af915da2ae42c0867311ee2154b9c96e115fa18045534683801220d2322c58701c200ecbf48673120222bc47b88550d06107c4fb83cd0c8a2aca341cab70c8b4b642ff860905b500ee2ff803a8c87193c5e146398c9e192c5de403b8b1200ea319c4cf237500ee33580e10526176c2d791c710221fb43d180050c66147c30487d50f9606448de91c321b61ac436d87670f22249c9a49371007608ac8d1958922b918ce33580e10b5e471c40887a3000a1fb414985db0c121f543e587d9032246f48e1919521b61b6c3b383630f22249c9b8891b0456522c8ae9375234518c66738d4f2e722f6a316cd0f17725ce466045f99022471a2f7c04529c1175e9608749258d16a63358b032c41157e2af85738ae6133c6134573a36213747f2455fa342469426b8fe28a9f1bfc2df45418abe034c01342db85b62aec556816915dd0a2e14582ca89231f9c143849081c318242ff80e083272bcc56f810317b9038607081930a9d06a656083f31591064e970866b0b5a199c3f685db0f46001430385872226471c3e587d50fb2470c8de91950ece1b6c3c88927125a24ac9a4887d118254b48b893550bf246bc0c983750ae6468a070c199035219ac97085ad01c2181c2f9858713421502070c66b25c216b42a787a3000a10d40fe80e10c0e17cc2c3959d2966471c86d8fe7235e468c3e587d909a2470cc2491948a834e6c8d78fe7234619d426888f518d62be20d4c5ff0a9e1e8c3f684350cd6176c30381a90be64b8400285890b52471c8d787cb0faa1b948e191bd0ece1e44493892b269223041ba91a3273656740fe4375899e629c25e96ef21b6014ca438fe68353181c2a787a30fda19ac2ed81a926aa4b8400285890b5245c48e3911307321f543ec8687237a4654496887d2a5906a6303854f0352039cace866b0c0e16a42c487a30a82444c8d191af000a1f2c3ea87d90dca470c8de91950ece133c1ba41a98cce1e8c0d485f88ba322b44698de88a9f153c58985d70a9e4b842f797c30c1211043388901115e17422f7c54f15fd175e2a78b1303de153c97086070bfe15cc2f7866b0b5218b405085d68c5b18245588b0d16162c1c57b84950b1a0f2495187d924e917be335854f25c2181c2ff857315f62be457e84950b1a16a440892a28baf254c57445d38af623f22e8cab10df62bc20d4c62d0351173e2078ed48b7f1c7438d80648abf157c013457f8c962c32236c46d043904c609886748ae710d46e189ec8acf1f2c3ec83828acb1ee43e0838282e7519c0b9436f800e0dba10bd03b042e374494b421b843626aa2b0c68f0f11157e31e94f8836f06dc40a4553883e29d229bc64b0a6d153e0888d2b087e153c32f81a901720cc46ac454f8222153c6954193886a18b42df81a908d203840c9454fa5c25c5cc20454b87822d8a2a0d797238d14de3268d3e8a6358f4b52897c8a5f08fcb9343fb8892040c1fd42c9858a0b2436195e08a5b03ec087908c8a4b005c00581928a47072c879450d8dd60c02285c72f2c051416124932a89ff193cc2044f58f3602c2153c0c10e320a9a279c7332819057e3b7815f0b8113161ed954688871934391435781060f440eb42e58e66368210ccb0f04320cbc6194259a6660d5a10cc21918f62c3c12c8bd5017a0b94bad8d5285cb0b94692821918f62c3c12c8bd5017a110c240872b0b16090607d824085cb2c3c12c8bd504325c1463d42598886086463d82e5161e1314b4c842f1aa65a8c12c8cb0898b349410c8c7b05ca110cb548cdf084a13d426244439aa20864587844309e62c3c1728d5109fe354c1008d490c96123a280c46b268513fe6a88b0f0432110c27ac2e5132a13ce10c8b0f18f61fe4692421985ca186c10c44c5a5ca354a225c42703f108666a88b0f0432131421692e109e611441999617089513ce6a88b0f04324b845ea864f0b3a32c4277c8252869131610c8d51161e167469289d725c22f5210ccd51161e0b946a084ef043232c42648cdf098a2f5405f976310d913166a88b0f05ca35042778219098a32c210cc64d0b3a1a7410c8d53132a2f52277cd510c9a610469244eb8d265362274c5950fd1139e21a893089c30fa49c944c986662522262c333161e4b842ce9600893b122424e44b3971a)))) (q (q (ReplayFast.packedGroup 6 0x23d4467909f0e5603ec6d040098b0e002401d81eb8cd616b40f542f38882607a060c58700120bcc01d8b130c9a030433942f38c9a19ccb2d88f483d71c946cd91be8183164c32688f7119207ac06087191e0907ae47d884101f627845f7419d88aa4f8a0cdc43501b60cd4992871f086a0a1c06d8628819f0a1c17940c5820a041c01340099bd2033c0f5864d060a23d448092f5115e4eac2c880c525ae29bcbcd876918b2066c0ce88f525ea4eac2c888f7119207d408a843501b60cd49928717138e0022062c0cf0b221f9437e40098c9a03fc7288535006e002406240cf9bd2033c21f81eb060a23d448092f5115e4b5c10686fb033203d40ca87ab098a607c3b48bde832b11540f78435050e036c19a81950f29033e0f587e5060a1a546f488f50bfe23dc46488cf0c9a161c6958d1f0fce5abc84f872b1b42181c3ec80f51a2206ec24a85350e32319c19a80ce831310d414380db066a0624179962d264907ae3f2830503d620746f4843f11ea23dc48092f510aa22bc9d592d70df60664390881b0dca29bc5ca46e58f561b94aa3481d9bd22f0c47b88551bce319a372c3bf07b627dc2108b92897b54440a4411d87b604720f5c7e5060a07ac6f487a3000a0c1484f872b2d5e1fb42ed88f511ee240497a8855115e4eac343892b118212f421f92d70df606643908bb5170a2eba25ed2f5275633c42c388cf000a0c142ed866b0a2236842b780f502021b9425e86070faa1f6435b85a70e0646f20f5cde90c9a23d447b890125ea215445793ab103a4b5c39081eb0e462eda40ec8f525ea4eac97681eb2caa33ca0f5c7ab08aa23d447b890125ea4d8442a88af1a5610fc96b86fb03321c840f58bb0903710fc37d8a6f1725205e48088af11ee215447a92f50c9a1a3439092d6900b2e5c1918b888fcb0c1422883370fca4d3c3ec89a28d830cdc14386c08ffb0c8cc1447e99c92379c62747e5860a200434a8bdb0c9a27146f48c8311ee0cec42a8e4919cd1e0e47a88f725ea21549d587828fbf23d447b92f510aa4eac7248cbe8edf0f5c3b746a981721aa23e9c06b0c511f36469888c8f83040cb4d47bb86225a0a3dccde701862212360c42f01b60bcc83d984a893329949a28668860b0c1436084990f5b20046a3430592a60c146f646c18af61b0424c88010c9a1e9e6f68cb885af19343d342d3a3060b5c16947a7969e6084649479db04234323cdcbb730422c92169c0f505a6460a373c6f7283d0b4e16986e68f2f1c645a247918e3231623c4c48b21c91e0e5db8de718b51dfe397873316a11df6c108c948ef3108463946bb839a211213cc0fb04f1039e21a80e6854f0ca415342bd888a0af2110c45904410dee3ac86ba86df0dec1b74227889e089a0c9c41f032513b601d8218848713b412142b188560ac23b7c33327e1048622a81208d534e4c14384510666603c21686a88edb10fc8f1448b8392122a08ec43102391cfe2118bcc8dd3162455546a3b04233c224cc5870dd2126439f8cb9060a1a8a3b4c32d1db91cfe24c86e9192e1a54650449981d61262390c42325b207344fb44998dd2034c32689531a35125e24c849709391ba6374843f0e420c1433988f512024bd4457820b03322d3c6d886fb0e6b324c5c28c8a8e4303ac374c6e9193d1c1610586ff83322e1237ed7b30ce623d497a8b6b275633c2062c83501891ba6bd980d28dcf05448e090a322e11b0632680d38892034a346cde71c92311a048d157074a464201dc5ff00761b042288333050e0244400857f1626207496d427982062baa0e1c1c3249648bc131902c8387070c13c868c8ac315843ee46c18bfe024401d88010afe1b04278c58709e219d236fd69116251b066f68aea8b9f4dd46ee82c681cf3dfc07385ce8a47148c89b463d8c7a0b12354c9510589199e36187828c6718aca20428ba8a60a2a296c6671b7d0a2e145874088db0b2c314871e8123181c048421dac120874134953c843b457c12d917281cb0874236902d04d648ba048c0e500761f649c9852d007617fcbe087d50fb2181c304842d0cd6024423b9613087202a431996950d5118ce2ce97cf0c6516be0e78fbc812314b401d85ff2f821f543ec86070c12200405480910b5d18ceb2694730c6613bcc108bf08b5f19ac2d88b032fba1b02048c5890cd616bc3a189db015247047f3941913de021404846dd86660a1c216962f13351b668de919504d245c2048cb2701222cda360c59d0d811b4e2bb97848d9f1a3c84c46c1af8a13bc5fd46bda4c61aec95e875125851aee3a68757257d1abe0f888708d5316bc3bc45438c9a2dda12cc451085a4e84499825926664cc43cc854284b3114414390712742005c12c468d84c24032319c4ef164d173e16286291ba514b697085cf007657dc296462985961b3c16245cfa5c200ec29687d9272506ee12481bb28e514b633585890b5a14b2182c64d195908aeb2695ab2831064e2138bc281c3193c487403b8bfe00ea04ac633239d00ee01d80952d5e064c070822b2fd237b4580422b8076181c072c66b0d1902560c980e12f82025455c8ae101ca2c04357969081cb064c570803b060a161c21c80d382065e1204ac629007717fc0c98aff0b9e181c01d86a9213e16f40588785045e1e8c3f3845926261fb414384310526176c33585890b5e457435d871d01ca) (q (ReplayFast.packedGroup 6 0x58441ef975483d7068c3c7931a8353218c4a096f481db174400480ed035219344b98a6f18f506a60d480ed054e00240f580ed054e1fb433585ad0b0e471c3ec87d50f961efc8ca91bd238600141e783c90d621d9c36d8793124e246c3bb41eb8c9a25cc6f488f525ea0ea4658819b0e72116c19a87e708ae1e940ca8107100e18ac02640cf884207aa026c287086a036c0678105040a0134357802683d715ec1939842835303b4326800912e61aec5ea411dae9e1d0437b89c881db03b408a86a90c9a164c33788f525ea5d82076c1a901da04741538009103a10cc1c7834d07b62e143908a9a82c3058408d41a9835203b61c5811d01da07ac392864d0ce223dc46488f5119e4bd415387ed0b0e14446da96eb30421bf46338a4b07ee040407f871923ca14d472885b50b6e00dc244892b0f4a474c3c985dd0e5a15ba1c5c009023a03b469281eb871616440f5438b885e0a9c392838b085e114c2c8880b2c224d3c8ea91c72a2e1dc438c814712da2fb21c5c80b2bf103b608e80ed0c9a19c447b88550716379c55e40ed823a193400480ed097a19c447b885511061a346da8ba7172e0fd438c873a897b2efc40b8de881db047400482a70ba619340c48db50ce223dc42a87e917460cdc47a83f73042233c288857b113a12f440587250f4a0f7c9c4849f0e56006ca0882330ade177494a921923a603b4886448389062eac0b68bce8ba719346f488f710aa1fa45ea441986720b5a0d4c2b1054d034e2bd80d2823b04740d4838f8c9a1a8a0d4c1a906aa0a9a16bc42d2c3106a608e80090ba619340c482d6823b0a9c0d4838f0ede2bfc3f3833502390e3e1c780090fbd0e3e0d48419071e19340c48ae8883306a4004838f161d06a6153864d03521a7c20c86c10ce223d497a8aff0df60652360c0091a49106621a84188d3f1a7c32686710d8223da37dc0f52dd51b0642a86c08d3f06a4153842d08330ccc22141a9854e00243c184190d3e06a43ce869e83530efc15384570c9a1bec0d483d103122b7237dc33913451a7e37d879a8833193420c869f0ce223dc42a87b903125b845cf469f854e11e4405869e88330a9c00484188f0700243c187df8f3a1e6a3dcc18919091e763268189193d1e6e1d48c9a8f070a9c335847910160f7c2d6858725051bee23c8b0e8d833324b708bc288332c3c6f4864d11ee215420c8479885a0ce4221c80b08f110665df8e4919890dbe146819c854f0a9c1b78009022a08642c9864d1b710dbe20c82a70012110c326843f1b6a0dba221c44308320a9c32680090df61b044b98c7d0f0622b44698dd914ca352a3c1c43f1eee0c7c61a46c180120a9c20c864d12e6338421f86c08df719344b98b0f01b610fc3608ce11e26352c5328901115e1da461a46c18ba21bea221c009054e106432689730d762f5a20cc443054d0fe620f831f04465c7c1fc8366854f0a9c3608d2a854f106400486c104321e0c589864d0b2619bc47b88831b6a0fd41f682a71905075e0d081d68f07002410c864d1626164c3cd833b0012086433888fb10821e0c07d89e08f3730ec041864d0ce223e442781a103ae0f44673478383122ff21e5c1a3079517a63c785e88efb15544e48721803601dca0496fc8d8310642c886a90c9a1c82354c0090431106635486951a56002420c864d0f39106621786c11aa6193420c42a586460a9239dcb97084a2e2440286868e4319b447a88f725da233c3f085110e5e1fbc2b785dd10651aa600486950e4234ac39d864d0ce223dc42a8db503121e6c3c187df07da1df435481f88e77193433888f710aa06245ed864d138a39246738cb90ede320a390c64d1a4e2f5c6f489c511ea23dc63e92f510aa0ce49d58e491a0e4ba467045d38c9a34140cf85d28d830cdcb0940998132053220cc18919710dc62268db486df60846834189889236d2004c18900122dda182c0a1083204720c4c0090e42062401d87790b0e0c1467e83c930365cd2182c305031200ec390873b00120dba0c4c721001206243bc843f0bfe5c5c3dc436f846217fc21f97170ef2335c1e7956c84631eac22a81ef08660f6c090834d0b7a13140dd879900ca06e407496c10462009c1c0828d06dd0626182873b0312427c39c819a83130c1439d87210d8200243358811031233f4049832d1859062614380db086a0cd4165819b0e1e1a64067800703de11543d5931708364cd40c483710d721f7430394f48fcb5eccc108ce88f73161c9d3832718e51eb6b6896e08e771c840048bcd0d77108c327843f0ce255b435d91e28e431b040048d188797020c1e581d68d831b0440080091a8d1b0636081112f8637b2360c0090f5a0c14004873b08a20cdc4d183e50d8210bc390473baf8a37b2390cc7319ae30b4111832307391b9619197a48d0f088c15140c18e320c9c06044bd98b227145da438b956a392456840c188424c7c1fa87b8801300241c5859101810e2e00486e51002161c1c5864d0ce624044578b6b14de2d121c5c0090dca0c142c38801066a427c39c819b0f4600141c5873b050e193433988f710aa11645b5979b01ea0bf425e80b92fc62c8a1c5c64d0ce623dc42a88f525ea1fb42ed838b0d0e2dac496979b25ae212c02e81af02ae25ac59146e580121a545c040c1807619ac2d687250f2e46fa004c0c10c9a0c1400485930ce6) (ReplayFast.packedGroup 6 0x453200fce8f08a61f9c00f818d004608d4119868f0d2200343a0829107421c9a0c6c7e729561ae4393871527d5007e74787e72a2e007cb58823504661a4c348800d001e25620b0cbeb18561ac45fc406d81860c0c0b0806d066a1c94bc9826e80db01b40b08f6f01860c0c0e481410fce0cf461b80db0572035c15681fb270e1bc400b807704a206342e287d70d7218ecb3941fb96621f5c4b6416181860c0c0e4806d02821f9c23183350e4a5e4ca0a8e8f186e300c8cc83eb066a04dc3f382e905e2092411095c90c6a10dc0fd816088c7030c0e48141067a0ae415682b5186e300c76494190d720faa16cc13b028e018215dd285205209ac914406d80da030c181833508c6338c346841f05b101b6bc9806d0576030c8cc83038f821de460c42bbaf2601b43ec91d480f301e40df42af801a002cb8e408d801a5cea036c06d0e4a0cd406186cf03920fac046945306d1023639286cf00da0cd406181c907d61db43eb87e705760abc38b8c37011a1ae415b83bf0c56080c60181471ef60c0c2be44638f46345a16cc463196901b63928335056e030c36781c9186e1f0403694f50d861c7c38787d527120b641288d030382449489a911f04ba3f3c09d84f90fa515f62be8d168fa741fc2b6913080db1c94367806d186d1f061e883d3198d01b619a82b70f82094c03694188f830adc10e415982b24f7a39dd6951e3e052a18bc73b193a0c5c60c47bbab2e04223dcc00b03190c0e21f87a307e62e841818c888f473354655841f08c50c0e32a83028f3b1a3c99887b28f370ce490147979f7207b23bcc3cf18091dbea0a94f102911b0665b8d0b047e30e2350d163291e457a310c6210bcd1a361f98c9c8bbb0e94b3a855c8ba7027c2d0814a8b8f160c6b5453981ea083497a88a5303d14d60818733041e59c4a064463a7c227da207c40f06a2364a061c0c31a890fe619a82871acd030e69480c308c61fb440883f9066a30dc196918e88c7030c22086c119690fe63f688112f290fbe9fe83ef08825eb2152c4230d19056e398831b24e5030e69480bf01863554152815b066a1f9c61b832d1ce24c5c1f08ce3079a45f20adc15b08c62f620adc4351b7a066c2e980db0d42056c0fe436988ae5e0a152c3f31969030e39297931afa030c63f41db8ef6054a061c43f017e5e4c3bc80c30bba0a94453876f03b50a964648bd919c65a2498785110afa02e4324853883ff025c01340c386b247840ed88a7110622444648c3706d20a941fc80b90186058c5ec946f03fe353432485c70afa14d23bcc0bf0bba1de23c1c34d16411de61f097930e4a1de42be8c37079a49fc3bdc61d0b4d1de65ec8ce32d120bb45c24777989a1ac4644418382ee060c013476da8a64e22231c76d08c61dbe68483c7186d118e19a843f0846118c4e188a5114e02e497a8855301e08344b580f502c6338cb2b83dd0ef51db6bb7843f0846118c45288a725ea2154b9c8d4d1a1217fcbbc43538f4a116419a82871bae0edc05883ff06a61f4a2eec5dd18fd1cee196831b17f11cde398831d19f11cb60d68b18845b08b4013472186360c4459e46c18e6214442be86c08dfb0a1437dc7370f8115e628885791b751b760e0912e8d83040cb0146b18afa1eea357cb15079a2c5a354c6a9078e4dba354cb2b079a2d4a0d4c1a91dc91a7e200828d1ec503be07784c0823710cc76181790236080a346d739079a52922f4d3a127f243c436e45dd8caa1c642f445218e86424a258c6552fc50d761938331153d0c069b1942515a903be54886f526aa0c0205fcb7f06ba203c05f8b8116ee03bcbd58ab081df14845bb8daf0bb902fe5bb868d15620e8c59180bf096203bc392879720c912c65bb868d15620e8c5918a27169e03e405f84b11ac51a36a418b230caa28bc5a287970bd3379c0618859119a3622290cb770e4a1e5c8ea435d86ba2dfc54c8b770bba2d8c40496af16fa070429045dd87e62d3a2e9c1ef086a12422dbc8092d5d16d63d1818486bb2e041ae8b7f07ae2dacb1983bd16890f5e0888ab087970cb4232438d96fa2e04ab18b6286bb2e045b58b23062b108c1958b3483475c0c1e5412986ae5c0cbb040ed8cd60024094831501da0e342d48cfd034607043f2911d07921f64887412987ae0e3407680090b5216d42198d410fca10fc67e83c930421f441ae86490ef2058c09445b58b6a5f142d4838d01da19c447a92f530021f922d4c3d705620952244c1c112ed0f5e1c68009038209540768d4119ae06841eb883f0fc90f5e405911c871b0f5c1c6848904aa03b40048dd9170a5c5c0cc85d30eda34521ebc255071a122421981ef1ff604761eb880b0f4a110c9c494d10e2a047225dc5a911590e36244825501da00241c68d41097600240768255091235041c685d289775ecc41f8cd6897305a40b58cd2893b12e425d849c89135f1400480ed091216dc2e9c67111ea4bd4c008d188b6f345435d8bca89135f1400480ed1a8216dc5e683d7085619c447b885501da0624656876f2d1612222dbd7c501da19c447b88550b6e392466b45b781da2f3212ac0ed04aa351a2bdc4470f1e15ec31087f084ab03b400482551a8116d607680091a8115ee71f81a30bd112f649e88212635122663996bb1615116e1e7841f08bd0fd602a93d6871f10bcafc438b88565842153c4530f4a))) (q (ReplayFast.packedGroup 6 0x5f9c5da859708dd1c56be08dec86eb10ac3c285ff06e91c3e58d89ff16d90a7621f864b14ca36d4480829d18a91a363468ceb050633ca346c19f27564bd447a8a650d1a3482386d80125ee29ba346c68d2841103e076800916f9068e0d193aa8133168404c40cd851a041428c80cd016d0a3e083840e8497581c05341b997aa3b945da4119869a10ac3be40bb869a0cdc228842b13921554125824903720a3c08c80ba8bb34b5439e45bba486404c13f925a87030d340ce8007070105ee32e85bb02f617646fc85d507091ba6b9788f6872718441c946e38f020a3a36dc79901d10e9e3e7838486d70e9c1b546cbafb2429a2d7c1cd0b5d1a363978d208d1743940e88ff28d07452c94181cd220907de214864f03ed18d62c886e88a9b05442a681488c570cd414384311f2907f607e81fc8c031a4c34787b68bbb193c59145d18cea1674558402188561f9c010457d8b3a2bda1bbd1e303322df46a998210fe20ddc682456b8f963932298d669043114b632786aa85df353c1778bda8a475f0433888f710aa60846808c590cd22ed227cc09b03fd12f65a286bb173912960a7961d02a5126627882d8892f319c5b58d1f09322f0a1f5c7310eb90c4e0b18bf685b3014c64540f79c7e1e3c0d684bc80a3027c028405380a603dc16c89ff19710b665d1930f0c921e9a07bc2b101ed04762ce84a480432e14ba68a9b023a18ec01041a7869a10cc0bf968905da1e5a07bc0f7034e327c02983131b7a0b645d1431380a636f45d1864f087e182465891e3033206b439a41ab8d0625320d3c1a71746327c0e28c42834f014ca4a8cad0ba20c4a07bc0530c2a03dc64f84f915d103de1f584ed0862014c0bf8f7f1416327c5748caf08c632b421f85b30b2619bc8f388f511ee06640d681a703564bd497688d919261cd41068d83197203dc3ba87e10fde58ec2e4889d0dc21e34386849687d7014c30a83ea89f313fc5d143eb995e0fac62144f38c1208621f5c64b193e2ba421f842111310c0e2d981a10c96161c33791e711ea23dc1fb92f511ba20cc18196ea8507192c6f640539916014c5a782b1050632e44ff8ba2850716a4b3483e519722ba41f588f505050fae97a93ab1926113c3a343418bc215aa029cb4f00a6327c35d8ba2821b17fc10c405381da014c0868d7908c619c448088af193e1da45fd4313993e29bc621410d8cd64b8418983412d65014e07680531af2118cc10867111ea4bd464f89d50e69014e076866125c2387439483130682118c0868053231e1fb4338982112021f543e587bf115e46148c580050db61d9c3c9892d10fa091c8b48077170a0fac64644a5835a23f2237d6c72755118e3258cae88c31084193864b282510de1938b3887d729bc61e43a78a4607440e790cc8743258ca78900286d73f6481681cd1f950d6ea9d8b30860715a452842ef8cd2320a174cb1312f20a9216cc64f0e4632e215ed7c125b50aee34580648573193c5d742ad8bc646ea152cbdb19065b5c58942918c9e367a141ccd114ca329c3088cae808f33dc3088d0080835044023804102910a06365893684df10fc52b4161af42323c6ae817507fe57f40b0422b8892586a110c42f0ee107ee21f82a480db50542ee401f803e0ce4036801f066e32d20ead15d2cea29fa07fd4530d1e24da036cc1d18fd007e00f8d28805b06c4bb3401f99c6007c1e68c36803f107c184843f08c2229497a801f066a4ea465a401f883e30dc0168c7f003e10fc184841f08c2229444380ff03aa32d461b8223114e224497a81fb16fe20fc049820b1aa234240cc87b50a5a0bc40368d5c83f7116400f97a11aba323c1ff816302ea0d9c1a38d090f4a0f8417583b5004e0bbcb8441d598fe0c24080c10309e503fe20f8c37005a0c245ec841f087e118445388552e72353407f8b7f107e17fc6a840ff861207ec20f843f08c231fc61b88a710aa5ce46a680ff0c2634d207fc965020203fc20f843f08c2229497a820b0446229c42a97391a9a22ac489887f15161c0c2c1828305021d8c04086e303aa091c30088751aa2069c24341d58446107c21f8461115621fc14082bd073207546a841fb861a31fa0c6c6611c3d058601381052e11030e2ac9385094a0daa00fcc3702c2007c19c8c7e803f058400f833518fd007e00f80c3060635546948745196900b60168d5482c3007c14987252f26063419b816119c60cdc14997930e4a088c90a81fb08ea0f4405f82210f92484c1ad84251aaa228465a42218442182416c4161846a501cbb5816083f7485423a91fe831b0a4cbc98725018620440e48303251e0fac0c692150446338a0c6d5db2baa53c488492cd2092072c135914f074e48fa0b0d5d529e2574c965904704d648f2036c3ff2a25007e0368339066e058400f94f10276051c0fd818c803f01b419c822b2baa007c3929793066e47a43788251283e202c153422b80da202c1154269857609bc134827f201109be91b826720850886110826f04e609d4821426fa05209dc942422b803e01b419c97930e4a0cdc0b081fb044208d434786910e821c9c3d2822a844347fc905827f1ff9007e3ed801e831b2004030401f80da0ce419b847503f6058423797930e4a007ca78813b028e01849d68531031907ee0b081fb044631fa0fdc77719a906361f488010382340c030912704be) (q (ReplayFast.packedGroup 6 0x86401f8345014a23d497a8ee51a560b9c67840a594ca19cc2ce8afc807f0f9c0bf984b292a5c04bfa87832c8600fc30e80a484630f640d3418b8c9631da098c18b02625f040108adb2cce319c1188723190508c60c5802102622b6cb338c67087e5f04010867123c623d40cc92f5170a3164772860918f5071e54987e10429062ebe08671120222bc098802103162af4b338a6f1785062ebe08671120222bc47a92f50262062c5378aff1bda2c4c228802107c610ac0db880b2c2e2c3c7728047069a2a6cafe947b2711062e3388901115e0084b33818b14de347a0c5c6710042599c48088af031629bc099418b8ce2240445780210c1229bc01096670ce223d446e92f51a4a16cc7728cf1170a06642f391e305520fdc2b491e482f737b45ed41339bda34aa098c17b173a05ecbe0867111ea008408a83e709fe04c40db821902660d340c5845528b631a20c5c34d08a2516c64141338ce223d497a8ee518b601fe3f0807e826313fc0bd97c118ce19c447a92f5022a13fc09982191dca1164010842b2c2e0c242c480fb055204c40cc8b8517c218740438c5282f7071cbe08671120222bc0c596cf11ee215447a92f5004204541f3817b04322f0c7728451176a0d34a2d82a4838f1164be08671120222bc0c596cf11ea4bd408a81b704322f0c772842b1016585c5da970b153506de304802082670084400829b026505eeb6797c1004205ec3d581b682f712cc5da41338966314208ecf6b15ed041e1a695fd01fa060a074c1c701d201dc1ad40fd83e60dba074d4192c9a01dc0e388b9001e550a073cd011c7e353a067c64b14ca16cca53404795ee15f4b668c58804300841ac849901d20cd4182802106b2126407480bb008e03942a185870ce623d497a8009023a2df2023c0bb008e00241c640478cd604cc408802106b21264074833508620a1c06f80cd059618a438d817b1dc219847bf804701ce281407e81070c3e16f415f80cf0b7d05ee0108359093203a419a866b0266204405d918f02f602ec387417b865a2cd2099c02106b20cec24c40e980420d6424c866b067603a405083050c763a8c4088a9b05e20da2074c02109da02ec07486350a8619cc47a92f5023b3b945b140e986b21264010833b09da02ec97085dd01d22d7c08e8aa681d32ac427f8b22817700841ac849901da02ec072803b0fce10c4074834d262e3a8c5c28a9b2412159a074c3590932008407680bb01ca4b8407440e58fce11649898431066a037c072980f092103a61ac849900420cec276803b0382068488e87d9221e03a435d83d3172103a63219821055203ec57940e588620a1c19a80df019a18ac1658629051e009a05dc02106b2126419d866b102253dc33583590932008419d88110176176c24440bb804213b405d80e51c3a03a42ff847081cb02ec01080ed06b2126419a8431050e037c165871b058a18a4066866b0676204409986611efe039c023837d01c904cebe080e98d7660845da40bb80420d6424c833b01d2387405d40e980420d6424c833b0d19039607e861f020e16f415f82bb019f1f74126850c8177190c3514099ac761fc4b5e975f23c501fe33888f525ea1134b1d87f1267e0d049a64047819a519406e80fd020e0262012c64b16f10086012802101da150c5a28b6b019e2dda010c025081e0d6424c845101da2ddc0108394804b011c0128e1d00fe2d145b5846116f101fe05d8025008e51940bc8e1d288e10cc0f7807f06b212643358455069a0f6c3cc80e907020a34013824928162a6c2fa81991c4620443c587c301ca508c61d407f80fe6084678829d1a0102ee1ac8499004a011c70e823100fe60846788da318b101fe32597d518ee01fc6804047804a011c05d85312cd20d6424c8451004223d42e8402187ca4bd47728b63069a0084a2d8b808177011c40085ff16f20a0c5c04047804a02ec298966902f6170c7898dd90c2202e4174867511ea23ec97a88412756011c62c8af7065204ca174c59d0b2e2c1a0bdc1a105d2192c2bf859d0cea23d497a93ab269a05ec0108d4e85d306841ac849908a210cc0f783710ce2608447a88dd02f60d3401087991a9e03a498d843d181905ee1818d0081770094b348359093220042ff82310176192c2bf81198222353a05dd8211bda3432012c02501762dac59181c51689009601280bb023205ec5e18bd50e1a2e720bdc0bb0c9e1aec24b8d2b0f0e608467883db15362e1403b817b037d046622682e902322f0c3868bd48233193c35d83711a4900960128119097a5ee435d843f0fa229bc5ed8bb5114a321c5c24119817617fc24b402581760d6424c844d13fe2f0c5ce97b90fa229bc5da88a508aa0d3401240bb856202ec5c085dd1bd902ee05d811919061134174cc7b173a193c6da411982320ba45ed864f0ce2608447b8d0d10aa0dd41b942e997b660f4177411981760f94174837705f20dcc08c885502c61e2c0fb942303422f521bbc3770c9e11c42bd8bb486ef11346da837686eb058c0fb42e9889a0d6424c97c11b6a086419b852305ce36da05dc0bb190617fc38a40bb8b7a0d6424c85fd0e3e04843d5837500ca1fac05d82e88e3f17fc29145fd8b7a0d6424c845107ca10ac2fe834d02421eac1ba82f928b60194853885511ea1fac3c38a6501762f44b6b8b0c8bfb1c542fe8ded0c9e) (ReplayFast.packedGroup 6 0x2c34b678bd0807f187430480a5007e011c4ca842f07d2192c01e821914ca23d447d92f525da231c043809101ee3b94b96805d194e34e467b844d269a1fbc3b88c250132178c1118df122b5017602383e9132a192c04880f714ca23d497a8ee511f6210401e866b0b321254217877100ba04844a58101067d04862d89819185904062289343017211acb618c3a80bb33f4609805d268503de53288f525da011c58386df16261254574812116161144280408784322bc46678599180e339c043934d0bc64e5201fc0470c96029407b8425007e20040808abd091e2f6a080c64b02e2033a01fc0f7014a011c10c81011016299447a88f725ea233c42a8ee52e7200fc55e8bc727121cac07d8d748203029410c864b007a299447a88f711f64bd442a88c70c625ce422687f1269a2af45e381310bc62e44043c0870e06138a07bc0a5007a2ebcb678af0819f1ba433840a58c12011c067899501ee19342c8866d11ee220c38c8047019e06d4080851f0e4a00f411080a5170e2fea052c425050a3ad461d8223014904060678047132a00f407b80cf008e06d408082d8836b10bc0b7c3e92d150406224968519cd03de02380cf2cd2350402396692e2e34f40238995008e59a407b894b066e040465640f7808e59a467e80f71a8d033e023803d07d205bc0da844f019e5f040db867111ee21544ff8630836f0fa4be08bdb0c3a11342278bc70b2e1bcc3368ba311ea0cdcb4592f525da0ffc20095d9120603d439595f4836b011c1f481b508a6202cb0f83372a2e5f040db867111ea23dc97a88552e7235247728d00836b5f040da867111ea23dc97688552e72039c6a441b597aa2ed45ed80f717a105be02383e9007a05bc229880b2c3e11ec1ff81c50f4a4e2415383b5036a51ea0e2d7c10c3a32f466f8ccf035a165c47e416f807a2ebc4ff8ce6819f1e9440593892c3e0a9cae681b507fe51ec1da404782de011c633409194ca23dc46c85b3007a033c2e5836306ca0242023c60902de349430a80470e4a05bc0e2871923aa193401e8de911ee347c46c85b3048a18746884245999212542e585c906ca0d8c3ec91ff074a49e20e2c16f008e34620b7c6090c3a071463d81c505060a340238c6f007a506c0b7864d087e16348f1956d03320efc1228c590f4a00141dc85e30bc237c474189d8848b193433988f525da00f4a0d98430e4a10fc335881123aa0914641428d807a313a141c1c5008e31ca104c8c911b236020e2c615008e5c5c6d14047851a319c1468047038a2bfc1488cd10c263442023c609008d017605c96c2808f071414a88f525ea03ec1048199008e23ec420828300ba1984194951b0172115c1f087a52f460eda14ac1c5051a2bfa148d7d517190a0e141828d022234aa141c28d038a2c0430a828315f90a3630a828c8317062cc20428d851a0a4414a803d053a4bd445289f1083e312c2ce939e853b3dac1484295852253a447a4291851a071456d428d8ff2071430a84210afe504c18f8acc83ff1104ab641c583fe319c0ff81c503fe017464781752f42037401e80c50ba63444aed828d1836088c38191670faa457a0ffc05d1aba100420e8c8f02ea5e8406e8db30cc210fc148818b03fe03d4062820d2f0a4bd42bb88a508ca0c240288153012e592c08942919aba100420e8c8f02ea5e8406e8db3087e0a4414a853903ff53e40ff80270aee025c9d3830902910a560758462852300f406680c5004e174c0ff80970aee576c0a483093086192c23f8cdb1a62088c1e6870322ce455c3eb915e83ff53e40ff814a851f332416786151a3d093616c9739193107de95e929d0a6641ca069cd1901a6327a0e2cc1d193d017630a805c8203112418892db0f9a04020b7c3c10f8901760b7805d179200f433888f710aa07140fb8c612e72311a0fbcde703ee344c0b88cc2838b05bc01e805d17922eec5cb8b890b221c6433888fb122623dc42a83230eca1874381862c82df01745e4843f0ce223dc42a816f051e5ce40e28c7682df2f243388901115e00f4126981f05220cb45ef405d80ba18e433888f710aa05bc14681abae72347a0b7c05d1785059e188829480bb0a7421f851f054a193c1488bdd0ce2478c47b805d10aa4b64bf1973902de059c05681c513f206aa152c43f051e192c5cd84bb303d0a7621f851f007a0934327829117ba19c48f188f700ba215496c97e302ae00cc05681c513d206aa14dc85505350a3e21f841f0ce255b448083cd115e0a3a14dc9a508950a3e21f981f17050a3601e8cc8849b5f0401e8da3172507b61f082eb08aa00b401341b7976a2e8c2978b90834f0c9c34241318b122af2090c8f525da38fc57b40e9862214d206acd2b2ac633c2064c6152f81029618882a2807b0d6401e8498808f086447a890125ea22bc7728047087e29bc10680fb15a5011e0908218807f011c5da403d804218540108131007a06dc01f80a50842008498786491ae5029663d8c5900424c3c324843f2f7900fe0bf843303de0d3422a86db1b0500f6335802102620f9c0bf843328da00fcb339689191e18240d380c901aa5c541a78a2b012e07b40cc80e90c3a00f4c1a8c14807f0084098946d007e26543048219014a19c447a92f502433b9467840a588b21f9c1f3817f086607bc1a681211b065b04371403f804204c4a3683e7036e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7478486c7011501b60d1880110160404064966900660464659806d17a9068e2c381010066032408c96690bba202c01e8337168a2c8c4878b79166a579c78d410182320d5408088010432068c2c387fb037300f457841a3807e04a601e8b5a820304040e48119101620040dc84890431040608c83550252068c21781190cd600fc3928101001208c410c867311ea4bd47728b631016110c9c485ad05ea4b1c85d80fb1b3504a60d192e103461984217835903b6200410c8119101600fc5a28ab1166a04a407d8f1b04464e2417a90aa834704641aa81a30232202c40081b904320704148911d0e5a06b4b678b3a834704641aa803e83130a1c19985e88233068c052824d05360b6408c9669057220040c48cde8537068c6598119049a59a42788ba2849b029412682d915e20a564399434849b068c08c824d0076086414a81a12ec2217c97a884f11ea0d5c23f8670852b00ec10c8cb315d22af456681a108923dfc1e88312849b068c4008219049a16743fd424d95b6307457441a3852a2d3c126829b050600ec10c829515621ccc0d1429b852a17743558b4e852b58ac126429183822abc88e424d807e093401f8b4e850759a4064424d983a2d12106c43f1ab1076ea0a95db0409071ebe39570838b197c96e41a38b3a03ec0d196eb10c24bd442088f513c211fc33741a38b3a2d3c5f1862309dd04a62ce8995085e04a41a38ee510ba22440d18b35168a0c841e182232c7e5bc421283670f1602e40b193f72e95068e0d68445034611fc8f3412996c6304c0d081288373114c1ef93890f4a5774b0882f125d505be260960d0d361582099c3f7108503866788d1f0d7e2daa036c33706b22c8c048830317a2197407083df2ce611e431b8b9d172201b43fe40e18342176c5da81b9088a217c41080e10c222f1a074c44501d103ce5ce8baf04462e42076d4ff26ca01d603a814881c3160425a862123cd034e312856e80a700cc02940c9806602440048b7d012200cc5bb80330122040407680c901a6071433988f525ea3b94405838f01c211e45b140ed806602441d48b4e81c32c8c4e28b4481a702440198b6b0066034c010809116b5034e019841f012204040e28673120222bc4fb83cd166903260198091170200cc048869516ed014e5618b34806700fc064864f00260ce421683e908ee10e401980df00a615dc0a780f52d79014e01f8013067210b4202816f07d211dc204803301be0b1416580d32e82014c0908f1f019210e432797850e861bb2069c0c9007e004c19c842d07d211dc204803301be0b2c21c864f0a9a054c07a86d280671874009803f067210b41f48477087219ac0b781210192193c2d385870ce65e140ed88f701ea0a6c16c4013807e00cc0698615002603242c380e101ca03b2070c64f0265034e30a803f00660cd400980c90c9e161c33988f525ea034c01f8d1f059e332418286072f7d034e06480130b0e185401f8033066a193c33988f71192347c68c8d1101c2125407980d3296a3322019c615006505c63558c9e8067161c06480130c9e19cc47a88f725ea215401940ed9a3e03846644033a7520932009c03f038e05c428f820d01ca161c064864f007e03b4bcd89d70ce603d447a88f712024bd442a88af25ae5f8c96c96fb006602b44a683bf106a004c51083cd07821adc519420d81da03240e381710a3e161c327979b13ae19cc47a88f725ea215496b97e325b200cc056894d106a004c9d48a0a82e3161c01f817108b20a1c19a80c90c9e19acbcd867301ea23d447b89012cae4bd442a88af25ae5f8cb7d819901720efc30e85a7029a025c1a9951482e3161c064864f0ce6185447a92f5275223dc42a92d905b205c465741c78506187407680c90a3e071c3278671087e108c32788f511ee240497a8855115e4b5c10697e325b211940568033129a20d4009858114bd071e21f84230c9e5e6c4eb867311ea23dc97a885525ae5f8c96c80ad0066253441a81c700250a0e30e866b0b4e161c2fc42558d5632820edc2d32f09034e2c6939f092a302a064c0c9007e0ce433580d300ce59a406d81da81a700fc06483e9085a0ce420280d308ee10e45ed85870e66040cb0186230d39034e5d1803f09c2032601f80c91c3e0fe4970864901a6032401f80db1c3e192497083f904b2107c33582830b225e6cc2180f506120952141c0eb195905ee3118be281932f0c0bd80c905050a36c0d88ca85070a0c2c3841f07662e8a141c03f0b0e107cbcd98430ce603d41968901115e27dc2a983bf0d6e2ed20bdc283175e19342c8817b0c120a32141cbaf05060962146c43f0ce623d497a820b0dfe06e2141c43f007e0a0c07297c50e7e161c9d3832d17150a0e064872317b5096607582d884ab05244b4814e820f0f640834245800e0f52118c635017d07162c380be836f36f411841b581ae18aa090c42d0f3504660e485a88203150c05f40f785b23222076c293007d02ee0e480ba814b0d6424c405386b2014a04cc1c904a902460e480ec810f0ccc12c405d89f6151201fc615007d011e09e9514807f00fc63b8087007e017402389950c96320c2478ada810f00fc02e8087008e0fa4217968b2cd231cc1fd8c42810f00fc02e8047132a320a02ec03f051a0b3c5ce403f810e00fc023805d132a0462043c03f014a2c3202ec03f014a) (q (ReplayFast.packedGroup 6 0x2c42009c3c31395002601d803d0042004c2648033009a009401f80530012558c06a88bd15ed0136009803b007a0a1c01084c90862002433588111d463a940ce4025807e00ec01e802100261324012866b00a60024ab1881129ee2ed201fc04d00760084019803d002613240048b1309fe34aa01dc03b13fe00fa01dc03b012100fe01d8025175d00ee132803b009a193c3d6807e807700ec01f861500da020c327867111ee2154b70864f0ce223d49768ab116c65b3c71f84ed1689020e01d803f0c2a00945918bb51316020a036c03b0c2a0264026403f807e01b4045864f0ce223dc42a96e107be004c55896cf27262d1204cc00917022c4c2c48984811700ec01f806d004a0024591809907be02945c880f32bce022a052c3df2726004a036c06d007d020e0988674807f00ec004866b10220e4a01dc02500125f0401d867111ea23dc9768855007e0294b9c80e6807f0094057803b176a2f4401297c10ce223d49768e3f00a6020a01dc0252f8219c447b8855007e5b8401d80252f8202bc33888f710aa00fcb9c842700da02c40ff83cd185d02c601297c10ce223dc42a81ab007f00945e880252f8202bc01f8671010723e442788f710aa00ec55e816d04762e4201fc0252f8200fc20f81ff079a020a01fc03f004a004c52c8bc2815f013400482cf1a9d0136012804c814b13b402980250c9e19c447b88552dc2604cb9c82db2d9e2d02041c025172101b60098a59007d009605780a5077a020c03680250176313a057c0af050601b401280bb199102be0578111014902be036802501762bc2052c06d004a02ec048c00919cd01b601280e100d9022e1e8915681070244012406d8b0e0604036808b0b1200240418d0d08de0092041c42f022a002401280990cc202ec0e4801307be02942768219190606ec61d81db2b4a0f4404182231ff1029601280090cea23e442781a106ae30ea045c0091a5501b60368009050634aa012c08b02220092045c0091702033c01281110116193401f8435001214dc10081c51a3602e4198820c8117123cc208053007e004c004839f0b1203ec5c683f7088a5f3447a808b0a22346c67f83331295022e46780af1139009604580a5088200940198021002602c43118b5b083e161c28583bd0e5e03d45a28943032a152a058c0a50e46022a052c025050600cc5b5408b804a01fe019800917010096558806d002600fc02984e10116558c012805300da15fc03f408b95fe01b430a857f083e2b341e681fe80db00245894053807e00cc276403b96465ce45bc401384ca004c019803b00122d4416c805319662e92029c03b0012004c0198b5105b20a0c0708ca0807714b44a9803b009b00245ed403b92a6004c14180eb00121ccc12a858702f5009657b8dd915e1004e01281110025009601280091971009614a801389e22ba2004c00900da0084009804d004a19142ce8cd10ce65f9c30997c0804b00940048021007600f4036801309da23d497a8ee500da008400987e7007a11649898053023901360128009004200ec3f3803d08b24c4c029806d002613b4143843103de4b840bf8f4b0b0e0f74058804d0ce61924b8b82051f120ad49fc404d91ea4bd4772811c80771f9c0128009007a1164989802100a601b404592db002600ec026405388620f6407e8107069a42a4afe822c809b23d497a97be80130294019800900a601345ad86bb175d02960048053009a2bc427f8bae80a7002402980c900660634094804d0d4e161c004806d283a313c66f83270bfe610c3258cda80a7014c004804d00da507477e81b880a74b84026843f00122bc466b864d073d0136004806d19910096012800904b10096004806d014a3322004c0251966009402683cf083e002441f89f717aa22b446985ff05790136004806d178500960268025006600242ee93a300a501360048025083e3bf4bf4804c804b00241ac806d17860a3c5b5400980120094070c3cf083e12ec4fb4025804a00cc0048587087e0a3459a4025804a038401f8009083e043477e8ab0821b20fc08640e1a5c2002420f8efd2f860132012c0250076002407087f90315038601f8ab115b615fc0704025804a0862070c3cf034d01362c3804c804b0024070803f083e20fc21f835d004a4e92070d2e10012161cb8b804d8ce62404457841f087e22644658acc801304cc2ff800901920374026806d1a3e0324019835916d6319c0b68da50b0e23e460d884f07a236541118118809b00243f380c90cc205f41ac80330a4a01b4bea80e102e2115c0ca8335009904ce00480c901ba00cc1ac806d16d634942788587193e19d447a88f925ea213cbdf96eb01ea306c0ca83d118ce075c1118089023307542d08d1082031004a7c4009801217fc036821902022bfc2c487fb16d5040630a800980da002401d803f2faa2bfc2c48b8d11f621045b580fb13c2306a004c06d0432002468f830316d5002600480cfa5c200fa004c06d2faa00240678aff1a3223d410c92f51a3e04cc77a40cf94ca19cc57e85931a2502469708090815f177c2b84009801200ec01f408baf665f542cd864280db04641aa81010066032408c806d2cd200f409482b91002202c19b8baf189e161c66f84292616068418188f711fa336c0678855197a058c0fc844327121e941ef80b907fe1ce405785b90502) (ReplayFast.packedGroup 6 0x168cac0867f26ea051c030963304020cd430684a909561a5c9c7868f0016094c1bb836a82b317540ac4107a19e43742e28fbd21a203f425f4061840202fc2d18061020e0adc1c7953e820f080405f85a30cb2037cb19833506720d942ab953f0a320d0438b8381017e168c32c83090c0629e430b87d90faa097c1ca94ff0726041c5b2439387262d245ba931505bd0e4e25a870307250e560a597371fe90e4e2c192ac871f037c19a80c2871b4284a83814a86cb0cd41008061017e168c06f80c284bf2d9c58f805f1695041e5a38b6d0e060faa061c60d0c2e4f2c15784ae80c3080405f85a30cb2037cb19833506721c74a5d953f0ab6128c25383410c0629e43ec87bf07020184b9b95530295018610080bf0e3a54fc36884a709461b1c36a868f01be1a4c061833906123fd409d94b700c2029c1dc971b28ba2dac35490e7020e0d945ae8b5307de2d5a083d22d04be041a1c0cb15164e017c596437d803650ca1bbc1910fb2300c3c44375a22e0dd47f542db9c520b6a1bac1cb21bd0dce88a81cb21b90dc68a39143099a44f21b7c55f0fb630821b3cc1300d20f245c8842304de30ca1b1c2b5056e1eea1aec3d300d10d6e88796052c990d5e69683f3194d080630d820083ef163c0fb43558b46037c0a5808d06410806304861d04010d4e96892cf0eaa4b22100c01f1b7a0cd419c8309025e05bc3818201026207fc399858302061d8c48b85c684031c0c12687330b061d8c48888cf0e66017c08185c7040105be0c0819500be05ba1a8c72f0e6632821a7c23100be09321a0c62f2a1d0c8632c8a47292618dcb24431f84760fcc12640b78512032c05b851b08d90a7e260960d0dea06120d5c42f053d035e06b832d064606aa18dc06b0ccd096618f81ab0636096212ac255062209920adc2f129e904b6939831f04b204b40ad81aa863f0c441938130863b00243a1829d24e50c662d18a78862f1d0c4f79188862731ec18997b905be310c220956318b20d341ed845528b62fb445283ca862731ec04896a9168a110405d816303422fdc1e98bec861f5a444a088632a710c0e3928811051a475217ac2f505f3014c405811101150bd6126833700d90bc634796ec85df442c8a881cd25250bae2e28fcd03a2431a174cbf50b4a0652173d35b0bb10b9664187191a8d0b6e70a8d6f039638ea16cd1991fd6074486f42bba7261d0c0049280831b45dc1358fec81af0604193818c805310c420d8a170052035c15d42d38d9e53d2167c131047e085a15fc37b0d7a1d4c3ad92ca857b08e450142bb87fe55ea15cc35107ce50ba154c09704a50a9e3ea91d8854b158c8da400980125daa14ec009062d0a6e00486c0803f002400f40bf801202fa0dec00903790a560048d02852300248f0428f80125e72146c0092f250a0e0048bb284f3002484d426580122d0a12cc009188109560048b4c849b002465a423b80123512118c00917b108b60048c90843f002465d4217801233ba106c0091a11081e0048d0a840b00246a64203801231e2100c00917a507fe0048d2283f700246a841f980122da20f6c00916b1076e0048cdc83af002466341d5801233920e2c00916c106ee0048b7e8373002462b41ab801231920d3c0091665068e0048c30833b0024602419580122fe20c6c00917d5062e0048c108303002460c417f801230da0bec009178105ee0048bac82e3002461c416f80122e3a099c009184504c60048c9c825f002469a412d80123202095c0091a6d04a60048b04823b002463641198792067c21f831901f2081a086c78b01c5041e91c920f04b64a22080c68b233d03f686d90dd09a64362075d0f72202133c87e40e7850e5e2c9924069801234a407580091a52186c00480e71a2234a45b581a100d219fc25a85832226618c8d7406980122dac0d080e71a2234a425a80fd11c6239c41188650456327c4d680691a5615e43328a471a3103f60048d290bce16cc3068d1e81a71fd449e893f1042208c06985e480d30024694872b0e5e01a469540f38b06085a075c6031a49039e00486171a51038640480e101c71164add40e189ea5aaa06ac06f098d03460049502819f1854af140c9822a008205dc65b1d8502c601980af8012186c5ec800919c630dc19681fb1ac10296ae0814e813319646b6405f887e108c02f4091801231fa045c0091aa9020e33080e3004e0404101407f80123194bd88cc6807f58bca92402189e60084b54803a8043186c0128009007e00844ca8c371a12004c6aa4021807e00842178a592b9a01b43b8807f26865e8406887bf03d901fe0048c7f186e088c6a2859522ba18742d8406d80122c42029c009025d013626086ef02dd00fe004803310322c42010c61b004100f6004812a80430084012803b8012087a012c00919c5008600480210c3632d2010c021083e186c00492fb1621008630d8009004a4b840108b11196a4bfc63f40258c360024012820100421f846a28b11196a35343288731063a165422680f90b665a3439b8761127624fc41988411116149c09682e304d630da019c0091a5100860198025085e4b844ca8021190632e4224830f0076573429a8d0c807700244078d5480670094100810f132a32e46a380331a9d00960048024806709e43a187330b66194428882e51c16227a012c61b1a5100860048b130746))) (q (ReplayFast.packedGroup 6 0x4d640780ef866e587c023c451066e11f420080ab0082185c02380ef026a168c3e3860d19521e74254418f8c1a12aa09ac451066e11f420080ab0c2e01043e3860d1952054c025879d095d03be022824a80bf0dc426c84d32271011e19b845108fa10046d78041008e19642d18a470c6629e417882e70f65011e6d78451066e1c9405f80ab0c2e063c23e84010df24d3c02086030fb618340e080ef0272086ca8a8135008e069c381805f06e207de0cf81a119f5069e392848b031a43ec88184d9220d04e60e0813919ea431a0c7c451066e1be49a78412830b1c645e6404180820f7c19b94ae824b49a43a5926a80830f7c19b80412d1611541ff83b7080257d4055819901ea0494407818f01150496b3e965480830cdc055833708aa268c383968b07fe10b41da83b705f61dbc0c280cd101e0494020817f034e00941e8915721aa088c0b48b9c834f07b43728264824b049401684f9029106164078184831b608c616418582fe0cdcb45842d0e4a0a34383845507fe0ed417d876f0faa052e0a5818523ea09ec905418584ea09b4934414ba48e4a1413891fe82771154b1b409380660f4c196843f08ce024c4b288a51152083408192f525da213c1269801041659540fd819901161ed426285ff004a08140b68d950c0e04ba098c131007a0092098c819006503de0ca80f7079a04c2096cd2d0e3231ba091d0490e92412a084c3530bae1d2c3a792cc820f0f241e7821e81fb204400487430259031e0f683cd034d023e001932e80c30c8c343405f8e0607da02dd40500b64a343aa928680b7501402d874f2509016e3a59404806f2d945a4805f163900c6389855a805f2a6c40840038006080419a8339063e4b84019816f061210fc12681bb04624ea41e984231e6d000e018800300c20cd419c802f06a210fc1e986170c0627bc4f98089034256d46bf402f8062000c395806104020cd419c866510120da42da81850c2e00bc14f80370cf60d743e187c7020d00de53c81470f861f1cb26403186720cd400180612c660c2401b8031087e180c4f98d7f25ea22942328423172100de001872b00c258cc19c83090cca0da42da836680631ccc5f940038062000c01b91cb0f86061201bc335276200dc40491ce80ab4ec401bc617291d000e01880030aee1f9c07e833505260454380803709b21acc02a805b1fda023c612860b0a1e555c8bb805915964f5c28f836322c5023e74a8577066a3fb40c6814b04fe458c8cd82b505560acc35c873a80ab136430b8c250aee136430b8055066a4ec4a4693f31a5a260429482b51fd609dc8b04055866a4ec407e81410212523469640378062000c07e91a90c2e1f9c07e833500aa023c7f180371849023e19a93b10aee050409d810921120874a9f89470ac6468202ac4df09a63f8ca6191a0800700c433287e701fa0cd40018e7b2352468c9d88147027e168c2d2948f1fc642248d2803700aa157c33f94d70bd619ecb72812280ab097c10e40379cf609dc13f826b22b24644152916c800703f412280550c2e0cd49d88003291e46f2001c00309ba133c7f394c3235d000e19a93b10526045412e9061071a00dc8b881091b1622dc45d88391062031c00180ad211a04ec7f3826b011d042628f93f302110976149811502820ad409b8fe722ba423413b83f480ab09142d185a500621f9c19a93b128fa051ca478115040258cc0308145027e015412e8266854b0aac15986b92c79099e2d285a306ad097e1f982e884bb13742b98d6f29ae1bd4c28871300c90156a478fe920c6423c02a825d0ae50156a478fe900aa0a4c10e853323920adcbac86a118064f5a12ed4d72982618c2fd971b06e509160188665066a04548e08147028a04fc2d185a51fda419c849824509ba472c3e1867f0ffd091602a8293043a14cc8e882b722c64f5c12e827722ee54c48e5421d8206328a0a5c2a704ee472a04cc5a30131016e0a3821d238100c619a874301fa0a4c08a91a91d2a052c12f919b00b647040a3813f0b4a3fb4849986300aa46d4268803122ee59dc03b83ab075a4e1c122941904cd016e8cd8e95066a0a4c08a821d1fda136c01891772aae59dc03b83ab075a4e1c8da82452832016c133d3d722c500c6018829300b2099c04793d71052458c9a482b5056e419c1bc91d0843b045410e425f829603f419a8743235258cc1008293022a0abc8e0825f043b050409d821c84bf0cd43a182012c6603f40a582af235247047f684db0c1a097c87086170c060a92157c3bf0e86051c2d284c306de097c306860321c20a966c3813884bf104c6c383db0bf61a920a5c0fd066a1d0c8d480610526446412f814b2335097e08a81cf1fda051c0a0813b238208768339093006e14ac05680c7107222dca7291cb29c60a920a5c3350e861f648ec411389ee53fa07ec6170c1a03f2083c6d906b6465c8c984d319e903f612f810702820114255832127961b1c10080a72c665c6cac4806f2aa601843ec945d043a122c07e8c24820f0d9412f80612c66080419a860d2b120abc06f865906aa052c3ea808d095e591c34794bb284a044cb9b971b0fb251741ca848b020d0d9612f8335296e185c1b2867d0c1a0abc06f814b011a1f8cb2394ba86cb52dc12f83350c1a0d54157c4ab2b3a0aba12fc60d04be168c2d282010956180c00d425f8b4a) (q (ReplayFast.packedGroup 6 0x22a077c03d00da03bc6c381c107120ebc3cf834d0f52204475191d91d4a05cc18187c3239e1d243a791d5238e16842a384c3012b008404a91ac81df1efc88e40c9896a0082063c0412712253c373849e816f0f6cc05408981120082043c0d1018e07e2029c1c5078207b2024c50f01e6008201bc495004300846888049199e04bc0298037178e5ce43068d30809301241588d38809302dc097842b0092203c02396110c06021c5a48cf705c234ca043c38b19ee4eac42f8821033e032402483e5010e34cc07d81eb183d02de0648053025e012401b8bc716e62c1c69891f307da02dc69c8ca90f160b044008d32816f014c01b8bc700922dcc8f983f10cd231bc19d96a1194d014e42992f5025e021c4078053016e086407793a9194902de77289ad01f1014e097880f00922dc40298ee519ee2a6405b40f999ee2a6469c40b796ea5d1c55440878c0604ba029c12f009203bc9d48b488093186c0974037809202dc01b9669025200f40de842f25c204740298329101604acaa882f5073a088c0994049816e0e8c0d58037101e180c69c8cf70a621e3c00281a913de114413e4037825e00dc40780b6806f0084688865b02220ff423495d1081200dc043845101f202ac02491d5025a0b1caba8119aeea463a024c0490349044601b80870cb607bc05b842f2be64d04b35847d03d203e4afb8f630d3e1c940968e9306da1834bcc40f9861202e465380f91a5e13a458440f98e620bda05bc0211a21021e32d86650b561a0201bd6330e4a04b48ea4021806e00841ab4037825e00dc2d1865914f203e201bc0371a7204bc30d80b680430444583811101f204bc0108111010e0a4c988843f2eba2f1a088c0f908b204bc33285b71532202430d8803148e1f1c09080be81f300dc69c408798de044407c8087178e04bc08a8021804202de05b8b72810f04bc07c8111022a046410c88b5114a4bd47728086823316dc09740f9822204645e3803725c203e208cd791022300dc69c812f022231bcb198b06822304444538bc708462c1c637801113ee333c1e780af16e504465e38855160e31bc0088ccf2e7234c4064c60d025d00de22080c9178e594c2118037088211941988b068193032408892e1006e0ef456b40c9823203246964119960e00de09c83bd0232108c0fa812f08ba1cbcb90832b1286250416f83bf10c64bcc07a813b194a26b430d803682772f9435b8d332ac633da09cc119084604bc30282df0e5e250ca10819916e604642118a49079e33dc66787ab098a329a08cc12f178e58cc08c4121839233dc0e08cf51b8904661de8c6e821f19944068a46821b05ac0e991f281f70e2c67b81c12e2103e60648d2e81d7130434d869926ca005400b87f281cf17142d782ea81cb436483c856d21c1017e0c881c10776017c09c40cb8342067c607405f80be032c0e681e28197032c07540d181a20f4c1e881d681a306041e7819c8197032c87f84cd21f1032e26980ca80bf017c8a3913b099e4502065c4d921e9032621f8331019602fc06493ef178d032e09781152f5634e405bc6030432183454c8cf7087620245838d3102320b040868ca6810f2a6467b407b8bf612aa01fc07b007e01b405b817f01ca032c04382f508ea0ccc0689551040d034611f80f92aa2039ca1440878196022c07280cb01a200fc03680b708a205fc10683e9065e00949c883c31de2021c903818881a300fc07280cb00da034410395510459034601f806d019603440bf803f00da02dc07280cb07d208fc19780f92aa242bc073c3c303a9039603d880b007e01b452c810f01f6002429040cb901601ea05bc03b007f02dc01f84c90242025c127809f0136000c99684530812101c1f1807b085a1d0c0658143027a169c16594f90a82060c0d983830572159407687c90a9d032e05b8003007e4cb420383e300f6114c04f842d099200243a18121012e093c065814f01ea039415d923324ce0a6c1308391031503962c1812e8197000c065818306fe0e0c16187c9057e462205bc003007e4cb422984c907c6048403d80e501ce000cb4a80e10292037c3bd403f816e00fc1f4808f08a610b4b458121000601ecad580e501cf1f5480140e5831606540b882e10c12068a070c00302a605440659736816f0fa40478409000610b416280df058e1b3cb45812104a21874070403f87d2023c2298409085a5a2c0908003012e026c04f824f007e037c0a180b7058e0386169896302fd02de530974104724ec435e82bf0b060c5a03dc053060e01b2014c80b0df1004621887e7000606d422c80e5050e4c4c062879505fa02dc39c80110336581c014813501c201a45c8832d000610c405b801100f605442d28bc70b9e124ca4787db0d8903860148135036a1f9c22c9313018a0a1c00180e5086202dc008813b00d210fc21180e1185a33f419683c708be229497a93ab1dca02fc3028d4081c300a409a806908b2000c0da87e72626031407284310f2a039c05c865509622164466802908b20a1c00181b50fce4c4c06280e508621e5407380b91b121c5c163822f01c100a60da87e708b24c4c06282870006039421880b7002204ec3ca80e7017200a419d8033041a05fc21f823b078e270a014c1b50fce116498980c501ca1e5439c819b04610046008802882f705f40eb842302f505f620f842702f9) (ReplayFast.packedGroup 6 0x6ec54d8b8502fe09240df9409014e00f48be83d30065029e3d2845710064e2408081ed0502029c28185090c6500be0b881bb021a00ec00f81fb053a00bc8c7410d810e08c40b88033037604340fd410f85a20bd417f40e9a7661f72029c05301d207e2069c19f041902f692b92610352407a05ad1af2346069c8de4099a08206a4959408d8376023404c8147017a2ac204cc08d037602fc0878b810e5e5a3449f888b02ce011c5a7408d96fa06ec05f814d0b46008432c80d3168a04d406f814f094a023405a94bb03d60262069c1bb017e05340878b810e5e008409a874301a62ce417094cd1675034e2d180df029e12940a980b5013204a416a80c903aa4ac205ec3290b16034c2408b230e5602f412041258e4204945a3415b8d8601220a6c13f028f0f5c5c04141970204fe0dd8665101202fc52381710432185c0c18809024f03248dd410981924982081c30b2f4903e61de8b1a81d3014c10b83c503ad02e699884ae816702cc05c40d9a37a078c8d140c381863f8c7f481a71fc9030e06191a5035246c2061c1bd03c6468205cc53f0a390276093814d00d9018630482cc80bf002c2574055a38e46b40e281a503ea473a01ad19b1fda073c88c4021803e185c4078337000600842d1810f148e180c1a087430c1a00d40a080d900aa18cc25786c702110156178815b2c8e082201ac6590b464d2c2ad86cd0185008600f861700420cdc0018309006a03a4398874300aa15dc09f80b903d233e202ac035066e1d0c0018725003e203c02a87db02110156001801f0042203c0308725006a03a419b874300be180c3988617013a1f0caea80552bd603e421795d1026e050405c954f233503e600f86030c36000c30b8061006a03a440780210e4a0cdc3a1805f013a1f0c02a81c10c1a02fc398819105dd0156306861b101e113c0d5961100aa0ffc1be83b6813b000c00f880f0e4a00d419b87430211017e21583e508f6101c102810880ab02fc392819100aa0f7c3ed81c106ea06343c881e9179a07dc25c90ca80ab1c9416c818d14ba02241e8902c806b007c240872b066e2a6433284532e660ac430683a302e232a40308617101e0084001830900aa4ec411a84a9006a051c30d80bf0f8e017a01ac725006a02740c64035804600d45ff40e980061c9400f861700420cdc17280e90e860754961813f0f6103a6399802080c3007c301806081731cc4392818d0f61018600f802106121ccc0818061047e0b8c44688630456083c0cf861b16f901860108103003e185c0018c3301d201843068be880c316cc0d680c9032e083a01ac1d5020600d45f08c5503d203243af89170ae900d60818449050a10940b3888f1112223431385130a2a220c10a88131146599403082a306960d242ba8035181e089424e402181f2007c30b83372cd210bcae895f30172058c30d80bf0c1a2fec6568caf03d20224077802081f3086c19b80f91745086e19b8003188503e619b801f0852185c301861b0c1a2fec6588b4f195e022407c420989820122103c603003d08163e786ca840318340f5c6172c8d029605f80df0b46000c05241b780365f1c24240cf849e033cbd740fb810a3f32060c0891099007e00f80fb03d6081422e8201047604ec0db80c0840b000c04880fb047601a435882f483fb1bd4bff40c1818208c20f5c1fd022a05f40fe80fb047608340bf813b078e03ec0018725051a07ac2e1801f07ce1874bed803724f10806001809083fb000c07d82f501221ac411d40fb803e000c18480fb05ea024414282b10df6022a07dc01f01f652541188003012210a418480691da207f421f88a5049a4bd4100820d069a11541ec945b0e0a022a100ced1114a4bd477281fb02e24b9404541fd80060244186806881f7007c0dd8201003201a40dd81eb061208c407d81fc8403000c04881eb05ea59a4118865302d65fe442992f525da54e4b4881fb02e2022a0fecf5f2c4d07d6c0b91ba83db0a34b8741eb83d617fc10241eb83d6007c15882f5040a18540fd808b061e06ea0f5c2050c2a04ea094c59f0941008601b802102522312035c00300d50086272802083d31c0c01041e389ba0082040c081004107562c1802083a7136c01041c589b200820dec4d7004106d626a80208367134c01041a989a200820d3c4cf004106962668020833b12dc010419b89be0082063c80b018d02de1a680b680c310940304047901e011a0c4c0030635060e0b8829e830310cc0fe415983ba05620bec06915fd057e2fb815e820f005c3dc4053820e014a0b9c609037505c63048603100204ee0dd8093812605fa09cc33d00060d0a099c60d0cf619dcac9412f8b42167c036412b8c0606ac0e04085810a0082094c6510411034e30181290256111c9a080bf01ba08643c786170042160c39784b501a504b62c2802082570e8c5c04129885e203cb088b62824b1c8421b4121857e1af409286bd0e9e1d54937411d8e5e1ccc5754111839a4472053c00f002e029a035c06b0c790436211898281f3068408640f3834227ca077c58f004100f6408829d0022035a017c03d00da0f6c4088b850bb6006c017807728120684077800501f2000c079803301f70f4c0bf40f9a1a645f40e88fdf014e140c3e584cb22fe61248c540f380665ee44c140ef81de1caca1080f30fee2042079d11d0712)))) (q (q (ReplayFast.packedGroup 6 0x3d9ca3a88b901ae01dc04d81710441026e0e4813100da000c0a8814901ba13f4146872524a6497480c912b24e2126c3de91d280ff02bc03f40678fb604c403681ed00122914378800300ce0a1c1fc845900223d9c45c96d500160a840b88291026201b4001817f015e085c0ff81ad1aca3f3a033c13100da002452286f10006095c03980e10292141c06f85a68013019c0e1800914c204c4036800307ca5422033c22b03860024530813100da000c033809b15360c140fc409b845604c4036800303da0a0c008829d02e208b2033c1c30012538c530822b026201b4001809f012e019c0b2809b03da00440b8829d02de0d3c0ff82cf0192487204dc0a1153607e2004c22b026201b404d842d027605dc3eb95f900120bda0bbc209013504ee115809b02621064036409b8456080c0e1813100da04ec04d8097016210c403581770f9e0e1a101c13100da000c21a80db25c20b220edc13100da000c0d182030dca076a017c02f102108ae3ea813100da000c117822b0fb6492a117c17f06460242115c22b038608bc3ea83bf29fa04c40369825046245743ac8753242a5cac90b423184da05fa117c1c329fa04c4036800322aa0efc115817f04b648943e4922106c2009421597f708ed08b60fa829503821f5c894422b81ae1f540fb4225805e07b2111c7d503e908860f6813100da01a410681fb015e06b400881e5012108760dd821b81a6022c48f824c842b0244188824c841f1f5405e41c3838605fa104c13100da000ca8442078faa0262029c1ed00a6034c0b89712838704c403680030faa1f6c0e14205880e429a081c13100da000c012817f020602420a9c00301b6019c0a941f9826220440368003063907de098806d0006463a0fac13100da000c14a86dc83db022c0f68953049907b609881ed0462022c0368069012606ec1fc83bd012107b6098806d00d2022c211832b02fd075ebeb8045800601140eb413185f204c20ecc86312825954045418da662048204cc18d0131075e025815283a75c6ca3c419fa4c2069c92b4199800602aa04ec09d00923c94090411ba54e046c8224021804246fa01bcbe7006e2fa20cbd0112026069c80b4187a486403c0de924482f31bac38495ed29ba1f0c060416b82d61f548ea416b948614248d391c9034e46ca0a2c00302a5038e3a680e281b3036481f40e381c6493a04cc099254504e600d94b281b303649504137801249ca071d01503524962060c48d01c64ec203cc0210eb21d2c92a81d32035008601081a5036a40c2010d29903a640da00fc67f00750066001865b1c3e006463d95fb0032196c70f8cdf1866000c11086e4803301a400f85a31a82006400f85770cb6387c010816b2cc1006600c865b1c3e31f400f85a31a861c6419380030e4a461a00fc60d0032000c00f80dd029e03d49798d52803f185c32d8e1f000611cc00f8d4101de00dc9278021864e31ea00fcc751a760c9c38c80ef0e4a499200cc3a30cb6387c001806918f60c9c00c8d410e4a1c648c340198cb60c62001c19f004201a400f80c102f2532409b814500f210fc0cb865b040e00640108003061204e453c81871eee229497a92ed1aa64d349d5968d0fde0664395878b0a0a34120c3c31318f905e60bc82070032337a0bcc179087e065c184816d079e116c454884f03b2065c1038019003e185c0448c3282f3081c00c8d48818303041038019087e065c001830902f23522060c019040e00845df80190006081c0108c631a3a065c334885325ea10a400f8617030e349c9d58ced0272115460b80c1077e0f443a38cc4830f007c00c8003040e00846318d1d032e19a442992f515324eac6764179af721194453885523e62f520b4cfe3038a3fa20adcfc503663f02094c15b0252074c0e2902682b749d481281e324f904a6810819b24ed046e0d492b68203451c0e9913c81b306a40e992b080f3196c08d40198bb6065c001830903ae040400c807901b20b94c00831325ea1084094407982b6007c30b860d0006075c00c8725032e06842ed80790392445c00d8d87275e0b6203cc1970392007c05d818702f2445c03c816882b7007c30b800300321c940cb81a10bb607240ad837d222d056e00c810103ae176c0cb800301b20b94c00831325ea229417941478c2e056a00cc1d70032065c0018309028e03620adc55926960bc427585170982056c03241eb8fb60e9a080c01f0cca202452380d90006075c39281eb0bb6065c0e4801f153207040cf81a10612040488b41eb803e196ca64814514f10406c00885d10aa5ee4080826f2c4e0f2468041d7832e0084001801f061204540eb4147b0025ee40a341d782fa506cc00826f25ea0f241e788a5197a313c54c82f319cd067e306801e832f007c30d802100d2000c5a2814106124dfa0c6c18d034a06d4819418da072074c94d4185ac1a0ee20c1d2bd03a6410a0bdc1c503c640f20b5c71918f505a67f591a7035246ca0b3cff3235a06a48dd4163a0924ae40d492a8828f4bd4094c8a51da1043606492b8820306145ce40d9804201a2068c0d91fcd02d65e88169014f336c0b58bae807b56745448152807702d401d91a5034a46c201dc1c503664682017c0330462108c01780af170a05fc0cc832d1e0100be01981bb02e200bc0bd80d1130607ea017c02f0076007c0b8801107b6) (q (ReplayFast.packedGroup 6 0x1e603c80d9004201e407140d19faa3f440e28fd68137026c392401f8d9e03442f780290faa035400f40d181de003403380090faa5eec06840ef80ce000c367830101de1f5400f40ef808a5382076c003072e042c0a840e1a46e42f416e92ca81bf121c43a8246800f05e400340c18182001a00cc019000d007e00f800681bb051c00340db8402001a06bc12b000d034e099800680f701ec00340cf831e001a066c1ab000d03261a08006817702ec00340c788e6001a062c3a3000d02c653c8006815f2a6400340a59952001a050d5f3000d027e30c8006813b5744003409bac66001a04bd49d000d024e24080068123198c003408f8cf2001a045c677000d021e2fd80068107183c003407f8c0a001a03ac657000d01ce332800680df1694003406d8b46001a035c809000d01a6340800680cf19fc00340538cf6001a028c65b000d011e32c80068083186c0034033827e001c0198135000e011c5c080bf0b46000c020805325e6014407c4053800e011c00180bf0b462e045ce92f300a30374b5a4047800e00cc0238b81022a0c540be4041814a001a018c0070dee19643b9803100c900ce003877f0e8602fc2d18b81000646248ec803f0066053c07a92f0807f203c0034033817e037c092402f8c2e001a016c0070c2e1032014c603000d00961038048803b068410c40139ae2001a006c12d01de2c2a004c60d000f00b4098806d003a0104228800d000e004c0048003004a022c1069391068e0f1411e839a803b09340068953011500360b88013001a04c40368479000e00240348025107e07ea00ac6f5002300549b1400d802604c4036800305ae05c400481c9000e070400e87d900a5001e00481c9026201b40018011001a00cc14e8029000e0a0c0178171052a44a2003c029000e2e1403b8a9a8053003400881f8800f04c403680130052036c0038180805f003400481c903da05c40e04029801a004414e803300120724098806d000600a48be802f050500ce3ec8029801a004414e81f6803b01fc0044015800601bc03a400d826201b4001801525d2003200ac13100da000c2298028801b004410d8008800f0044009843100120724098806d001a005400e81f3051201ac003802d044e0874098806d005a005400e80130862003403581f30512114c4a8808e805b024c0044011821e0044009c22f005a04c40368013008200fc00480d3051e07641054013802600ca01fc0090392202c0b881f4805b093460e8090802702440098171001207940d081fa802711740f64009837600b4009813100da000c01f94952f420374970805100ce0524004813100da000c06b82332142020a033c13100da323c0ba92e101ba198427c8073019a03fca5d4051802604c4036803f191e05d400180dd00a24b84bd09495005a079c06b813100da000c11980090292019c06283e12d2a020e7fb817e80e7323c0ba97a1012e04f4041406781ae04c40368003046600240a480c501fa05c407681db030e032407b873324bd00fe098806d0006002401f80670e4a1dec0904067802604c4036877b02a500fe009813100da000c01f83f91b7a10d406d828b09ce4ec434c82bc807f04c4392828d00da000c8c380d7005b004c098806d2cd202fc098806d07d2000cb0f89a3080e15ac217813100da5a2cb34803f051a000c9018771005a040c0ca4013802606ec112813100da000c202808b026201b401f80410122085437e824c802705cc0098141011a1fb40f64013826201b4001806700e6021c202803f2cce026c04e808b004a004c0bf409d801204c40368003031606e410f83a130221b9204dc009026201b400181db034660441d040878442019a039c06707d20882033c06707d20f9c058406780ce00fc14e816f00e609e40434073853a51d478f96952c7a1874098806d000600242dd81e9216615b49354067801204c4036800302fe00b41468073053a185413c808728ea094478f9695049e58f4347809d001604bc11b84af032e019c0c34087801204c403680032006487c04f81e880e705fc004813100da000cb0f80730742400c215932d013e025c20394870acd01ce12880cf0d1e10ac99687cb040900b6004813100da000c0168251049e1a3c178800b046e052a016c009026201b400189632006027c44b81e9246e49a41309284801300b400486f1026201b40018073010e113c02080c707be609c129941f1346026c08387d52f4e0dac3a18255026d026e50f87bd0aa9021e00486f1117201dc01681bb0faa01fe069911c80e700b4039808706bd01ce00486f100e657aca0f8b8503f101ce016801101ae01cc3e4881102e2088c3ed834d005e10cc36540738022035c0fb4011826201b400881ec80cf09cc8aa402d8c3a019c304813100da002403f809b2946041402080730de2000c016870903621b1c0c484f901ae083a04dc07f24a2002203fc00900ce0f8403f813100da1bc4154861d000605240a884fd0c12528c2d380df0faa02ac12c80bc80ff01fc30e802d8012019c1f086092946092422a813100da010437880030e1253543e18815005a062406b81db0faa042203fc06707c21874004806703620924098806d00821bc4001870929aa062406b915503ba5c1c03f82ed02c2169c0a740678faa04c403680670006587a033c06703da002452286f12bd6) (ReplayFast.packedGroup 6 0x514c9d8978d085a039c9e581c70ab900d6014802f0002010401a808c807300040208029011a00bc052803581521d0c01a80f301f60472018c0e730c6030a00fc0a706b205b405a4015803e0052010c01b03820ec498487dc803f007c6cc81cb03a206d4898401f802a00e46cc81cd1fae06cc7e940118052004200ac065003e43fc0da91008023016c0fe8059296e00443ec80148023002402d805900c2004402580b880230164a5b801100ba0024034805b008201ac0fe80612b1200543e5806300ea025c9999331004200c45c084ad16522a7459681930f5d01ae01f9611019201d42168047052d016e020800900b20174034958900b6018c00d930880b701ac004805900ba01a403094b700e21f6401f8073000e00845c0805b06f62dac77c86ae804307540104075817e0034010c0211fcd01ce037805880e30164c3194b7002901be00d80da80d7002402c805d00d2004406380a1012e4b849ec8345024101a6ac48159082e10cc05b406387b60e1200fc065003e066c87e4061815e017601480410381004602c94b70012051402584af0d2617b4ace805d00060544206807113ca1544039808f27b2004202ec5f32ffe1a3c015405980b207841be85f300750166c31804880af034408081e3033644ea00ac059002a015c0da904480b34b0495981bd2081015e0d980148073409481181b3204d00ae0008045095d008686d81d12329001e01c800700560084004938f008e5f5c025949300d21f5401cc02b000e00e481b903d0366410a01cc039033606d495a4039a57a06f4957402b800e019c0008029021a0862011c02d00a6022cac0804f0baa152429d805d01ea1a4c011815d00fe1702011c04f02ba24e4bf7400780f6001c011802b2086019c091802929ad00ae0f191c8804701ec003817b0305001e03c805700ea01849aa808300d648dc1098059000e098c040802304d249a4ac480393076021c88390750982573c54894d72c1a1b5c8a690bd01c2474c1cc8157015a037a003d355246e3a3c03798631c0245348e9839900c621d443c93711092001c2ed80910bd6021c70285512b12441c83a920b1c3200ac356868f04524d8c1ac8524800f38048e99355246e618c8a6806310f620bc7478007257a017c54885d5217a441c08f8c4880d701ac041c057254a01ee014981680f3469c192807b00164d8c3478087095101d67c38f410d8e045a035c6c7302e4dac0058087095d015e02b8061a06200a403a4057833601ac02b8061064a3a3c003805f0baa440c0e598632291018602b819b1d1e17cc0308007237d0186ac0837480af066c7478061000e01bc03a85db010e17c42f9958923a645248ae963926aa015c35a827724620e64031887510f24dc442482291c0a06bc1ac910302aa26da03ac00900bf4d9402f84c080df01fc041809f26ca017e347805e80c302fc0418060800f014c045853b000e03d42f5806da6ca130400b97b680d7066c94f8067255101960ad8fc2806f000406c401180024cc400180110d8e01e2008c0032662004200fc1bd03663f0a00ad2b7033640e2008c06b01e203f2003c0750116173407a4001801201bc00a8007016601b43678037017a0194388806f002a000c38b800114aa007c04d801100a6022c3e1804100521f6c01980f501a603e42f6813d271a07ac07280050222120c8c985e3221d02f603695de8167019c07780b3000601bc0368037095202f49399261027a15b485a40ef81de1d348ec40ef816601bc0368037095247440b192b9027a255a059c0150166000ca71955f0291005600180ef01ee03fc033801500d503fe07b80ef00de01b401b84a90006019c081806b020a03fc82192a503524ad2082c06700de01b401b84a901ee000c08c816a8207019c077800324d903de03686cf002201bc03680370952041400f80ef02064b3a077c06f00da00dc254800301de007c36781050022067c3a880f6820b01b49f940ef80de0414083816b00ce0054077410780de000c3ab8067002a067a082c003020a019c07841058006019c07ed2d10ea249c2035c0f1259900de001806b2662019c01b80f10d1e01bc07e92cf259a077c008810381de4adc09e856d217d03f6001806b2662019c01b80f10d1e01bc07e875124e2077c008819e81fb000c035933100ce00dc078868f00de4b440ef801101ef4aac0d392ba81e303c43a4875724e503c6967874d24d900de035806d000602cc3338067006e0b94397933123b100de0338003006e1f6c05540378d86019c03780030166199c36486c700da4854954907724e20a6401b832d18ba317a060c19101cd01ae03580c101e201bc3e1806d00820e243e3803301ee2a249cd80e681ef01bc04a40f180de380200ac0b300de0052008c0b300de0042059c08b00a601bc07b80b30d3203c401484c081e3019c0a180f100de059a077c0ef256e4a6c0f1903881ef00a407b80f1028601bcc0b806702cd03de07b86410c7e03c40a1806f0186561c07e40ff8eae046a07ec4c126ca1a6c00b80090b8103be07781a7037a40ca07cc0090052190431f80d30bda039a07bc0f500ce3a8a078c06d00de000c48a959d26ea012c9ec869100ea02cc04585cd01e203d6016864681e307bc201841513ca0b1c07840efa08a06a495340e3a27e06948a540d983aa471a06ac2db017d))) (q (ReplayFast.packedGroup 5 0x3200dc02f005200349c583970082002402880532e3603b403a40178052005c017981700190066027800c802f0034007802f0052002400880570116014c0168e3b01d5004e069815d2bde03a2008c00d0052044a006c02f001e0044009800d002e1f5401a400d802e00bc00780130faa026400b8041017e00643ea8013002200bc004803703a600343414019808202fc01481a10032086200bc013001e00bc01d4011802601040178029002204e4007802f00761f540178036802300bc012800f8042007c017802900820024008800100ce008c10c801b002e003c3e1800500630ab488e4017817e2a24073400f802200b4029808b00ce008401480090a76191c00b800f0b8257bc3b587dc802f004401680210116014c29d864700120104014802f0036008c00084af0d26170400b80a301ce053200dc02d00a6022c00d84af09561a4c29d807c805705043c78aa4802300ac0148219005e007c01e87d50f7e004400280310bc607548d7403d805600a410c801f005e049a018d111222a06cc889402b800600bc004803d008e02c402296470056075c0c6402180420104b74802f0012562401481c1080610441bf8e3b1c2a399c5208e76804307c420584110052010401881bf00ee00841da4031881610441db80218f7e3a8a00fc029001200bc02f4015805e00a4004801500be016c01f81990062008400f802f0096015a02dc015009f00a40179816809700fc0cc8041005200740464015807e0664018801f005e026401f8199006200840208029011a00549ea836a802b00bc0049589007e06640188021003e0104014808d002a013ca8084af0fba012c06680c50c01012e0c893df08564cda01cc0570772032a01ac0e3228900c6020802f015100860208029005e0df402080d7003e00fc017802900120324055804b0006064403a80470382584421681b701ba01bc2ad401f805200d402081c10036016c20183fd07fe035c004804b032200bc01c80530116023400f83b50f86057c07a80310a76033a00fc05b085a00d402580290082006c1198001007e02ac19f80d7036e070410c8009032200bc01c9863011a0ec4ab4824928f606fc0aa80210f9e5f5ca988007003e433c02e8089010a2b3202ecfb51fde3f1c7e08fad1f923efc3b386e10e1606740568210804300d40148041001200bc01f803930c6008202dc035007e00a4020961103810086010802f0185004e0008012809700fc01480410716070201cc001027100d601f8041005202340178009006a0004228966b08f602a421580c0806b000401785ab00a60104014808d001200e401a80c50562024c3d095650322) (q (ReplayFast.packedGroup 4 0x5c07a4005a6ca002c07581f303de07c406a971b004d00060008029043200bc00187d9024d000e017800f001a019c00a8095001a000c014802f001e005400b80130a7e0044000821900ce01040048df10226618c9b28a912c1a5c6c1dc800501ce010c01540179d1639ec0d381e31d02044c6b74013802a000c006808b00ce011c007802f0052002407a806d0129004600b8003001a019c0f780150002003c017802900820024009853f013a10cc02680110185005e0068067002a003c0178029001202ec0268094802700340458003008e03d400a802d00ce00a40048012802b1f0c014802f001a605c000821900ce003c020800502ce04e401840118a4a51e2006c00d005e00a43ea800f00a90036007802f001a0124c3180570022003c006802f00ae01040148017043201246f88015035a06145954015802e00bc014800f001a01246f88003002a00248018ff513b60d1200bc02f001e003402080590066004402b400d801e00bc01481130075000e007802f0052010405f800d003e005c00180530036044c008c129039e05a47f34003801a00a40898003011600b400f8017001a010405f802f005200240758e77039e35ba001c00d005e00a4b068019003e005c0178029001a37c402080bf001e004400e8003200600e200fc02f30c6) (ReplayFast.packedGroup 2 0x100061f643ed802f0052002400291c7239e07140cd91ad04863fca002c00100061f643ed802f238e473c0d991ba8003000c3ec87db005e00a4000811329ae0014003868923b100160048041005200bc0458053005a00040018113000a4d9400584c10d1e12bc03687db0a7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38783 : (runProg 6 (evenMask 217) (s38783,get4 s38783 0) p38783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,(R Z6805 u64 64),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4366,Z7518,(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5343 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2272 108),Z6146,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z157,Z3527,(R (R Z7068 u16 16) u80 80),Z157⟩,⟨Z1011,(R (R Z4686 u62 62) u126 126),Z7708,Z1011⟩,⟨(R Z1658 u80 80),Z5502,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2485 u80 80),(R (R Z6314 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3764,Z7266,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1197,Z4858,Z1197,Z1197⟩,⟨(R u108 Z1858 108),(R (R Z5691 u62 62) u126 126),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,Z6470,Z2628,Z2628⟩⟩,⟨⟨Z498,Z4088,(R (R Z7425 u16 16) u80 80),Z498⟩,⟨Z1355,(R (R Z5056 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u39 Z2035 39),Z5988,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),Z6624,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,Z6829,(R u65 Z30 65)⟩,⟨Z883,(R (R Z4461 u62 62) u126 126),Z7575,Z883⟩,⟨(R u29 Z1502 29),(R Z5376 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3596,Z7086,(R Z188 u84 84)⟩,⟨Z1116,Z4737,Z7744,Z1116⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z363,Z3848,Z7311,Z363⟩,⟨Z1213,Z4916,Z1213,Z1213⟩,⟨Z1928,Z5737,Z1928,Z1928⟩,⟨(R (R Z2782 u120 120) u126 126),Z6512,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4136,(R (R Z7444 u16 16) u80 80),(R u15 Z519 15)⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨(R u124 Z3030 124),Z6696,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R Z6862 u64 64),(R u65 Z63 65)⟩,⟨Z957,Z4516,(R Z7629 u64 64),Z957⟩,⟨(R u29 Z1557 29),Z5426,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z6242,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3649,Z7163,Z263⟩,⟨Z1139,(R Z4785 u84 84),(R Z7807 u64 64),Z1139⟩,⟨(R Z1812 u103 103),Z5598,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z3885,Z7362,Z391⟩,⟨(R Z1251 u120 120),Z4959,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1956,(R (R Z5805 u62 62) u126 126),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),Z6552,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4258 u84 84),(R (R Z7464 u16 16) u80 80),(R Z561 u79 79)⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨(R u124 Z3085 124),Z6755,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R (R Z6938 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z994,(R (R Z4582 u62 62) u126 126),(R Z7659 u64 64),Z994⟩,⟨(R Z1628 u64 64),Z5457,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2364 109),Z6286,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3719,(R (R Z7198 u16 16) u80 80),Z290⟩,⟨Z1170,Z4815,Z1170,Z1170⟩,⟨(R Z1840 u44 44),Z5642,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z4047,(R (R Z7406 u16 16) u80 80),Z455⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨(R u39 Z1983 39),Z5947,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6588,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4308 u62 62) u84 84) u126 126),Z7489,(R u108 Z600 108)⟩,⟨(R u124 Z1449 124),(R Z5315 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2205,Z6108,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6782 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3296 124),Z6813,(R u1 Z18 1)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4386,(R Z7538 u64 64),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1490 93),(R Z5352 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6154,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z161,Z3538,(R (R Z7072 u16 16) u80 80),Z161⟩,⟨(R u93 Z1076 93),Z4692,Z7720,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3793,(R Z7286 u64 64),(R Z347 u79 79)⟩,⟨Z1201,Z4867,Z1201,Z1201⟩,⟨(R u108 Z1862 108),(R (R Z5700 u62 62) u126 126),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6478,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z503,(R (R Z4115 u62 62) u126 126),(R (R Z7430 u16 16) u80 80),Z503⟩,⟨Z1359,(R Z5077 u84 84),Z1359,Z1359⟩,⟨(R u39 Z2039 39),Z5996,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2997 u126 126),Z6658,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z6834,Z35⟩,⟨Z907,Z4466,Z7583,Z907⟩,⟨(R u29 Z1508 29),(R Z5383 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6202,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩⟩,⟨⟨(R Z192 u84 84),Z3616,Z7093,(R Z192 u84 84)⟩,⟨Z1121,Z4741,(R Z7762 u64 64),Z1121⟩,⟨Z1759,Z5550,Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6354,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z372,Z3854,Z7332,Z372⟩,⟨(R u56 Z1217 56),(R Z4939 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1936,(R (R Z5745 u62 62) u126 126),Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),Z6522,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z528,Z4152,(R (R Z7449 u16 16) u80 80),Z528⟩,⟨Z1395,Z5117,Z1395,Z1395⟩,⟨(R Z2078 u103 103),Z6040,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3034 124),(R Z6712 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R Z6877 u64 64),(R u65 Z67 65)⟩,⟨Z979,Z4532,Z7641,Z979⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5434,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩⟩,⟨⟨Z275,Z3672,Z7180,Z275⟩,⟨Z1144,(R Z4790 u84 84),(R Z7814 u64 64),Z1144⟩,⟨(R Z1817 u103 103),(R (R Z5606 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z3988 u84 84),Z7372,(R Z400 u80 80)⟩,⟨(R u29 Z1260 29),Z4969,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,(R (R Z5841 u62 62) u126 126),Z1963,Z1963⟩,⟨(R u56 Z2841 56),Z6560,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z565,(R Z4268 u84 84),(R (R Z7474 u16 16) u80 80),Z565⟩,⟨Z1419,Z5158,Z1419,Z1419⟩,⟨(R Z2157 u44 44),Z6080,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3089 124),Z6762,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R (R Z6944 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z998,Z4587,Z7673,Z998⟩,⟨(R (R Z1632 u16 16) u64 64),Z5463,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6295 u16 16) u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z294,Z3733,(R Z7214 u64 64),Z294⟩,⟨Z1175,(R (R Z4824 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u108 Z1846 108),Z5654,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2591 49),Z6442,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z471,Z4052,(R (R Z7411 u16 16) u80 80),Z471⟩,⟨Z1329,Z5007,Z1329,Z1329⟩,⟨(R u39 Z1990 39),Z5960,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2921 113),Z6596,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z607 108),Z4317,Z7496,(R u108 Z607 108)⟩,⟨(R u124 Z1458 124),(R Z5320 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6118,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3314 u120 120) u126 126),Z6819,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4416 u62 62) u126 126),(R Z7556 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5358 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6164,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z165,Z3564,(R (R Z7077 u16 16) u80 80),Z165⟩,⟨Z1091,(R (R Z4704 u62 62) u126 126),Z7728,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6331 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3826,(R (R Z7298 u16 16) u80 80),(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 Z1205 56),(R (R Z4896 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5715 u62 62) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R Z6492 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z4120,(R (R Z7434 u16 16) u80 80),Z508⟩,⟨Z1369,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1369,Z1369⟩,⟨(R u56 Z2044 56),Z6008,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3020 u60 60),Z6668,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z6843,(R u1 Z39 1)⟩,⟨Z929,Z4492,Z7607,Z929⟩,⟨(R u93 Z1531 93),(R Z5403 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z7110,(R u65 Z221 65)⟩,⟨Z1128,(R (R Z4749 u62 62) u126 126),Z7772,Z1128⟩,⟨Z1763,(R (R Z5575 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,Z7344,(R Z378 u16 16)⟩,⟨(R u56 Z1221 56),(R Z4943 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1942,(R (R Z5772 u62 62) u126 126),Z1942,Z1942⟩,⟨(R u56 Z2796 56),(R Z6532 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z541,Z4171,(R (R Z7455 u16 16) u80 80),Z541⟩,⟨Z1406,Z5126,Z1406,Z1406⟩,⟨(R Z2082 u120 120),Z6046,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3042,Z6719,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,Z6889,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R (R Z4548 u62 62) u126 126),Z7646,(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z5443,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6262,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3684,(R (R Z7189 u16 16) u80 80),Z282⟩,⟨Z1148,Z4800,(R Z7845 u64 64),Z1148⟩,⟨Z1822,Z5616,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4004,(R Z7394 u64 64),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),Z4978,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R (R Z5855 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u56 Z2847 56),(R Z6568 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z579,(R Z4276 u84 84),(R (R Z7479 u16 16) u80 80),Z579⟩,⟨Z1427,(R (R Z5176 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u108 Z2173 108),Z6088,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3093 124),Z6769,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z6974,(R u65 Z125 65)⟩,⟨Z1002,(R (R Z4614 u62 62) u126 126),(R Z7681 u64 64),Z1002⟩,⟨Z1645,Z5474,Z1645,Z1645⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z6302 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z298,Z3741,Z7242,Z298⟩,⟨Z1181,(R (R Z4836 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1850,(R (R Z5661 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6450,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z4071,(R (R Z7415 u16 16) u80 80),Z478⟩,⟨Z1342,Z5015,Z1342,Z1342⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z5972 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2934 113),Z6608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,Z7503,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5328 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2223 108),Z6126,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z6824,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4431,(R Z7566 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5368 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2286 108),Z6178,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z174,Z3585,Z7082,Z174⟩,⟨Z1107,(R (R Z4732 u62 62) u126 126),Z7736,Z1107⟩,⟨Z1730,Z5535,Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3842,(R (R Z7303 u16 16) u80 80),Z356⟩,⟨Z1209,Z4909,Z1209,Z1209⟩,⟨(R u109 Z1906 109),(R (R Z5723 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),Z6500,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z512,Z4131,(R (R Z7439 u16 16) u80 80),Z512⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2048,Z6016,Z2048,Z2048⟩,⟨(R Z3024 u60 60),Z6680,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R Z6855 u64 64),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R (R Z4508 u62 62) u126 126),Z7620,(R Z933 u84 84)⟩,⟨Z1553,(R Z5411 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2320 109),(R Z6232 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z247,Z3639,Z7148,Z247⟩,⟨Z1135,Z4757,(R Z7790 u64 64),Z1135⟩,⟨(R u39 Z1782 39),(R (R Z5586 u62 62) u126 126),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z383,Z3881,Z7353,Z383⟩,⟨Z1241,Z4952,Z1241,Z1241⟩,⟨Z1948,(R (R Z5788 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2828,Z6540,Z2828,Z2828⟩⟩,⟨⟨Z554,Z4187,(R (R Z7459 u16 16) u80 80),Z554⟩,⟨Z1410,Z5138,Z1410,Z1410⟩,⟨(R u109 Z2115 109),Z6056,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),Z6736,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R (R Z6934 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z990,Z4564,Z7652,Z990⟩,⟨(R u93 Z1594 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z6276,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z286,Z3708,(R (R Z7193 u16 16) u80 80),Z286⟩,⟨Z1160,Z4804,Z1160,Z1160⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R (R Z7401 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1307,Z4986,Z1307,Z1307⟩,⟨Z1973,Z5899,Z1973,Z1973⟩,⟨(R u56 Z2856 56),Z6580,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4292 u84 84),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨Z1442,(R (R Z5185 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2187,(R Z6098 u64 64),Z2187,Z2187⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z6778 u64 64),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R (R Z7038 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1006,Z4652,Z7692,Z1006⟩,⟨Z1654,Z5494,Z1654,Z1654⟩,⟨(R u108 Z2467 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,Z7251,(R u15 Z308 15)⟩,⟨Z1192,Z4849,Z1192,Z1192⟩,⟨Z1854,Z5671,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z4080,(R (R Z7421 u16 16) u80 80),Z491⟩,⟨Z1348,(R (R Z5040 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u39 Z2031 39),Z5980,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6616,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4341,(R Z7511 u64 64),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5335 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z3244,Z6795,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3260,Z6806,(R u1 Z8 1)⟩,⟨(R Z721 u80 80),Z4368,Z7522,(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5345 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6148,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z158,Z3528,(R (R Z7069 u16 16) u80 80),Z158⟩,⟨Z1015,(R (R Z4687 u62 62) u126 126),(R Z7711 u64 64),Z1015⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5508 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3765,Z7267,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1198,Z4859,Z1198,Z1198⟩,⟨(R u108 Z1859 108),Z5693,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2647 56),Z6472,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z499,Z4096,(R (R Z7426 u16 16) u80 80),Z499⟩,⟨Z1356,(R Z5073 u84 84),Z1356,Z1356⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5990,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),(R Z6628 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z6830,(R u65 Z31 65)⟩,⟨Z894,(R (R Z4462 u62 62) u126 126),Z7576,Z894⟩,⟨(R u29 Z1503 29),(R Z5377 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z6194,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3613,Z7089,Z189⟩,⟨Z1117,Z4738,(R Z7747 u64 64),Z1117⟩,⟨Z1750,Z5542,Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z365,Z3849,Z7320,Z365⟩,⟨(R u56 Z1214 56),(R (R Z4919 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1930,Z5738,Z1930,Z1930⟩,⟨(R Z2783 u120 120),Z6516,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z522,Z4140,(R (R Z7445 u16 16) u80 80),Z522⟩,⟨Z1391,(R (R Z5113 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2071,Z6032,Z2071,Z2071⟩,⟨(R u124 Z3031 124),(R Z6698 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z6869,(R u65 Z64 65)⟩,⟨Z959,Z4518,Z7634,Z959⟩,⟨(R u29 Z1564 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6246,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z267,Z3652,(R Z7166 u64 64),Z267⟩,⟨Z1140,(R Z4787 u84 84),Z7808,Z1140⟩,⟨(R Z1813 u103 103),Z5599,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6398 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z392,Z3886,Z7364,Z392⟩,⟨(R (R Z1252 u84 84) u120 120),Z4961,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),Z6554,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z562,(R Z4262 u84 84),(R (R Z7465 u16 16) u80 80),Z562⟩,⟨Z1415,(R (R Z5146 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6756,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R (R Z6940 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z995,(R (R Z4583 u62 62) u126 126),Z7661,Z995⟩,⟨(R (R Z1629 u16 16) u64 64),Z5458,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6288,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z291,Z3721,(R (R Z7200 u16 16) u80 80),Z291⟩,⟨Z1171,Z4816,Z1171,Z1171⟩,⟨(R Z1843 u44 44),(R (R Z5645 u62 62) u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z4048,(R (R Z7407 u16 16) u80 80),Z459⟩,⟨Z1323,(R (R Z5000 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u39 Z1984 39),Z5954,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6590,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4310 u84 84),Z7490,(R u108 Z601 108)⟩,⟨Z1451,(R Z5316 u84 84),Z1451,Z1451⟩,⟨Z2209,(R (R Z6110 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3297 124),Z6815,(R u65 Z19 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4413 u62 62) u126 126),Z7552,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1491 93),(R Z5353 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2279 108),Z6155,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z162,Z3540,(R (R Z7073 u16 16) u80 80),Z162⟩,⟨(R u93 Z1077 93),(R (R Z4701 u62 62) u126 126),(R Z7722 u64 64),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5519 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3794,(R Z7289 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨Z1202,(R (R Z4874 u62 62) u126 126),Z1202,Z1202⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6480,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,(R (R Z4116 u62 62) u126 126),(R (R Z7431 u16 16) u80 80),Z504⟩,⟨Z1360,(R Z5079 u84 84),Z1360,Z1360⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5998,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2999,Z6660,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z6835,(R u1 Z36 1)⟩,⟨Z908,Z4468,Z7584,Z908⟩,⟨(R u93 Z1527 93),(R Z5385 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z6204,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3617,(R Z7094 u64 64),(R Z193 u84 84)⟩,⟨Z1122,Z4742,(R Z7765 u64 64),Z1122⟩,⟨Z1760,Z5554,Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3856,Z7338,(R Z374 u16 16)⟩,⟨Z1218,(R Z4940 u84 84),Z1218,Z1218⟩,⟨Z1937,(R (R Z5752 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2787,Z6524,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z530 15),Z4156,(R (R Z7451 u16 16) u80 80),(R u15 Z530 15)⟩,⟨Z1400,Z5121,Z1400,Z1400⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6042 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z6713,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3430,(R Z6880 u64 64),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4545 u62 62) u126 126),(R Z7642 u64 64),Z980⟩,⟨(R u29 Z1568 29),Z5436,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3674,Z7182,Z276⟩,⟨Z1145,(R Z4793 u84 84),Z7833,Z1145⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3991,(R Z7376 u64 64),(R Z401 u80 80)⟩,⟨(R u29 Z1261 29),Z4973,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1965,Z5842,Z1965,Z1965⟩,⟨(R u56 Z2843 56),Z6562,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z567,(R Z4270 u84 84),(R (R Z7475 u16 16) u80 80),Z567⟩,⟨Z1421,Z5159,Z1421,Z1421⟩,⟨(R Z2158 u44 44),Z6082,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6763 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z999,Z4588,Z7674,Z999⟩,⟨Z1637,Z5464,Z1637,Z1637⟩,⟨Z2435,(R (R Z6296 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z295,Z3735,Z7216,Z295⟩,⟨Z1177,Z4825,Z1177,Z1177⟩,⟨Z1847,Z5656,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,(R Z4058 u84 84),(R (R Z7412 u16 16) u80 80),Z472⟩,⟨Z1335,(R (R Z5010 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u39 Z1993 39),Z5964,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2927 113),(R Z6598 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 Z611 108),Z4318,Z7498,(R u108 Z611 108)⟩,⟨(R Z1460 u84 84),(R Z5322 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2217 108),Z6120,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z6820,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4418,Z7558,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2283 108),(R Z6168 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z166,Z3575,(R (R Z7078 u16 16) u80 80),Z166⟩,⟨Z1095,(R (R Z4729 u62 62) u126 126),(R Z7729 u64 64),Z1095⟩,⟨Z1712,(R (R Z5530 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3829,(R (R Z7299 u16 16) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1206,(R (R Z4903 u62 62) u126 126),Z1206,Z1206⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5718,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2719 113),Z6494,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,(R Z4126 u84 84),(R (R Z7435 u16 16) u80 80),Z509⟩,⟨Z1370,Z5089,Z1370,Z1370⟩,⟨Z2045,Z6010,Z2045,Z2045⟩,⟨(R Z3021 u60 60),(R Z6672 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3366,(R Z6847 u64 64),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),(R (R Z4505 u62 62) u126 126),Z7608,(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z6220,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z7112,(R u65 Z227 65)⟩,⟨Z1132,(R Z4752 u84 84),(R Z7775 u64 64),Z1132⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,Z7345,(R Z379 u16 16)⟩,⟨Z1229,(R Z4947 u84 84),Z1229,Z1229⟩,⟨Z1943,(R (R Z5777 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6534,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z542,(R (R Z4182 u62 62) u126 126),(R (R Z7456 u16 16) u80 80),Z542⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,Z6723,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z6893,Z88⟩,⟨(R Z985 u84 84),Z4550,Z7647,(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),Z5444,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6264,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,Z3686,(R (R Z7190 u16 16) u80 80),Z283⟩,⟨Z1154,Z4801,Z1154,Z1154⟩,⟨Z1824,Z5618,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4008,(R (R Z7398 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z4979,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R (R Z5862 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u56 Z2850 56),Z6570,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4278 u84 84),(R (R Z7481 u16 16) u80 80),(R (R Z587 u16 16) u44 44)⟩,⟨Z1430,Z5178,Z1430,Z1430⟩,⟨(R u108 Z2176 108),Z6090,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6770,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7010,(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4615 u62 62) u126 126),(R Z7684 u64 64),Z1003⟩,⟨Z1647,(R (R Z5479 u62 62) u126 126),Z1647,Z1647⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6303 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z299,Z3756,(R Z7247 u64 64),Z299⟩,⟨Z1183,Z4838,Z1183,Z1183⟩,⟨Z1851,Z5662,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6452,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,Z4072,(R (R Z7417 u16 16) u80 80),Z483⟩,⟨Z1344,(R (R Z5019 u62 62) u126 126),Z1344,Z1344⟩,⟨(R (R u39 Z2001 39) u47 47),Z5974,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,Z6610,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,Z7506,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),(R Z5329 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2224 108),Z6128,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,Z6825,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4432,Z7567,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6180,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z178,Z3589,Z7083,Z178⟩,⟨Z1108,Z4733,(R Z7740 u64 64),Z1108⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3843,(R (R Z7305 u16 16) u80 80),Z357⟩,⟨(R u56 Z1210 56),Z4910,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1917 109),Z5724,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6502,Z2770,Z2770⟩⟩,⟨⟨(R u15 Z513 15),Z4132,(R (R Z7440 u16 16) u80 80),(R u15 Z513 15)⟩,⟨Z1381,Z5095,Z1381,Z1381⟩,⟨(R u56 Z2049 56),Z6020,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3026 124),(R Z6688 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,Z6857,(R u1 Z44 1)⟩,⟨Z934,Z4510,(R Z7622 u64 64),Z934⟩,⟨(R u29 Z1554 29),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z256,Z3641,(R Z7151 u64 64),Z256⟩,⟨Z1136,Z4761,(R Z7793 u64 64),Z1136⟩,⟨(R u39 Z1783 39),Z5593,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3882,Z7354,Z385⟩,⟨(R Z1248 u84 84),Z4954,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1951,Z5796,Z1951,Z1951⟩,⟨Z2831,Z6546,Z2831,Z2831⟩⟩,⟨⟨Z558,Z4188,(R (R (R Z7460 u16 16) u64 64) u80 80),Z558⟩,⟨Z1411,Z5139,Z1411,Z1411⟩,⟨(R u109 Z2116 109),Z6060,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6740,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R (R Z6935 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z991,Z4567,Z7654,Z991⟩,⟨(R Z1604 u79 79),Z5453,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2359 109),Z6278,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3710,(R (R Z7194 u16 16) u80 80),Z287⟩,⟨Z1165,(R (R Z4811 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1831,(R (R Z5636 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4042 u62 62) u126 126),(R (R Z7402 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1311,(R (R Z4989 u62 62) u126 126),Z1311,Z1311⟩,⟨Z1974,Z5907,Z1974,Z1974⟩,⟨(R u56 Z2859 56),Z6582,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z593,(R Z4294 u84 84),(R (R Z7486 u16 16) u80 80),Z593⟩,⟨(R u124 Z1443 124),(R (R Z5192 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2189,(R Z6100 u64 64),Z2189,Z2189⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R (R Z7053 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1007,(R (R Z4666 u62 62) u126 126),Z7699,Z1007⟩,⟨(R Z1655 u80 80),(R (R Z5497 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2472 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3761,Z7252,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1193,Z4850,Z1193,Z1193⟩,⟨(R u108 Z1855 108),Z5674,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,Z4083,(R (R (R Z7422 u16 16) u64 64) u80 80),Z495⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z5982,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2970 u60 60),Z6618,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z714,(R (R Z4362 u62 62) u126 126),Z7513,Z714⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 Z2269 108),Z6136,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3246,Z6800,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3261,Z6807,(R u1 Z14 1)⟩,⟨Z722,Z4378,Z7533,Z722⟩,⟨(R u93 Z1488 93),(R Z5347 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2275 108),Z6150,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z159,Z3531,(R (R Z7070 u16 16) u80 80),Z159⟩,⟨(R u29 Z1044 29),(R (R Z4688 u62 62) u126 126),Z7718,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z329,Z3773,(R Z7271 u64 64),Z329⟩,⟨Z1199,Z4863,Z1199,Z1199⟩,⟨Z1860,(R (R Z5696 u62 62) u126 126),Z1860,Z1860⟩,⟨(R Z2652 u60 60),Z6474,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z501,Z4100,(R (R Z7428 u16 16) u80 80),Z501⟩,⟨Z1357,(R Z5074 u84 84),Z1357,Z1357⟩,⟨(R u39 Z2037 39),Z5992,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2987 124),Z6654,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z6831,(R u65 Z32 65)⟩,⟨Z901,(R (R Z4463 u62 62) u126 126),(R Z7577 u64 64),Z901⟩,⟨(R u29 Z1505 29),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3614,Z7090,(R Z190 u84 84)⟩,⟨Z1118,Z4739,Z7754,Z1118⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z366,Z3850,Z7321,Z366⟩,⟨Z1215,Z4920,Z1215,Z1215⟩,⟨Z1931,(R (R Z5741 u62 62) u126 126),Z1931,Z1931⟩,⟨(R (R Z2784 u120 120) u126 126),Z6518,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R (R Z7447 u16 16) u80 80),(R u15 Z524 15)⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨Z2074,Z6034,Z2074,Z2074⟩,⟨(R u124 Z3032 124),(R Z6700 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R Z6873 u64 64),(R u65 Z65 65)⟩,⟨Z960,Z4520,Z7637,Z960⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5430,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2326 109),Z6248,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,Z3653,(R Z7169 u64 64),Z268⟩,⟨Z1142,(R Z4788 u84 84),Z7809,Z1142⟩,⟨(R Z1814 u103 103),Z5602,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z395,Z3979,(R Z7369 u64 64),Z395⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4964 u62 62) u126 126),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1961,(R (R Z5809 u62 62) u126 126),Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u120 120),Z6556,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4264 u84 84),(R (R Z7466 u16 16) u80 80),(R Z563 u79 79)⟩,⟨Z1416,Z5150,Z1416,Z1416⟩,⟨Z2144,Z6072,Z2144,Z2144⟩,⟨(R u124 Z3087 124),Z6758,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R (R Z6941 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z996,(R (R Z4584 u62 62) u126 126),Z7662,Z996⟩,⟨(R (R Z1630 u16 16) u64 64),Z5459,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),(R Z6292 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z292,Z3722,(R (R (R Z7201 u16 16) u64 64) u80 80),Z292⟩,⟨Z1172,Z4817,Z1172,Z1172⟩,⟨(R Z1844 u44 44),Z5646,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z460,Z4050,(R (R Z7409 u16 16) u80 80),Z460⟩,⟨Z1327,Z5002,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z5956,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6592,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z605,Z4314,Z7492,Z605⟩,⟨(R u124 Z1452 124),(R Z5317 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6112 u16 16) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3300,(R Z6817 u64 64),(R u65 Z20 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4414 u62 62) u126 126),Z7553,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1492 93),(R Z5354 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6156,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z163,Z3542,(R (R Z7074 u16 16) u80 80),Z163⟩,⟨(R u93 Z1082 93),(R (R Z4702 u62 62) u126 126),Z7723,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3799,(R Z7292 u64 64),(R Z349 u103 103)⟩,⟨Z1203,(R (R Z4887 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u108 Z1864 108),(R (R Z5707 u62 62) u126 126),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2693 49),Z6486,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z506,Z4118,(R (R Z7432 u16 16) u80 80),Z506⟩,⟨Z1362,(R Z5081 u84 84),Z1362,Z1362⟩,⟨Z2041,Z6000,Z2041,Z2041⟩,⟨Z3011,Z6664,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,(R Z6838 u64 64),(R u1 Z37 1)⟩,⟨Z926,Z4475,Z7585,Z926⟩,⟨(R u93 Z1528 93),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R Z7106 u64 64),(R u1 Z195 1)⟩,⟨Z1124,Z4744,Z7770,Z1124⟩,⟨Z1761,(R (R Z5557 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2522,Z6360,Z2522,Z2522⟩⟩,⟨⟨Z376,Z3857,Z7341,Z376⟩,⟨(R u56 Z1219 56),(R Z4941 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1940,(R (R Z5759 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6528,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u15 Z531 15),Z4164,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u15 Z531 15)⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6043 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3037,Z6714,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z6886 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z981,(R (R Z4546 u62 62) u126 126),Z7643,Z981⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5438,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3675,(R Z7187 u64 64),Z277⟩,⟨Z1146,(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z7836 u64 64),Z1146⟩,⟨Z1819,Z5612,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z402,Z3992,Z7383,Z402⟩,⟨(R u93 Z1281 93),Z4974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R (R Z5845 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u56 Z2844 56),Z6564,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z568,(R Z4274 u84 84),(R (R Z7477 u16 16) u80 80),Z568⟩,⟨Z1424,(R (R Z5163 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u108 Z2164 108),Z6084,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3091 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z6950,(R u65 Z117 65)⟩,⟨Z1000,Z4595,(R Z7677 u64 64),Z1000⟩,⟨Z1641,Z5468,Z1641,Z1641⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6298 u16 16) u80 80),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z296,Z3737,(R Z7237 u64 64),Z296⟩,⟨Z1179,Z4827,Z1179,Z1179⟩,⟨Z1848,Z5657,Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R Z6446 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,(R Z4060 u84 84),(R (R Z7413 u16 16) u80 80),Z475⟩,⟨Z1336,Z5011,Z1336,Z1336⟩,⟨(R u39 Z1996 39),Z5968,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),(R Z6600 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4322,(R Z7500 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2219 108),Z6122,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3211,(R (R Z6789 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z6821,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4420,(R Z7560 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5363 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z167,Z3581,(R (R Z7080 u16 16) u80 80),Z167⟩,⟨Z1096,(R (R Z4730 u62 62) u126 126),(R Z7732 u64 64),Z1096⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3830,(R (R Z7301 u16 16) u80 80),Z353⟩,⟨Z1207,(R Z4905 u84 84),Z1207,Z1207⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5719,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2720 113),Z6496,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,(R Z4128 u84 84),(R (R Z7436 u16 16) u80 80),Z510⟩,⟨Z1374,Z5090,Z1374,Z1374⟩,⟨(R u56 Z2046 56),Z6012,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z3022 u60 60),Z6674,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z6848,(R u1 Z41 1)⟩,⟨(R Z931 u84 84),(R (R Z4506 u62 62) u126 126),(R Z7611 u64 64),(R Z931 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5407 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z6222,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R Z7117 u64 64),(R u65 Z233 65)⟩,⟨Z1133,Z4753,Z7782,Z1133⟩,⟨(R u39 Z1770 39),(R (R Z5579 u62 62) u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z380,Z3875,Z7349,Z380⟩,⟨Z1230,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1230,Z1230⟩,⟨Z1945,(R (R Z5781 u62 62) u126 126),Z1945,Z1945⟩,⟨(R u39 Z2801 39),Z6536,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z546,(R (R Z4183 u62 62) u126 126),(R (R Z7457 u16 16) u80 80),Z546⟩,⟨Z1408,(R (R Z5136 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2095 45),Z6052,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3044,Z6731,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R (R Z6932 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),Z4552,Z7648,(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,Z3688,(R (R Z7191 u16 16) u80 80),Z284⟩,⟨Z1155,Z4802,Z1155,Z1155⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z4012,(R (R Z7399 u16 16) u80 80),Z406⟩,⟨(R u93 Z1293 93),Z4981,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,(R (R Z5868 u62 62) u126 126),Z1971,Z1971⟩,⟨(R u56 Z2852 56),Z6572,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4280 u84 84),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1437 u60 60),(R (R Z5181 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2177 108),Z6092,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6771,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7022,(R u65 Z127 65)⟩,⟨Z1004,(R (R Z4616 u62 62) u126 126),Z7689,Z1004⟩,⟨Z1650,Z5488,Z1650,Z1650⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z6304 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z300,Z3758,Z7248,Z300⟩,⟨Z1184,Z4839,Z1184,Z1184⟩,⟨(R u108 Z1852 108),Z5666,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z4075,(R (R Z7418 u16 16) u80 80),Z486⟩,⟨Z1345,Z5020,Z1345,Z1345⟩,⟨(R (R u39 Z2002 39) u47 47),Z5976,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2946,Z6612,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4334,Z7507,Z671⟩,⟨(R u29 Z1474 29),(R Z5330 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2225 108),Z6130,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3237 u47 47),Z6793,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,Z6826,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4442,Z7569,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R Z5373 u84 84),Z1500,Z1500⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6182,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z180,Z3591,Z7084,Z180⟩,⟨Z1111,(R Z4735 u84 84),Z7742,Z1111⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z359,Z3845,(R (R (R Z7306 u16 16) u64 64) u80 80),Z359⟩,⟨(R u56 Z1211 56),Z4911,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1920 u103 103),Z5732,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6504,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z517 15),Z4134,(R (R Z7442 u16 16) u80 80),(R u15 Z517 15)⟩,⟨Z1383,(R (R Z5100 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u56 Z2050 56),Z6024,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3028 124),Z6692,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,Z6858,(R u1 Z45 1)⟩,⟨Z936,Z4511,Z7623,Z936⟩,⟨(R u29 Z1555 29),Z5419,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z261,Z3642,Z7158,Z261⟩,⟨Z1137,(R (R Z4766 u62 62) u126 126),Z7803,Z1137⟩,⟨Z1789,(R (R Z5596 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z386,Z3883,Z7356,Z386⟩,⟨(R (R Z1249 u84 84) u120 120),Z4955,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1953,(R (R Z5800 u62 62) u126 126),Z1953,Z1953⟩,⟨(R (R Z2834 u103 103) u120 120),Z6548,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4254 u84 84),(R (R Z7462 u16 16) u80 80),(R Z559 u79 79)⟩,⟨Z1412,Z5141,Z1412,Z1412⟩,⟨(R u109 Z2121 109),Z6062,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R (R Z6936 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z992,Z4568,Z7655,Z992⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6280,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z288,Z3716,(R (R Z7196 u16 16) u80 80),Z288⟩,⟨Z1167,Z4813,Z1167,Z1167⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4043 u62 62) u126 126),(R (R Z7403 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1315,Z4990,Z1315,Z1315⟩,⟨Z1975,Z5915,Z1975,Z1975⟩,⟨(R (R u56 Z2862 56) u64 64),Z6584,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z4306 u62 62) u84 84) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u108 Z595 108)⟩,⟨Z1445,(R Z5313 u84 84),Z1445,Z1445⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R u124 Z3100 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7054,Z139⟩,⟨Z1008,(R (R Z4667 u62 62) u126 126),Z7706,Z1008⟩,⟨(R Z1656 u80 80),Z5498,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2473 108),(R (R Z6311 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u39 Z310 39),Z3762,Z7257,(R u39 Z310 39)⟩,⟨Z1195,Z4852,Z1195,Z1195⟩,⟨Z1856,(R (R Z5678 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,Z4084,(R (R Z7423 u16 16) u80 80),Z496⟩,⟨Z1353,(R (R Z5045 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5984,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6620,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4363 u62 62) u126 126),Z7516,(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5339 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2270 108),Z6138,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3257,Z6801,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3263,Z6812,(R u1 Z16 1)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4382,Z7535,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6152,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z160,Z3536,(R (R Z7071 u16 16) u80 80),Z160⟩,⟨(R u93 Z1070 93),Z4691,Z7719,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z332,Z3774,Z7278,Z332⟩,⟨Z1200,(R (R Z4866 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u108 Z1861 108),Z5697,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z2662 124),Z6476,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,(R (R Z4114 u62 62) u126 126),(R (R Z7429 u16 16) u80 80),Z502⟩,⟨Z1358,(R Z5075 u84 84),Z1358,Z1358⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5994,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2988 124),Z6656,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z6833,(R u65 Z34 65)⟩,⟨Z906,(R (R Z4464 u62 62) u126 126),Z7582,Z906⟩,⟨(R u29 Z1506 29),(R Z5381 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2309 45),Z6200,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3615,Z7091,(R Z191 u84 84)⟩,⟨Z1119,Z4740,(R Z7758 u64 64),Z1119⟩,⟨Z1757,(R (R Z5549 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z369,Z3852,Z7327,Z369⟩,⟨(R u56 Z1216 56),(R Z4938 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1934,Z5742,Z1934,Z1934⟩,⟨(R Z2785 u126 126),Z6520,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u15 Z525 15),Z4147,(R (R Z7448 u16 16) u80 80),(R u15 Z525 15)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R (R Z2077 u103 103) u120 120),Z6038,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3033 124),Z6704,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3422,Z6874,(R u65 Z66 65)⟩,⟨Z962,Z4528,Z7638,Z962⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z6250,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z270,Z3656,(R (R Z7173 u16 16) u80 80),Z270⟩,⟨Z1143,(R Z4789 u84 84),(R Z7811 u64 64),Z1143⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z398,(R Z3986 u84 84),Z7371,Z398⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,(R (R Z5816 u62 62) u126 126),Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z6558,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4265 u84 84),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z564 u79 79)⟩,⟨Z1418,(R (R Z5155 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6760,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R (R Z6942 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z997,Z4586,Z7663,Z997⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5462 u62 62) u126 126),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3724,Z7204,Z293⟩,⟨Z1173,Z4819,Z1173,Z1173⟩,⟨Z1845,(R (R Z5652 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,Z4051,(R (R (R Z7410 u16 16) u64 64) u80 80),Z465⟩,⟨Z1328,Z5006,Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z5958,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),Z6594,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z606 108),Z4316,Z7495,(R u108 Z606 108)⟩,⟨(R u124 Z1455 124),(R Z5318 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6114,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6785 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3309 124),Z6818,(R u65 Z21 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4415 u62 62) u126 126),Z7554,(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1493 93),(R Z5357 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2281 108),Z6162,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z164,Z3543,(R (R Z7076 u16 16) u80 80),Z164⟩,⟨(R u93 Z1083 93),(R (R Z4703 u62 62) u126 126),(R Z7726 u64 64),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3823,(R (R Z7296 u16 16) u80 80),(R (R Z350 u79 79) u103 103)⟩,⟨Z1204,(R (R Z4892 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1867,Z5710,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z6490 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z4119,(R (R (R Z7433 u16 16) u64 64) u80 80),Z507⟩,⟨Z1368,(R Z5083 u84 84),Z1368,Z1368⟩,⟨(R u56 Z2042 56),Z6006,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z6840,(R u1 Z38 1)⟩,⟨Z927,Z4488,(R Z7587 u64 64),Z927⟩,⟨(R u93 Z1529 93),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3619,Z7107,(R Z218 u13 13)⟩,⟨Z1125,Z4745,Z7771,Z1125⟩,⟨Z1762,(R (R Z5570 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3861,(R Z7342 u64 64),(R Z377 u16 16)⟩,⟨(R u56 Z1220 56),(R Z4942 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1941,Z5760,Z1941,Z1941⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6530 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z536,Z4167,(R (R Z7453 u16 16) u80 80),Z536⟩,⟨Z1405,(R (R Z5125 u62 62) u126 126),Z1405,Z1405⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6044 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3038,(R (R Z6716 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z6887,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),(R (R Z4547 u62 62) u126 126),Z7644,(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z6260,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3680,(R (R Z7188 u16 16) u80 80),Z281⟩,⟨Z1147,Z4799,(R Z7839 u64 64),Z1147⟩,⟨Z1821,(R (R Z5615 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3994,(R Z7391 u64 64),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z4977 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,(R (R Z5852 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u56 Z2846 56),(R Z6566 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z573,(R Z4275 u84 84),(R (R (R Z7478 u16 16) u64 64) u80 80),Z573⟩,⟨Z1425,Z5172,Z1425,Z1425⟩,⟨(R u108 Z2166 108),Z6086,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6768,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z6951,(R u65 Z118 65)⟩,⟨Z1001,Z4596,Z7678,Z1001⟩,⟨Z1643,(R (R Z5471 u62 62) u126 126),Z1643,Z1643⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R Z6300 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨Z297,Z3738,Z7240,Z297⟩,⟨Z1180,Z4831,Z1180,Z1180⟩,⟨(R u108 Z1849 108),Z5658,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2604 113),(R Z6448 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,Z4062,(R (R Z7414 u16 16) u80 80),Z476⟩,⟨Z1341,Z5014,Z1341,Z1341⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z5970 u16 16) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2933 113),Z6606,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4324,Z7501,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5326 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2220 108),Z6124,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6790 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z6823,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4424,(R Z7563 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5367 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6176 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z172,Z3582,(R (R (R Z7081 u16 16) u64 64) u80 80),Z172⟩,⟨Z1106,(R (R Z4731 u62 62) u126 126),Z7733,Z1106⟩,⟨Z1729,Z5533,Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z354,Z3831,(R (R Z7302 u16 16) u80 80),Z354⟩,⟨(R u56 Z1208 56),Z4908,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1905 109),Z5720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨Z511,Z4130,(R (R Z7438 u16 16) u80 80),Z511⟩,⟨Z1377,Z5091,Z1377,Z1377⟩,⟨(R u56 Z2047 56),Z6014,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3023 u60 60),Z6676,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,Z6851,(R u1 Z42 1)⟩,⟨(R Z932 u84 84),(R (R Z4507 u62 62) u126 126),Z7618,(R Z932 u84 84)⟩,⟨(R Z1552 u126 126),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z244,Z3635,Z7137,Z244⟩,⟨Z1134,Z4755,(R Z7786 u64 64),Z1134⟩,⟨Z1774,Z5580,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z382,Z3880,(R Z7352 u64 64),Z382⟩,⟨Z1235,(R Z4951 u84 84),Z1235,Z1235⟩,⟨Z1946,Z5782,Z1946,Z1946⟩,⟨(R u39 Z2807 39),Z6538,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z548,(R (R Z4184 u62 62) u126 126),(R (R Z7458 u16 16) u80 80),Z548⟩,⟨Z1409,Z5137,Z1409,Z1409⟩,⟨(R u45 Z2096 45),Z6054,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3051,(R (R Z6733 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R (R Z6933 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z988,Z4556,(R Z7651 u64 64),Z988⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6272,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z285,Z3707,(R (R Z7192 u16 16) u80 80),Z285⟩,⟨Z1158,Z4803,Z1158,Z1158⟩,⟨Z1828,(R (R Z5623 u62 62) u126 126),Z1828,Z1828⟩,⟨Z2575,Z6420,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z4016,(R (R Z7400 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1304,Z4985,Z1304,Z1304⟩,⟨Z1972,Z5879,Z1972,Z1972⟩,⟨(R u56 Z2853 56),Z6578,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4288 u84 84),(R (R Z7484 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨Z1440,Z5182,Z1440,Z1440⟩,⟨Z2182,Z6094,Z2182,Z2182⟩,⟨(R u124 Z3096 124),Z6773,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,(R Z7030 u64 64),(R u65 Z128 65)⟩,⟨Z1005,Z4619,Z7691,Z1005⟩,⟨(R Z1653 u80 80),(R (R Z5492 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2466 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u15 Z302 15),Z3759,Z7249,(R u15 Z302 15)⟩,⟨Z1187,(R (R Z4847 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u108 Z1853 108),(R (R Z5670 u62 62) u126 126),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z4076,(R (R Z7419 u16 16) u80 80),Z488⟩,⟨Z1347,(R (R Z5027 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R (R Z2968 u60 60) u62 62),Z6614,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4336,Z7509,(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5331 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2231,Z6132,Z2231,Z2231⟩,⟨Z3242,Z6794,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,(R Z6828 u64 64),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4444,Z7572,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5375 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2290 108),Z6186,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z185,Z3594,Z7085,Z185⟩,⟨Z1114,Z4736,Z7743,Z1114⟩,⟨Z1737,(R (R Z5540 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,Z3847,Z7309,Z360⟩,⟨Z1212,Z4915,Z1212,Z1212⟩,⟨Z1924,(R (R Z5736 u62 62) u126 126),Z1924,Z1924⟩,⟨(R (R Z2781 u120 120) u126 126),Z6510,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4135,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u15 Z518 15)⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2067,(R Z6028 u64 64),Z2067,Z2067⟩,⟨(R u124 Z3029 124),Z6694,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,Z6859,(R u65 Z62 65)⟩,⟨Z941,Z4512,(R Z7626 u64 64),Z941⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5420,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z262,Z3644,(R Z7162 u64 64),Z262⟩,⟨Z1138,(R Z4784 u84 84),Z7804,Z1138⟩,⟨Z1811,Z5597,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z6390,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z389,Z3884,(R Z7361 u64 64),Z389⟩,⟨(R (R Z1250 u84 84) u120 120),Z4957,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1954,Z5801,Z1954,Z1954⟩,⟨(R Z2835 u120 120),Z6550,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4256 u84 84),(R (R Z7463 u16 16) u80 80),(R Z560 u79 79)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6754,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R (R Z6937 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z993,(R (R Z4581 u62 62) u126 126),Z7656,Z993⟩,⟨(R Z1627 u16 16),Z5455,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2362 109),Z6282,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z289,Z3718,(R (R Z7197 u16 16) u80 80),Z289⟩,⟨Z1169,Z4814,Z1169,Z1169⟩,⟨Z1837,(R (R Z5641 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4044 u62 62) u126 126),(R (R Z7405 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨Z1976,Z5939,Z1976,Z1976⟩,⟨(R u56 Z2863 56),Z6586,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z599,(R (R (R Z4307 u62 62) u84 84) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),Z599⟩,⟨(R u124 Z1446 124),(R Z5314 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2204,Z6106,Z2204,Z2204⟩,⟨Z3105,(R (R Z6781 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z7057,Z141⟩,⟨Z1009,(R (R Z4668 u62 62) u126 126),Z7707,Z1009⟩,⟨(R Z1657 u80 80),(R (R Z5501 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2478 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3763,Z7259,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1196,(R (R Z4857 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1857,Z5679,Z1857,Z1857⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨Z497,Z4086,(R (R Z7424 u16 16) u80 80),Z497⟩,⟨Z1354,(R (R Z5049 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u39 Z2034 39),Z5986,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2975 124),Z6622,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4364 u62 62) u126 126),Z7517,(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5340 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6140,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3258,Z6803,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38783 ok38783)
