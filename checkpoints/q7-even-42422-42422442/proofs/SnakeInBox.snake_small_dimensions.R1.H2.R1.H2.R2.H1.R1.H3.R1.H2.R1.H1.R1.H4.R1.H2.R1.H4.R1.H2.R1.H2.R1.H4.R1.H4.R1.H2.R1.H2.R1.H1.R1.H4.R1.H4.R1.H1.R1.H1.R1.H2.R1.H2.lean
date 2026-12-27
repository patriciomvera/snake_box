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
private def s21970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307492667850806) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 7527136368864564609070) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052438445024641036) (lf 135255903092846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 15906480301)) (node (node (lf 110511187370119) (lf 8264952076524132401176) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864341) (lf 10403102742) (lf 64325255864341) (lf 64325255864341)) (lf 103366625961301253300994070) (lf 16510730462)) (node (node (lf 117108257235091) (lf 7896125283639350624284) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 78074720927756) (lf 516157) (lf 516157)) (lf 1827019) (lf 3424567)) (node (node (lf 119309428007049) (lf 963865983540641832) (lf 119309428007049) (lf 119309428007049)) (node (lf 1614019) (lf 936849887495389204) (lf 1614019) (lf 1614019)) (lf 8929278100447367282850) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754990112838) (lf 936857587298123844) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 1941737)) (node (node (lf 5167751181) (lf 8265096191712208519192) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 1107994368239648838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061472918) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 6420241643651337650206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 127552744914956) (lf 1564843) (lf 1564843)) (lf 14832738461) (lf 3547567)) (node (node (lf 846763051944411276) (lf 12885426216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 8560181045397803286550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845) (lf 878301993096364056))) (node (node (node (lf 11074117765) (lf 711652306692849688) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 8265060179407863906358) (lf 61026049777679) (lf 61026049777679)) (lf 8929188018558074372242) (lf 16443662517)) (node (node (lf 385039) (lf 810733698323644444) (lf 385039) (lf 385039)) (node (lf 101717107859607) (lf 936831194992132104) (lf 101717107859607) (lf 101717107859607)) (lf 14564384981) (lf 3391773)) (node (node (lf 100615985488019) (lf 7084360459103108497438) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 91268994875406) (lf 12685058205) (lf 12685058205)) (lf 12987084341976450695256) (lf 3375445)) (node (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 127554489745446) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 1008889885857480728) (lf 13355786375) (lf 13355786375)) (node (lf 1433773) (lf 7822338331533634011208) (lf 1433773) (lf 1433773)) (lf 134705007206597) (lf 16577781943)) (node (node (lf 1204243) (lf 7527055294175667142684) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 7305793433487435923464) (lf 35737953542185) (lf 35737953542185)) (lf 8265118743802991411352) (lf 3162407)) (node (node (lf 48932092846103) (lf 109961766567966) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564855) (lf 7305739393590442262542) (lf 1564855) (lf 1564855)) (lf 942181) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 118760544075846) (lf 119310502109321) (lf 119310502109321)) (lf 1908937) (lf 107213926793256)))) (node (node (node (node (lf 1106053) (lf 900827140743299136) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 7527172397661583638574) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 7969885242734605287460) (lf 112713566560397) (lf 112713566560397)) (lf 1648378493627318318)) (node (node (lf 109960357789828) (lf 7822239225953552613400) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 13154607172) (lf 101716973740197) (lf 101716973740197)) (lf 135804250415315) (lf 135255903944894)) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 1007677) (lf 936826797213990924) (lf 1007677) (lf 1007677)) (lf 1810525) (lf 3178809)) (node (node (lf 972878684850651272) (lf 954862082686615592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 101165136543766) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3277173))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 8265096207105371308084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920488879004368910) (lf 1044949475913433156) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 7986913395)) (node (node (lf 95118293049477) (lf 711654505716105244) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 7305541231908302716936) (lf 31339772796967) (lf 31339772796967)) (lf 48934106603593) (lf 3375377)) (node (node (lf 47830836387863) (lf 7527046288075924013086) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 936849886958518284) (lf 1400987) (lf 1400987)) (lf 6510338079) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 1008918473160097832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 91270471270436) (lf 118210990497927) (lf 118210990497927)) (lf 1892455) (lf 918817891968114712))) (node (node (node (lf 13221798021) (lf 7084261376612771282968) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 123157516910646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 64327403610133) (lf 16443416757)) (node (node (lf 96217938911367) (lf 954848888546983964) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 101164197019656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564384969) (lf 3359007)) (node (node (lf 6715326495144419672198) (lf 7084369466302363254814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 13959806990) (lf 4362592311) (lf 4362592311)) (lf 1585337444088922200) (lf 3408215)) (node (node (lf 1368227) (lf 98967589650476) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 11141120038) (lf 57730333745161) (lf 57730333745161)) (lf 1908841) (lf 783713201077731358))) (node (node (node (lf 11208417415) (lf 7895981166252251250712) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (lf 8117540287063797563540) (lf 16577798329)) (node (node (lf 14161191059) (lf 6715425576528734748700) (lf 14161191059) (lf 14161191059)) (node (lf 11511025036863824265240) (lf 936857583271591944) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1007709) (lf 3391789)) (node (node (lf 48932092846089) (lf 8265096195010743402526) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 7969885230639977381902) (lf 1581121) (lf 1581121)) (lf 876611) (lf 3514795)) (node (node (lf 30239724216359) (lf 117659287601196) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 13288603718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1071986469458493610) (lf 1335336)))) (node (node (node (node (lf 1138823) (lf 918844280247222339) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 116559910174766) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793800333) (lf 7969822193439333613606) (lf 121509793800333) (lf 121509793800333)) (lf 16040911023)) (node (node (lf 9597722763) (lf 7822284261949826400280) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 16510050422) (lf 101716973625493) (lf 101716973625493)) (lf 118211661586583) (lf 3285391)) (node (node (lf 99516339626117) (lf 783713199668396062) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 7305577262904345001996) (lf 417835) (lf 417835)) (lf 6241820749) (lf 3506491)) (node (node (lf 1302683) (lf 918834384642424872) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 127553416003606) (lf 117111747322053) (lf 117111747322053)) (lf 7852564549) (lf 3219847))) (node (node (node (lf 2483200005) (lf 5829873772398985314328) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 7379562420672666271798) (lf 11611234445) (lf 11611234445)) (node (lf 123159329734856) (lf 1044949476047650886) (lf 123159329734856) (lf 123159329734856)) (lf 16577880243)) (node (node (lf 774704907278172292) (lf 7084261378811794538524) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 78074452492296) (lf 65424633159703) (lf 65424633159703)) (lf 48934106505241) (lf 3522833)) (node (node (lf 87421443301523) (lf 6641611579735509680158) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575901) (lf 81373390077966) (lf 4362575901) (lf 4362575901)) (lf 15101321431) (lf 3457353)) (node (node (lf 10551960982613777399830) (lf 14227767336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486466154191170060422) (lf 127554355527716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047274535) (lf 711654507528044572))) (node (node (node (lf 2617319431) (lf 86871619387416) (lf 2617319431) (lf 2617319431)) (node (lf 12819226791) (lf 8265060184905422045248) (lf 12819226791) (lf 12819226791)) (lf 119311307530437) (lf 2023667)) (node (node (lf 95668115988618) (lf 6641602571436743295004) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 118756383326216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622493337) (lf 3490079)) (node (node (lf 7896026205551489900678) (lf 8264961087021922041886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 130851414065166) (lf 4228309023) (lf 4228309023)) (lf 1013431976714764496) (lf 3539287)) (node (node (lf 29140078370853) (lf 7822239236948668891180) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 135252279214136) (lf 110514274869385) (lf 110514274869385)) (lf 13282128667113555558440) (lf 900806791725080606))) (node (node (node (lf 1677795335) (lf 7822203197156533583896) (lf 1677795335) (lf 1677795335)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834291348) (lf 15638143161)) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 9076689871766028861448) (lf 106115288719513) (lf 106115288719513)) (lf 1007691) (lf 3408175)) (node (node (lf 84122774184073) (lf 783720896249823272) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865320508) (lf 82473304375316) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1990885) (lf 3178857)) (node (node (lf 819750800901554310) (lf 98967723868206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443753096) (lf 16510484598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429720636300764741676) (lf 11543273516)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8264961099116549947444) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 936856486981173304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958125)) (node (node (lf 7453250302387237781643) (lf 7822320290746845429784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 828753599156125734) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571270) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 918821190502776862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 101164465455116) (lf 1548467) (lf 1548467)) (lf 15101305037) (lf 3440961)) (node (node (lf 10478020865789331144716) (lf 918839882200645672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670172896167502018) (lf 10067378198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241477) (lf 3211649))) (node (node (node (lf 10000343173) (lf 6715317487938654404632) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (node (lf 16309199059) (lf 9003056051943247773766) (lf 16309199059) (lf 16309199059)) (lf 1675403390463148084)) (node (node (lf 918828892453707908) (lf 8264852999531353325596) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104703966975552176150) (lf 7969660047360073564168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53332287234073) (lf 3408153)) (node (node (lf 118208171548823) (lf 7822203200455068467230) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 7969669057857863204878) (lf 12953559221) (lf 12953559221)) (lf 14967038111) (lf 3408207)) (node (node (lf 855771350710796430) (lf 6715398563727063498796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 107763280150566) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463) (lf 900805692213452828))) (node (node (node (lf 4765048839) (lf 819738698689347608) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 116561118134336) (lf 131403384971431) (lf 131403384971431)) (lf 121510599237829) (lf 2023639)) (node (node (lf 149534520999944) (lf 7895981168451274506268) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339772813337) (lf 738665114269679624) (lf 31339772813337) (lf 31339772813337)) (lf 15101272265) (lf 3227941)) (node (node (lf 31337759301653) (lf 7822284265248361283614) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575583) (lf 7305649321597894688782) (lf 12953575583) (lf 12953575583)) (lf 123709958062288) (lf 3440987)) (node (node (lf 99517413499013) (lf 8265006130714777223212) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125705) (lf 118760409858116) (lf 119310502125705) (lf 119310502125705)) (lf 15638257865) (lf 963877533244899358))) (node (node (node (lf 4899151881) (lf 6715425574329711493144) (lf 4899151881) (lf 4899151881)) (node (lf 8929043885775664726162) (lf 10403020812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 65426915254295) (lf 1108019664322756792)) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 8560262102494514708488) (lf 12953526453) (lf 12953526453)) (lf 1810643) (lf 3522863)) (node (node (lf 119307280507017) (lf 1008900880973791272) (lf 119307280507017) (lf 119307280507017)) (node (lf 565315) (lf 13959856148) (lf 565315) (lf 565315)) (lf 1990887) (lf 3342697)) (node (node (lf 8486322024707295297670) (lf 7896026214343152943150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 135254426697816) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906726061) (lf 11678277678))))) (node (node (node (node (node (lf 286727) (lf 900819985864613942) (lf 286727) (lf 286727)) (node (lf 57728185999399) (lf 7822284274044454305838) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082885) (lf 135256305746036) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 110511187370117) (lf 98966247473176) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 11007123492) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038939215151126) (lf 16510730430)) (node (node (lf 117108525670547) (lf 8265060165114212745244) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 6051171644292049518604) (lf 499763) (lf 499763)) (lf 1826971) (lf 3473719)) (node (node (lf 972861642219094152) (lf 1008901980485435432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 7969885233938512265236) (lf 1630403) (lf 1630403)) (lf 7315726437) (lf 3482023))) (node (node (node (lf 872488965) (lf 963886881576763476) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 1504253957554880526) (lf 7969885260326791331908) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 1941713)) (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 5239505895649074839560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798001593970114710) (lf 3211529)) (node (node (lf 7822230220957885309060) (lf 6641602572536254922782) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564827) (lf 135249326424076) (lf 1564827) (lf 1564827)) (lf 1826911) (lf 3178821)) (node (node (lf 990878240020267148) (lf 918844280247222312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1044949472826425366) (lf 1630279) (lf 1630279)) (lf 16443547813) (lf 878307490654584856))) (node (node (node (lf 13221601413) (lf 6346391613663047041048) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 112162400469046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1744981) (lf 134706483601589)) (node (node (lf 3154239499) (lf 819740897712603164) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669479) (lf 7969669054559328321544) (lf 135802102669479) (lf 135802102669479)) (lf 119311441764505) (lf 3440925)) (node (node (lf 118208171532435) (lf 7527082316872943042590) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 101164599672846) (lf 12684992669) (lf 12684992669)) (lf 1585320401457348696) (lf 3391829)) (node (node (lf 303139) (lf 7084360466799689891884) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 129753513033766) (lf 57730333745221) (lf 57730333745221)) (lf 16577781959) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 10200875032) (lf 10134610055) (lf 10134610055)) (node (lf 1581231) (lf 112163608428616) (lf 1581231) (lf 1581231)) (lf 121510330671253) (lf 16577650871)) (node (node (lf 1543675923) (lf 7822203199355556839452) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 936856483759947784) (lf 35737953542169) (lf 35737953542169)) (lf 778333) (lf 3211559)) (node (node (lf 31337759285257) (lf 7896125284738862252062) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 936849887092736014) (lf 12819226783) (lf 12819226783)) (lf 827459) (lf 3440993)) (node (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 127556637229126) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 107214061027368)))) (node (node (node (node (lf 1138821) (lf 918841539252813888) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 109962840309806) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 8560181053094384680996) (lf 121510062301381) (lf 121510062301381)) (lf 1958123)) (node (node (lf 900803497552822404) (lf 8264961083723387158552) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 99517816152213) (lf 13288824902) (lf 99517816152213) (lf 99517816152213)) (lf 119311441748119) (lf 25770860640)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 7969633027961332547596) (lf 516147) (lf 516147)) (lf 6510321749) (lf 3211577)) (node (node (lf 237595) (lf 1008905279020367912) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 108861718052886) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3252619))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 116560312827956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027432137) (lf 1107999870696734788) (lf 14027432137) (lf 14027432137)) (lf 111830139851395719213236274)) (node (node (lf 112710479093893) (lf 6346391615862070296604) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796951) (lf 936825697433911304) (lf 31339772796951) (lf 31339772796951)) (lf 48934106603545) (lf 3408145)) (node (node (lf 47832447000599) (lf 7822194193255813709854) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295240175770) (lf 7969885229540465754124) (lf 855787295240175770) (lf 855787295240175770)) (lf 778327) (lf 3211591)) (node (node (lf 1302559) (lf 13690830888) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 101166076067876) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449944167) (lf 963877532842246168))) (node (node (node (lf 1105927) (lf 7379409281792660979736) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 102762974726248130400632900) (lf 134705544077493)) (node (node (lf 783713206178758790) (lf 1008892084880736284) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 107761266884616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 119311441666201) (lf 3408159)) (node (node (lf 7895918115861830975622) (lf 7379517371482252951582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 118756785979406) (lf 4362592303) (lf 4362592303)) (lf 1585337444088905816) (lf 3424599)) (node (node (lf 1400995) (lf 7084369473998944649260) (lf 1400995) (lf 1400995)) (node (lf 12101460469257547055112) (lf 108863999754296) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1621353597059760200) (lf 878297595452440606))) (node (node (node (lf 13355901063) (lf 94568200896536) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (lf 9003002018649834406036) (lf 16577667257)) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 7969885227341442498568) (lf 106115288719541) (lf 106115288719541)) (lf 761883) (lf 3457325)) (node (node (lf 10330573028832560988180) (lf 116558836432926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 9076689875064563744782) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 7969930299079227113608) (lf 14497218648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 548904)))) (node (node (node (node (lf 1204359) (lf 954873085252239432) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 828753599491670054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958063)) (node (node (lf 13624254603) (lf 7896071238244798824472) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 16509788278) (lf 134702591025317) (lf 134702591025317)) (lf 135804116164759) (lf 3293443)) (node (node (lf 117108525670533) (lf 819741997224230942) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007667) (lf 82472767504396) (lf 1007667) (lf 1007667)) (lf 6241820701) (lf 3350935)) (node (node (lf 1269907) (lf 1008906378532012072) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 129752439291926) (lf 125907840344261) (lf 125907840344261)) (lf 7852564517) (lf 3416479))) (node (node (node (lf 4630683653) (lf 702645107438092312) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 7527136373262611120182) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 1107999870830952518) (lf 5839167571) (lf 5839167571)) (lf 1108019665060905138)) (node (node (lf 918820095354028164) (lf 7379409283991684235292) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93694038668630720082395158) (lf 81372987424776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 53332287332425) (lf 3195157)) (node (node (lf 118207768879251) (lf 6715398556030482104350) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 82472901722126) (lf 4094074925) (lf 4094074925)) (lf 1843423) (lf 3391821)) (node (node (lf 10551960982613777399822) (lf 1008923970718318632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575395639430) (lf 135250937036836) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986864231) (lf 878288799225069596))) (node (node (node (lf 4764803079) (lf 774702701744554008) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 112163071557696) (lf 11745419407) (lf 11745419407)) (lf 119311307530389) (lf 16577880279)) (node (node (lf 95668115988614) (lf 7084324429206577840156) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 127552476479496) (lf 1515577) (lf 1515577)) (lf 14564368585) (lf 3522847)) (node (node (lf 7896026205551422750854) (lf 100066161770526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 135249460641806) (lf 4228243487) (lf 4228243487)) (lf 1013431976714764496) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 7896026213243641315372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 12349079608) (lf 119311039013063) (lf 119311039013063)) (lf 1621353597059530792) (lf 900827138461597726))) (node (node (node (lf 2751537159) (lf 7895990173451506008088) (lf 2751537159) (lf 2751537159)) (node (lf 16308936883) (lf 123159530176596) (lf 16308936883) (lf 16308936883)) (lf 1761367) (lf 135256306680024)) (node (node (lf 29139004497941) (lf 7822239228152575868956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 972891877848842248) (lf 12953526455) (lf 12953526455)) (lf 614427) (lf 3440943)) (node (node (lf 101715094462613) (lf 918828887084204072) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441222253865320504) (lf 936831195797438484) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1876163) (lf 3211625)) (node (node (lf 1035927981531652258) (lf 7084369475098456277038) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 630859) (lf 1704064) (lf 630859) (lf 630859)) (lf 1639370194860736556) (lf 878301994572759086)))) (node (node (node (node (lf 1335435) (lf 954875276826345539) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 100067638165556) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 936857586492817464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040927441)) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 891803993939427366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 954849988058611742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 108861046964236) (lf 1548459) (lf 1548459)) (lf 15101304989) (lf 3473729)) (node (node (lf 10478164998020038606868) (lf 954868679756480552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7822338331541218279556) (lf 936849887629606934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3244417))) (node (node (node (lf 11074084997) (lf 7895909108658213191704) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 7896107283534492270646) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 9076843028238220197958) (lf 14295916691) (lf 14295916691)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 86871887822876) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 8559955857719852957704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12691760790363645214744) (lf 3424537)) (node (node (lf 100615582834823) (lf 8264925058224903012382) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 9076473702282449567758) (lf 12953559213) (lf 12953559213)) (lf 1826975) (lf 3457359)) (node (node (lf 999886538786652302) (lf 7527055302971760164908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 108862791794726) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863) (lf 900827138327379996))) (node (node (node (lf 9597689991) (lf 900803493189976088) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 8265105220901695832128) (lf 131403384971407) (lf 131403384971407)) (lf 121510599237781) (lf 2023607)) (node (node (lf 18253725708) (lf 94568469331996) (lf 18253725708) (lf 18253725708)) (node (lf 35737953558569) (lf 7305658325498614562824) (lf 35737953558569) (lf 35737953558569)) (lf 123709622395033) (lf 3260709)) (node (node (lf 48929945346069) (lf 7896071241543333707806) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 8560027918612425900046) (lf 1581247) (lf 1581247)) (lf 123709823844560) (lf 3539291)) (node (node (lf 125906229502117) (lf 105564659515436) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 127556503011396) (lf 128106595147913) (lf 128106595147913)) (lf 1908965) (lf 10603487262))) (node (node (node (lf 4899282953) (lf 7379508360984463310872) (lf 4899282953) (lf 4899282953)) (node (lf 1482805) (lf 675618017685717006) (lf 1482805) (lf 1482805)) (lf 65426781003847) (lf 135255501242552)) (node (node (lf 83418980840614172431630340) (lf 8265006121918684200988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 9076770936559321677832) (lf 12416622745) (lf 12416622745)) (lf 1810635) (lf 3391797)) (node (node (lf 101715094446217) (lf 11543085096) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 118757188632596) (lf 581699) (lf 581699)) (lf 1892547) (lf 3195245)) (node (node (lf 31338833174565) (lf 8264961095818015064110) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 14496563288) (lf 1679437) (lf 1679437)) (lf 130307900154029) (lf 11677491246))))) (node (node (node (node (node (lf 548871) (lf 963877534855512118) (lf 548871) (lf 548871)) (node (lf 57727112241161) (lf 8265006131814288850990) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 7305658340891777351716) (lf 114912724082829) (lf 114912724082829)) (lf 7449960495)) (node (node (lf 83572078723204) (lf 7084369463003828371480) (lf 83572078723204) (lf 83572078723204)) (node (lf 93089501971846011145191444) (lf 11141341222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 103367511432038389123694614) (lf 16510599358)) (node (node (lf 117110136283283) (lf 112160655638556) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 7231763265011608305676) (lf 499755) (lf 499755)) (lf 1728715) (lf 3506487)) (node (node (lf 972878684850667668) (lf 11677319208) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 8560181044298291658772) (lf 1663171) (lf 1663171)) (lf 7852597349) (lf 3539315))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 8265060178308352278580) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754990112782) (lf 8560181070686570725444) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1908945)) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 76974940848136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1777753) (lf 3293449)) (node (node (lf 1237015) (lf 6715389548831227346974) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 6789149493632830849036) (lf 1466539) (lf 1466539)) (lf 6510338135) (lf 3195205)) (node (node (lf 990895282651873428) (lf 13422362664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5839069255) (lf 8560262110191096102934) (lf 5839069255) (lf 5839069255)) (lf 15369543845) (lf 900803493190197272))) (node (node (node (lf 11074183301) (lf 6420178589958019465240) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 116560447045686) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 64327403610181) (lf 16443547861)) (node (node (lf 3154370575) (lf 864776894657396764) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669463) (lf 90169080578056) (lf 135802102669463) (lf 135802102669463)) (lf 15101272279) (lf 3473693)) (node (node (lf 100615985488007) (lf 8264952079822667284510) (lf 100615985488007) (lf 100615985488007)) (node (lf 864795044384964764) (lf 107761669537806) (lf 864795044384964764) (lf 864795044384964764)) (lf 12987084341976450695256) (lf 3424597)) (node (node (lf 319523) (lf 7527082324569524437036) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 130853024677926) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927) (lf 107212987236382))) (node (node (node (lf 11208351879) (lf 6420241640352802766872) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 116561655005256) (lf 1581229) (lf 1581229)) (lf 134704470204565) (lf 16577896633)) (node (node (lf 10134659219) (lf 8264925057125391384604) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 7969876220142187741192) (lf 31339638497305) (lf 31339638497305)) (lf 761939) (lf 3457321)) (node (node (lf 48929945329673) (lf 8265060166213724373022) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 7969822180245194080270) (lf 1564847) (lf 1564847)) (lf 942183) (lf 3473761)) (node (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 129755660517446) (lf 119311039013001) (lf 119311039013001)) (lf 16040943819) (lf 107215269134376)))) (node (node (node (node (lf 1204357) (lf 954870336271843392) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 8265060175009817395246) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 1044925282094219300) (lf 130306155323589) (lf 130306155323589)) (lf 16040943791)) (node (node (lf 109961364447366) (lf 100065759117336) (lf 109961364447366) (lf 109961364447366)) (node (lf 103916265447589) (lf 14496522328) (lf 103916265447589) (lf 103916265447589)) (lf 122610110881991) (lf 25770860608)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 8559928838321111941132) (lf 516139) (lf 516139)) (lf 6510321741) (lf 3359035)) (node (node (lf 253979) (lf 12080021544) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 13959872534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693637) (lf 3449251))) (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 117659824472116) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101206733) (lf 8560262135479863541828) (lf 15101206733) (lf 15101206733)) (lf 16443662547)) (node (node (lf 112711552835717) (lf 6641539521041959993372) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 8559919828922833928200) (lf 31339772698647) (lf 31339772698647)) (lf 53332287348809) (lf 3457297)) (node (node (lf 47832447049751) (lf 8264916051025648255006) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 8560181039900245147660) (lf 4362575925) (lf 4362575925)) (lf 6376054815) (lf 3260743)) (node (node (lf 10551816850382935736334) (lf 963886874261880872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 963880284776317062) (lf 108862657576996) (lf 963880284776317062) (lf 963880284776317062)) (lf 7986815079) (lf 10201096216))) (node (node (node (lf 1006706695) (lf 7822131139562495524888) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 7822338327135587500096) (lf 11745452199) (lf 11745452199)) (lf 102762089264516544363790356) (lf 1103514964915290292)) (node (node (lf 86871016292486) (lf 10469310492) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 108860778528776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564384921) (lf 3440927)) (node (node (lf 7896026205551489900690) (lf 7527091324072197799966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592287) (lf 127552879132686) (lf 4362592287) (lf 4362592287)) (lf 123710025179345) (lf 3473751)) (node (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 118759604551736) (lf 114912455614661) (lf 114912455614661)) (lf 1621353597059760168) (lf 878301993499017246))) (node (node (node (lf 13356032135) (lf 6715398552731947221016) (lf 13356032135) (lf 13356032135)) (node (lf 7717953587) (lf 117661435084876) (lf 7717953587) (lf 7717953587)) (lf 9002984002601856041108) (lf 16443580633)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 8560181037701221892104) (lf 101717107974297) (lf 101717107974297)) (lf 1007711) (lf 3506477)) (node (node (lf 10330573028832560988168) (lf 117658348077086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806492703664705601592) (lf 8560262105793049591822) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1892581) (lf 3162467)) (node (node (lf 88859811084653856798556166) (lf 7527082325669036064814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 15570960488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 59930564993069) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 963880284506996808) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 7969885243834116915238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943791)) (node (node (lf 11476787339) (lf 8265006119719660945432) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1269888) (lf 134702591025301) (lf 134702591025301)) (lf 135804653068487) (lf 3350935)) (node (node (lf 117110136348821) (lf 864777994169024542) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 90169349013516) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6241755165) (lf 3375425)) (node (node (lf 1269899) (lf 12214255656) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 134150485868566) (lf 125908377215173) (lf 125908377215173)) (lf 6778560549) (lf 3383707))) (node (node (node (lf 4630814725) (lf 6346382606463792283672) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 7822284278442500816950) (lf 12684992677) (lf 12684992677)) (node (lf 7718215763) (lf 8560262136579375169606) (lf 7718215763) (lf 7718215763)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 7526983236581629083676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 7305577260705321746440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287332377) (lf 3162391)) (node (node (lf 87421443301511) (lf 7084333437505344225310) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 6789077437138304417806) (lf 4094074909) (lf 4094074909)) (lf 15101321375) (lf 3457357)) (node (node (lf 105014031999119) (lf 14362001448) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 11006902308) (lf 1646665) (lf 1646665)) (lf 7986798663) (lf 107212853018652))) (node (node (node (lf 2617434119) (lf 783709901133512728) (lf 2617434119) (lf 2617434119)) (node (lf 16040452263) (lf 7896161332227578953792) (lf 16040452263) (lf 16040452263)) (lf 134704470319301) (lf 16577880247)) (node (node (lf 1006739465) (lf 7379472334386467536924) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558581) (lf 135249057988616) (lf 35737953558581) (lf 35737953558581)) (lf 119311307448473) (lf 3178789)) (node (node (lf 1253401) (lf 7379562407478526738462) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 9530507278) (lf 12953575607) (lf 12953575607)) (lf 123709958095064) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 8264961094718503436332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 108864805060676) (lf 128107132035271) (lf 128107132035271)) (lf 1621353596925313064) (lf 918821190502998046))) (node (node (node (lf 4899020807) (lf 8264925054926368129048) (lf 4899020807) (lf 4899020807)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (lf 65426915254343) (lf 135256306679992)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 1044949471886901256) (lf 12416639129) (lf 12416639129)) (lf 104576584825608356753915930) (lf 3457327)) (node (node (lf 119307280507029) (lf 954857684640038952) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441222253865304120) (lf 101165002326036) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1876131) (lf 3228009)) (node (node (lf 1035923583015338118) (lf 7379517380278345973806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 127557845188696) (lf 15772262603) (lf 15772262603)) (lf 1639370194458083372) (lf 878307492130979886)))) (node (node (node (node (lf 1597579) (lf 963882476215304259) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 7527136372163099492404) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1044949475108126776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958121)) (node (node (lf 3020136461) (lf 7896125281440327368728) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759972) (lf 891820486613844036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061571222) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 1008893184392364062) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 13959790604) (lf 1548443) (lf 1548443)) (lf 14832804045) (lf 3506497)) (node (node (lf 10478164998020038606860) (lf 963875879145439272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412634141899923931268) (lf 936856484699471894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933) (lf 878288798956634136))) (node (node (node (lf 13221568645) (lf 8264843990133075312664) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 1108013065641574504) (lf 16309215443) (lf 16309215443)) (lf 1675403389523623988)) (node (node (lf 3154370575) (lf 774704900767809564) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 82472499068936) (lf 101717107957927) (lf 101717107957927)) (lf 123709622509781) (lf 3490073)) (node (node (lf 118207768879239) (lf 95668115193886) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 675618018021261326) (lf 12953559197) (lf 12953559197)) (lf 1843297) (lf 3490127)) (node (node (lf 999903581552459926) (lf 7822203208151649861676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745223) (lf 13960003622) (lf 57730333745223) (lf 57730333745223)) (lf 15638257831) (lf 954848888547205148))) (node (node (node (lf 10134560903) (lf 954846689523728408) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 117660629778496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771141) (lf 16577650871)) (node (node (lf 18253725704) (lf 6715398554930970476572) (lf 18253725704) (lf 18253725704)) (node (lf 35737953558553) (lf 936849886690082824) (lf 35737953558553) (lf 35737953558553)) (lf 15101272217) (lf 3309861)) (node (node (lf 31337759301641) (lf 105563719991326) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 738668412804562958) (lf 12819292335) (lf 12819292335)) (lf 843877) (lf 3318163)) (node (node (lf 810742502000967812) (lf 7527172396562072010796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119311039013061) (lf 135253084520516) (lf 119311039013061) (lf 119311039013061)) (lf 15638241481) (lf 10603749406))) (node (node (node (lf 40134926082057) (lf 7527082313574408159256) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638464533) (lf 10403037198) (lf 31339638464533) (lf 31339638464533)) (lf 65426780905495) (lf 134155989614776)) (node (node (lf 86321931657363) (lf 105563585773596) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 9076842994153359736840) (lf 12953526425) (lf 12953526425)) (lf 1810587) (lf 3424565)) (node (node (lf 119307280490633) (lf 864786790262095912) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 127553281785876) (lf 614467) (lf 614467)) (lf 1925315) (lf 3244397)) (node (node (lf 22542605918217) (lf 100067235512366) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 135255500439656) (lf 59928551661581) (lf 59928551661581)) (lf 15906676941) (lf 900818886352986164))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12214362166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 105564793733166) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 828752499980042276) (lf 130305886871749) (lf 130305886871749)) (lf 7449927727)) (node (node (lf 900803497552822404) (lf 7379517368183718068248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 12349300792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441748167) (lf 15973728446)) (node (node (lf 86321931657349) (lf 8265096193911231774748) (lf 86321931657349) (lf 86321931657349)) (node (lf 499739) (lf 7305550241306580729868) (lf 499739) (lf 499739)) (lf 999920077649821850) (lf 3522871)) (node (node (lf 972878684850667656) (lf 918833285130780712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1728707) (lf 91269531746326) (lf 1728707) (lf 1728707)) (lf 7047258181) (lf 3228021))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 112162266251316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1504262754990080014) (lf 972891881875374148) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 130857723298000)) (node (node (lf 112710479093899) (lf 123155503644696) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 6124949611188743929864) (lf 1499191) (lf 1499191)) (lf 53332287348821) (lf 3326217)) (node (node (lf 30238650343447) (lf 7084324430306089467934) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466523) (lf 936839991353720844) (lf 1466523) (lf 1466523)) (lf 794719) (lf 3293509)) (node (node (lf 990895282651873420) (lf 954875276826345512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 9076843001849941131286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9003074085041038983332) (lf 900827138058944536))) (node (node (node (lf 13221666949) (lf 6641539518842936737816) (lf 13221666949) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 117659958689846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 48933972254741) (lf 16443547829)) (node (node (lf 96217938911371) (lf 918820090991149084) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 91268592222216) (lf 105015642742935) (lf 105015642742935)) (lf 123709622509721) (lf 3490077)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 108861181181966) (lf 1564735) (lf 1564735)) (lf 1585337444088922204) (lf 3359063)) (node (node (lf 1351843) (lf 8264952087519248678956) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 135251071254566) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959) (lf 878296495940796446))) (node (node (node (lf 13355835527) (lf 6715389545532692463640) (lf 13355835527) (lf 13355835527)) (node (lf 12886327468) (lf 117661166649416) (lf 12886327468) (lf 12886327468)) (lf 9003002018649834406084) (lf 16577798361)) (node (node (lf 12013707411) (lf 95667980976156) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 8560172030501967134728) (lf 35737953443865) (lf 35737953443865)) (lf 761931) (lf 3375405)) (node (node (lf 48932092846101) (lf 112160789856286) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564831) (lf 7969876223440722624526) (lf 1564831) (lf 1564831)) (lf 843843) (lf 3490145)) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 135253218738246) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787) (lf 112163272884264)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 112161863598126) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912724033677) (lf 936849888703348774) (lf 114912724033677) (lf 114912724033677)) (lf 1958119)) (node (node (lf 109961364447364) (lf 7527136356769936703512) (lf 109961364447364) (lf 109961364447364)) (node (lf 103916265447573) (lf 16509747227) (lf 103916265447573) (lf 103916265447573)) (lf 119311441649815) (lf 3187075)) (node (node (lf 117110136316053) (lf 774706000279437342) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007679) (lf 81373255860236) (lf 1007679) (lf 1007679)) (lf 6510321693) (lf 3391803)) (node (node (lf 1286299) (lf 864791188308672552) (lf 1286299) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 118757322850326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693605) (lf 3187075))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 123157382692916) (lf 11611234469) (lf 11611234469)) (node (lf 15101206729) (lf 972891882009591878) (lf 15101206729) (lf 15101206729)) (lf 16577880275)) (node (node (lf 112711552966797) (lf 6715326497336932417564) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 8781280757807751200776) (lf 30239992635415) (lf 30239992635415)) (lf 53332287348761) (lf 3490065)) (node (node (lf 84023517546404981246148614) (lf 94568603549726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 1044949472155336716) (lf 4362575917) (lf 4362575917)) (lf 778271) (lf 3293511)) (node (node (lf 10551960965571011592206) (lf 1008922871206674472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035937878814244998) (lf 13959987236) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7047274567) (lf 13087473688))) (node (node (node (lf 1543577607) (lf 7895918115857467949080) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 7896125303430559924288) (lf 11745452175) (lf 11745452175)) (lf 102762974726248130400632852) (lf 2023543)) (node (node (lf 95667109314694) (lf 6420241642551826022428) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 13959757832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101272277) (lf 3473695)) (node (node (lf 7896026202252887867526) (lf 7822239229252087496734) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 129751902421006) (lf 4228309039) (lf 4228309039)) (lf 123709890961617) (lf 3490135)) (node (node (lf 1351717) (lf 7527091331768779194412) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 127555697705016) (lf 119310502125765) (lf 119310502125765)) (lf 13282128667113555558440) (lf 878307491057238046))) (node (node (node (lf 1122313) (lf 7527055291976643887128) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (lf 9003002017000365523092) (lf 16443449529)) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 9002902895471056437256) (lf 12416639157) (lf 12416639157)) (lf 680011) (lf 3359023)) (node (node (lf 10330573028832560971784) (lf 123155906297886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11806492703664705601592) (lf 9076770939857856561166) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925349) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 8264952088618760306734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 15973613678) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 59930162339885) (lf 878307491996762156)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 7527091336166825705524) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 8560181054193896308774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911023)) (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 891802894427799588) (lf 103915996881045) (lf 103915996881045)) (lf 135804116066455) (lf 3449251)) (node (node (lf 117110136283269) (lf 900806791724859422) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 91268860657676) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 3408193)) (node (node (lf 1286173) (lf 900825483422728232) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 135249997512726) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645) (lf 3178881))) (node (node (node (lf 9463472261) (lf 6420169582758764707864) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 8265006136212335362102) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 9002983994349209714758) (lf 14430150867) (lf 14430150867)) (lf 64329148440629)) (node (node (lf 918828892453707914) (lf 7822131141761518780444) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855638) (lf 936830095480487944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 48933972287513) (lf 3375385)) (node (node (lf 100615985504407) (lf 7379481342685233922078) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 7305586271203111387150) (lf 4094009373) (lf 4094009373)) (lf 1827031) (lf 3359055)) (node (node (lf 122606218043535) (lf 15033172008) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964805) (lf 101166210285606) (lf 48933166964805) (lf 48933166964805)) (lf 6912794663) (lf 878297595318222876))) (node (node (node (lf 4764917767) (lf 810731499300388888) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 8265096213702441074752) (lf 16040452239) (lf 16040452239)) (lf 117112149942421) (lf 2023655)) (node (node (lf 149534520999944) (lf 7822194192156302082076) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339772813353) (lf 7305649318299359805448) (lf 31339772813353) (lf 31339772813353)) (lf 14564368537) (lf 3195173)) (node (node (lf 13745439023113) (lf 7527136360068471586846) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 6789140487533087719438) (lf 12953575599) (lf 12953575599)) (lf 123709958095056) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 100067101294636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 13960249412) (lf 114912455614601) (lf 114912455614601)) (lf 1908967) (lf 963857187447791646))) (node (node (node (lf 2751668233) (lf 95667712540696) (lf 2751668233) (lf 2751668233)) (node (lf 16308953267) (lf 10402988040) (lf 16308953267) (lf 16308953267)) (lf 48934106488855) (lf 135256306548920)) (node (node (lf 46732801155093) (lf 7527136358968959959068) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 1107999866670202888) (lf 106115288703129) (lf 106115288703129)) (lf 1827037) (lf 3506479)) (node (node (lf 101715094462601) (lf 963864884028997672) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 108861583835156) (lf 106115624304824) (lf 106115624304824)) (lf 1925351) (lf 3309929)) (node (node (lf 1035927981061849222) (lf 7527091332868290822190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 130856380121176) (lf 13758980235) (lf 13758980235)) (lf 15906726093) (lf 963877534318641198)))) (node (node (node (node (lf 1597587) (lf 13690830915) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 8265006135112823734324) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 1044936277210497080) (lf 7449665551) (lf 7449665551)) (lf 1958097)) (node (node (lf 5167620109) (lf 112160387203096) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424759956) (lf 1044943973456347206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076770979996205891734) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 10603528222) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 118756651761676) (lf 1564851) (lf 1564851)) (lf 14832803997) (lf 3522881)) (node (node (lf 85837127663780156267462668) (lf 1008911876090232872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 936857584211116054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901) (lf 878297595049787416))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7896125297933001785398) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9076843038133824847960) (lf 14430134419) (lf 14430134419)) (lf 16443662549)) (node (node (lf 253967) (lf 783712100156768284) (lf 253967) (lf 253967)) (node (lf 105015777091751) (lf 7305586267904576503816) (lf 105015777091751) (lf 105015777091751)) (lf 119311441764553) (lf 3375389)) (node (node (lf 118209782161559) (lf 6715425577628246376478) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 90169483231246) (lf 12685058221) (lf 12685058221)) (lf 70925010313305) (lf 3539279)) (node (node (lf 999903581552459918) (lf 7895990184446622285868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964745) (lf 118758396592166) (lf 48933166964745) (lf 48933166964745)) (lf 16040911047) (lf 963856087936163868))) (node (node (node (lf 11208302727) (lf 963853888912687128) (lf 11208302727) (lf 11208302727)) (node (lf 12953444525) (lf 123158187999296) (lf 12953444525) (lf 12953444525)) (lf 119311307415701) (lf 16577880247)) (node (node (lf 18253709320) (lf 7084333436405832597532) (lf 18253709320) (lf 18253709320)) (node (lf 31339772715033) (lf 828737106817253384) (lf 31339772715033) (lf 31339772715033)) (lf 14564270233) (lf 3326245)) (node (node (lf 48929945346057) (lf 7896107270340352737310) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 747675612059320334) (lf 12819292319) (lf 12819292319)) (lf 876645) (lf 3375457)) (node (node (lf 1026919682631049378) (lf 109962706092076) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 13960265798) (lf 114912455598217) (lf 114912455598217)) (lf 15638241481) (lf 13087522846))) (node (node (node (lf 79791760605869319544422404) (lf 7896017195049270280216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 10403086356) (lf 64325255864357) (lf 64325255864357)) (lf 103367511432038939215151174) (lf 1007731)) (node (node (lf 99516071190675) (lf 109961632350236) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 1044909888931430408) (lf 864792845495992472) (lf 864792845495992472)) (lf 1827027) (lf 3359031)) (node (node (lf 119309428007061) (lf 954858784151683112) (lf 119309428007061) (lf 119309428007061)) (node (lf 680003) (lf 135249863294996) (lf 680003) (lf 680003)) (lf 1990851) (lf 3162479)) (node (node (lf 57727112241189) (lf 7379562416274619760686) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153092) (lf 135255768875116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 15906676909) (lf 12080144436))))))
set_option maxRecDepth 524288 in
private def p21970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa678cad3159208245624cef838e01040ee4ced81ca0462675c42f19d313642ac4ce78032029c63346eb8f061baa672c5af0ba1338e10a824899c316940f2445788ae141a66fc09101611de6072814a8e271c4c3bc41d3838600b411281d299bb039408f4cdb8122033a66cc0910195335e04880b498e731e4195863104f1156e0c88c730a0d15662ad84f70ab11c063c6870099ab147c1b941a7831e069a669c4390c6533460e5821900411e2600a85808f031e043c44ccf82f2125a666c0470235332e0e485c10b01122e076848b08811b5e36b86a38f221a8a664cc5b0ee1331e394878f0d413316009801901991d163c6874499870e041f0803d073d0db61a5836c871b0de41c64cc18f1e1ca265fc1c303a532f602e80868c5b18b42834cbb84fa162401881d4996b161c1e185d08e130ba4370878f0e11329e072811a817314ec1b38686816f02dc00580b898bf0d7c62f4c8d8d7615125e2c51d072210525e1c5370cc61a125dcc18d06a2049c0d84b87831a0d4c06281b2950b151c35dc3710d2b1d9c3b4871c837b06440de468f8a6617961ad86868b5b120c091c6970d99047608e800d0245023e0e3803b0b460a4c0f1408d811e0024046449780ba02321eac04707350ece2f283f8875b024c20280b480eb01ac03a42c78ca21a1427f863283e31d8c0a3c78d0d7501d61c184970b860eca039c3650d11012e2cc83988003013c0288053009a00045a38b8b1776012c12981c900e617142e081f1058e01d2069c58903a501d606981b70d1101ce0258071839207d2000c04f00a20134025838300022a045998b8704a6171c06983b3191e14e41af81bc80030e0c028804d009600040398b49177a01c42e38bc3191d01ce000807300ea0144026804b00e2051c5e285bf0b5a327c1e68bb8828f012c646861f16a101c60388b4104ae2f12038c25504a62d42000c051009a012c0008b49177a094c002c1c90b8e07d2000c07300e201d4028804d009600040a380050b7a32345a641478d2a2f02002c1c90b8e094c5a683d5000a32d2000c383150a01cc038807500a20134025868f00022d042d680d317720f341d681470272221a000c04b0b8e0004646cc8f0b8e0e0c5e1c0d3028e0eca347c5ab00e601d4028804d047e3234311868f1785323612985c7009600060008c9e800b329c0fb400183920f4c1e68b4b168a00046468005167e0ff45988b4f008a08e42cf81e099730bd433d446186c21a0a22ac45508c2141a2dec1c90b7a07d265bc6490cf132d61c183d50b760ec2659c26f05951d4e023811e8e171b7c38546918f1e1dc225dc6910ea612ea658c0e5029d329e09f885a950b013c028804d00960a9c6538a8516662e1c1298c8e994f0a9c0288053009a012c5a38bbb04a632860e481f0950b01cc03a8051009a012c1c18cb1177a2a145a08ca101a6033c0db800b012e16b45dc83cd193e0eb42b68491073a102c2834ca1996201440258bbd009a2d0434a8bc100e601d411f8257178a16b465083cd193e188c2e18bc3194e2f1a2d6c04b0d2a2f041c18cb30766170c2d64cb380961a545e084970b5b2f1c2d683fd0c462f0a658c2a7009607243a74caf8702071c0248020995b10dc2834cab99561742359c7910d651dfe3c7877e99571b7c3b94ca98b4a01241ce4ca78b661a3e2c185e30ba21dc4347877f0c111b7e3c886d68d2b0f54001c5bb193d00062d585870006000464685d101421de40e986950dbd02660ca8098800b111c002425184a209341954005800a00042c385ab0ba231fc1c74ca587060eb264fc383075d325e1c18c9e8d3b1b4c2a3869d0ed51b2664b86c89947108c641c6990d9d16b62d68c8299432d141298bb883f307e42e085c50d11327e2e383ae993b07240fc4c9b81ca0522626c51b189932661a181a48e6f1cdc64bc7950ebd044e089810300410436080810d0041069628f81a4992b14742344c9387060eca648c3830b8e0eca643c18f190d323e0e485c703f132362d58c82990b063c642478b8f2a1cda3bec78b0ef9322e28c84148f371e2c3cd4c898f221c923a7c5c703ed1d1e3ca87468e771abc3b046998d321cea374c7930dd11a7e34f8737084d1d2e3b4874e8d2f1a5c3a54c878a42321619e81a6989f14846274c83800a00042c3838d1903174463fc7250f221dca63ec191032a033263dc0ab034d31e60e581cd065531de0ff8bb298eb016c044800b0199318e1a48c628d831c5c357c7930d811a6e34d86ae98e703b40de46fb8e2e1e4c37d4c71870a0e1c28341d98866120a056c0ad03b208f2637c3830b7e01ac1d74c6d84de31ae10b833f065531a61a0810906e5319e0d381a30682047a4fac34b069227d2632c24906220ada631c26b056d3186087818898bf064409b81bc98bb16841cf4c5b8f1e1b82068c0d10022034a38fc69d0e3d1be634e86f88deb1e0c37a46ef8f2a1bba62cc0e5004106fe0c881be98af10dc2354c558e2a314e3ca86c88da31da43684c5189ce10923b6c56b0ee21e3c3b64c4f831e02bc626c343034d312e1a5833103160dc404e871d033a1b1e34d86c69893062c04e819d188f036c622c6c10f261aaa1bac5270a8d06960c7810b03490dce0c781a486030dd418083729887062c2878331033531060c68529069a06c22a5c3f5082515262a584e30a91) (ReplayFast.packedGroup 6 0x1b826d1c5b10ba1368613d81d49b3f01040f04d938b4a364a6cec539037d35ee2d280491af534560388c6d1a29366e3a4847e9b33010c1cd43a18b4a01241d045e78bce08826cbc02900fd1576352855c9b2b123c1e7878485270a4c0f14d9380920e7a246c4030816121e24684870a0d36461298cda9b1f117c1ea4c5d808e31723adc0430eb5363614881e29b1709fc2c981d49b130fd42f4470b84de0b32174c70b05d1361e11a81f50ada078c0f08289045e094419582bf194108d611a828d03b93616117832a88b7016c048845a9b0700c40ea4d8180aa0ab46984d6b9ad61dca6bfc4f7093935f609980ee9af7345403881e318da07826bcc5a503c535de2d281e09aeb08dc0f0472d82b612ee02b847709761cb26b9c05d02ee02126b8c03b03b935be6268589195535b602f80849ad71b7c0ea4d698dbe1dcc2e64d67821235961a0852106e534662c485d0992316c410281ec883b01441028d2e882f105c27d841c88b716dc02c8c5b1a3207b2229c45b08a5015e02b8c909ac7151438787609ac303943a94d5f843e16026aec4650741356e3578c429ab3160c2e54d1f80aa347a1abc35706ed355e1b38d558a7606fa2aec7770ab932d664487731969354e08280ee947716142e8495f9296257c0938a3a929704ac094894a9aa304ac1d34d4f8b320e726a6c5010aad352e19e83728bab0d640dc441588d2141420a45d380be1e522aec5d50aba174a6a4c5350375351e02f808898bb119462e4d4580c23292687c0610f05341e1fb809898ff31fc63dc5870b9d319e29a81be98c7146c0d14c4989fe11aa3cac2550b8201c23c9c58719c91e362c185cc8f0b171c13c47838b7609e2316cc710c591dbe1e08d068ed3063c6334767866e31223aec2031a1d07e60e481f88eb70e046a24713806e02120e1c3bd0e25034e0e180d28337062c0cd41ad831a06b20d9c18d03651d662908c7a83af070c0eb41d5838607520cec18b0339067e0c5819e8333062c0cc472185aa318a0d8c18d036106be0c681ae874f0dec1d341ed838a07b2019c3c300651c1e39087068da71c8436946b18e421ac23abc7690ecd1cf63b4873c8d7b1da435e40078eba001a39ac7830e691cc63c187308dcb1e0c37246ad8f061ab237ec78d0df91c3e3c9870e8d271e4c34947338f261cca388c7950e211bfe3ca86fe8c571e14315456b8ede15aa27ac75b09e91d563ac84f48e231d5427a470f8eae13d218ac71106291a4e3878314800f1a4c003478f831e1e3a680c3831a0133860e38ce083a7163c0e9448b870e122a1d9c385076532ee2978b86989b082465d43d587020f52025c38100950fe60c78c4c81df064c0774221839608820f9c1c903e50ec61c283f88343063c0d041a3831e068a0d4c18f035107960e381e483c7071c0f141df838e077a0f0c1c703c10e6e1c0839a87430e041d0427987060ec20e6c1cd04f111061c3844083bb071c0ee41bb832206ea0e0c191038106e60c881b8873b0e041ce439987020e625e1c3611785323e0368c8e99530e046544d45881e0e726a1c32506420b2a69cc131004134461e18d38892f05dc24b41ef8b62071466481ee8d67039468840fb8ee61acc07d4d0980c2324a370c3c31a1100ce0198d088b7f16fc64f46918b5e1b843488ce498db0d746364d4180be0b0a68fc2031a3d1ca627c84988dc307141bd86e10e5207bc1d382a708e6053a69fc17d007234da15ec2bd0655343601e83e105a11c9e68687269a7b053c00c80ce9a7714dc0394d39806632d463f8d088503080c1404d3780be022a664ccc90ba107de042800b019d07d60e481f703ea0af41284ce78a42339a161c1c9058534d63b087438f261d0a684c3790b0e3422699c0510ba234ac6974d2d8d820daa648c37b1a5918b6316850701da1102231c06d1921115e2318456871f0de41c74d31838a07ba68fc1c50b62347a3a7c1c90e9d34be012816500fd34b623b83a68e9f0b043a747138b0a3392161c5c505851a9e35387130b9d34ae38986a69a4705ec691445388a6141a694c51d08d51e462dd83af870601841d7477b8f221dea693c5330aad1c363ca870d062934960be8d238072021a690c1c90e9d11c632e82ce88db11b427c8470873f0e041cf478f8a3e068a35ac78f0d69347e15681ee849f093c1954d1d8bc617c268dc0e3025d346611f80ce8823104420485069a2f19442c04d15839207da161c2c303ed344e1bc8029071d32c60b98cb08e4b1abc36546a38d461c92681c18101191c261b3853b03790a0615682810e12340a687c5b1055a340c6648d0e8477117c08d4231847608c41954d11852a047a397c72f1a1b34342e54d0f8b061742686c75d0eed12861bc8591088a0e3a24fc49f09fe128264bc06d192d342e21b849c9a13111c1c74cc38b4211746614c5d87023172683cce500a632f63bb807f0d4b1d7435242d182f232f2167c2cf063e0b4265dc1c31975340e0e28d029a0b00240a54d038b6201540f743ab87060eaa680c067075d0a9632c865b02990a86152831905411d3e036874e99ff04e429c849c99fb042c28f846a99f7288467cc32d065e272267bc4f719eb0d843424cf3806e021400880b482a305445ba8165179905460b1816916f505360a880130299118632d846099e333c46798bb1040e2f3a679c20b041a)) (q (ReplayFast.packedGroup 6 0x1c7232fc3650cc2197c63c4ed597da2ebc0ff8bbc9abf2d0459f81ff169931e663c8d5f06553aee03b8eba9da30d2c7684ed3834e0dcc01f8cd69da30d244fd4ecf8a760d9c0df8ec318f2007404a858104e60caa766c38107060fa2752cea505453b2e4c18cbb12393b261958c7904361602763c0c1017e24ea762ce6b17713b0e0de81bf00c6033a6c2c33f0512361269ec53b06ce3a040de81bf0cb2018c69e4ec18032053a684c3f11a120fa275fc05f1941104e1c884129d7b02fc29781b28d1314ec1b38688822b04540d446118c2201ca75dc0c101b93ae610d8d889c5313547144eb78a5a06ca75ac7170d5e39ea759c0bd024e06b230ac6151b113ac6629871506d53abe10d85e89aeb01046ba4ead818209226e5c3411b953aae096852d03613aa628284129d4f043c236420f841e073c150829d01e209a40b782b5094a193c33c4ea5864a08f2751c2491d271bbc38a4e8386820dca306c60d0c2318442c04dad86a636b215dc3b905751db60c7876c9c83149c7204e5b80a2396a36ec02d0db91a8e1e186a299cf002c6734e758a3e3a4a72fc5251d0538de2d58d588b27164c73a4e1986c238626f2c4371c6d35ee2968d7a9ba30d046f2467f866a3742000c023000110761e4841c8c5719fc315428182b20a0272ac3371ca937c626b8df09b2301946c845b780b216da708c06b1cbd05ce0b98e109b97147c6e54d9580d63652750c35918cd1d660c787589d3f0cf40d247918b421e426bbc0491aed1e16036878499c301246704e9d86b2392272ac5151ca93a6e28a8d2d1ca93a6629a84d10aa933d62998cf48aa3146421685509d2f0cbc1b54e958a2630a273dc5151cf53a4e08a864908d53a460938c409d1f196c1664e8d8a4a143c2a24e8b8c2602e22d6c5ad03613a2616d83009d0f06cc6d380dc9d0b14b409481b09d07129c0ec4e818a760d9c3424df189ee13fc3248df09cff04dc1af82c8967311d459c4e7d8cb219da73dc09f033939e61b286130d0539de29786850d020d1c3018dd90365345e32b8d16871f0d9c29d80b90d0a183c68b431586ce06e2154c31106920aa41b5430b869208541b5831505530aa412142bb8052161c3b785af0b0e339401487730ee23224660838f09560e9a15cc2bb06160ae2726c52b086639342404d5d804e16243b74c9180a232423c8c0471ab90f8e1f187908b2b00d42ca838e9ceb0a0c0ea4e658b3a3992156c2ad03dd32fe01a8595197d1e2600b8788825f1b5435a812e9ce7161c6d14e718b0e0e3272ec3cd1cb939be02284648477011c11d4e6d82e2021270ac03b08c9154e26c855288cb08e470a42938b460a4a14cc46505311b5e36b8c4c84af095c0684e6b98aa0dba002c06d000908ee0c9818f047539a632c84988f270ee43c94a8b81ea29fa544ca8907762a2a0f2c04503c9399e23983a69ccb0f74206845d0731398e0238cec874f014c1d3429985320482730c38107060fba72ec59d1cb9397e0c98191091e052a72ec40d0739396e100816900fd1b7636e81d29cb3027c4ee4e3987a616fa36ec6dd0d4a0002695c5291c71346e23982a7009e055c68d4c7b9a5631ea72bc34d06dd35ee09481ae8b8f171c0368d7a9cab028c0ce4e538bee17f42c04e518e021c623b6c51f012e141a2f7c50f1ba1079614c81e4870b0e041c284128bdb17bc2f6876c9c9f0d7c09b81b8837714e409c81ba9c9b108c725c6990e99392629c81390379391e2878c289c8b143c614873b0a89390e293850f18521cec2a34e41817e06cc36485489c7f036c71ec6b10ed538ee2828501093938e60d9822d8d921512114c22d060a08a271bc4c31c5130a619b809d03392bd66148af5077630c23b6c76d0b9d122624485069c6b10cc255844e83cb168c0f24e3386ca38c632c85370d0938be085878e9c2f0d0470b4e2d88661c42715c6131c4d38663318e189c53042c2344e2786ca1a1a712c51b18d1388e1ad8e1c9c4317140f94e1f85fa38026f7c51b067a0dcc1ad85331bde0dda70ec33905ee0dda70dc0651941386609f82cc9c2f04240d04e158b3e078237cc2490df21092709c0e90c5e1102708c2c100d2326a707ce070491383617c83769c17167c0ef4e098cb61a12703c6d10ded38160f482429c0710b428c8d269b83145c6e04e01867a0dda6ffc5330aa937f630984609bf713742aa45f98bfe17e42c04df987e61c426fbc659074612626fac699084937ce2ce839e87ff0fcc1ff4df1821e11aa6f7c17f0aa937b638086cc9bd716841ce4de98b8207ca6f3c43b01dd3796084829e9bc707a415a4de18a62131c2aa4ddf87e610926eec10f053d376e37a87029bb3320c2124dd78a6a317a6eac35505e60dda6e9c5c307553746079819a9b9f026c0cf4dcd8a66370a6e5c11506e5372629884c50aa9371e219847e9b8b146c6a54dc18a6237026dfcdbf0801370e26785170aa9370625e85548df31be439f4dbf8e6a1b121d7c5c3075d36f61d885068d731abc35c4dbb808a07726dcc59b03bd36de28d8c849b6b077c0ee856d001201c26d9c51b034d36c60358ca49b5f0d5417883769b5b028405e8dab836636a606d8da78d5a1b3a6d2c59b1a1f00ec0f043db87b6343a62cc06318b116de2db81ec81cf039c0e64d2f8bce0caa000c00100fd1b8634986f104911a8e0128d2f0d46) (q (ReplayFast.packedGroup 6 0x73c0788ef1066e0274108c2150dd60662107c339142a163c0eb89eb1da2157c52489b7114e0cdc10a834f00ee083c614819909d203c4115420f85be0d3c35f86c50d861bfc37281470422083a77ac0f11de93c167118a5e99b314ac3c5874709df109427784829057137c2f0867c8b1f24342c7882b105e191c1ae458f9e0a3c240eb8ec71de2027466c882f114e297c16e8a490c8e190413784610cb60d842c74cd996322d0c66c800919bd3b1e05d8d571d8d3c260398a5e9e0b0ce432f4ef183ae27aa35bc35318a61bbc0d982490a461ada375c6eb044d3bb6266867a93cb27941664ed193d6027448642af8c160aba227c743089d17162e286749d6710cc2d6c52d0b59360e06080da8d731ae40b747138a26360a2fbc713006e17da74ac3511d0d37c63be87749ba3144c1988d8381ea066a69ec1ff176d34561ac83768ca71404052809884e710f4329864104e531f621985ac893f133424f4c7987722ba2164c26f059131b60608b5298cb06f403181be989700dc0434a7d80ee07a456349e58b8a0194038405b80b627940424a7380b602244f2c00b01951e6605e8129167908063cc820704022ea23cccac703f62b12145c28b065507de02d81f689db1334276478984122ea2386c26f0cb60b2a35bc6030d0d1a2e02e814e8cbf0d6c1bb46119bd2388434145ff801a053a0ebc1d704ca297a2fbc011016517d637f86b68be7196c74041d9895607622f5c127056d045628f81148b1f0b2c3058cca841f07a410744ed9c42323c6508069093d075e13081d705de17fc69e81d705a62854524896f017a13b20ebc26100e617fc19f858f04de0d840688ec703ae29f4305860f0656196c69c82c70f1234546a1458f9dda163c44582db10c107e629d836703f1177e4538a1512de3acc524458f85ba29222afcf051491142629d80b91d0206f40df86030c9e049405d8c6488db17d42af85f2871f0c141b542af8bee362212cc649021e0a82115c09d031608ac11381cf05360a8413486490e1a29cc35f8e948457062c37386ed0e1a1b1c1348e95053e1924539421380de3a1a09dc4f71c5501ce11582fb06ca096413780730cb624341668331027604dc4b7834d1d7a02fc365821318da31f453e4259845629241a4838f0682042412c89eb055e3a2c684896e871f29241a4822b121a0cc412c82130d963af4114ce8b12dd084e4f5809d105e20ac17d86af0dd2279473d8e95185229bc53985090c9237c426b846d08d60a842d28439039e08a411385eb0426185468b861084b30984115c2fb045609bc50a83611c32196c1a58a75059a0b2c09b81e712de02f475b86cf0dea092c30184608457096411542af813602840d4852114dd096650a8eeb12de02f45248ed1136e0b6c276422b9da20bec524890d142a09641c78a1513d60854486809d066209ec784868b05b61e6436f82af0d7e1b9c0cc822b044e163c6c142af942a27ac10a86ef055e25bc05c860318f10e3e4f58215013a0cc417d837118961c5c28986af0dd229cc4f282270c923bd212cca491da2243419885df04b21abc38b838e8bbf0bec5a8890d066220bc415835d0bbe314c38a838f86d60b6c4db435d8172182c1c7425981e2043c0cd851314e501ce137818f06820d741958c6d02120bb414d8dd10b4620bc32f82cb04b201ca684cebd017e36a2276ca151e0a342438a836b060a3bc412142af98a602f415784ed03653c363928e7a93cb03c4087819b0332144c04e89e49e1734b473d423d864208f2784ceed0172180c4f58c791d263a5a2efcec70bbd3c1e1988e7a98f3285463c89ea9e0b26dc0f48a148d13180c3278688842317241084eeb86ce14ec7754f0380b6018c0c143a9827a0ea424f4f0186e23bfe38a8efd98a63af277dc3f3074a393277cc34d1d793bde27c850508353bd60e782a09de714246344d39867e076c323829c855f063462986ef055e1c3209ac1351a713b6602d8088815f02bc76c4ef18dee1b4465d4d5586ce02ec6aa4b5183b6191c15041d784f6075c5a8469b8d361bb26f3c1311bcd3b9e1d284229d9f1bfc37781e905b63b3a765c189030a017404445df81a22d0c16d8eca8987130c21b8cfc8193177c3238678818f0324063407384de063c1a081091ba20a6c2d1865f03c201cc0208ee69d6f02f41a98eb68dd71bac3624eef885618043134eed81a23b1c5a14eeb968a385a767cde30622090a2ffc0b906ce14ec77485fe968b06fc0488ec28e7b1cf438e45ff8c1e182c19f83670a7606440df8ec31d9e02442f8c33f0bfe076c11e45e380d201c2119c53b18bd075e53e8223067e08c41958b01046608bc5a7829b1dc62cfc2f1858f005a075c36c877d0be20fec1fe879116893ba60df80951d853b6e1b0826f0bc20b1c230865b1db619ec5e1860b0c1e3a0416582cd09be1e24665801f02953b9e27b81a89dcb14bc5dc4ead98aa0dc220bc391082d34f61a5834d127507e60fc80651aa934266298cba98f3085475643299d02196c69e43258726342218dc32506360ca463c425d819a0972771c32506360a72063c0c700413b8607f80209dbf06f42ad814e84e709cc3194edd804a058c106876e8d7b1af438e42c784e619041634d3b8cb234ea76dc6470ce9383e65d83531c1d0abe12182af03593b6629081a89daf026c0d446618d36) (ReplayFast.packedGroup 6 0x3b362f08ecc9b1b058425d405380a600940b1807e808b01146c64fa780da38e2689c587078e344a7d2c5830edd0a6602482989f4716c451d438d87fa0e326cbc3c71b2d3e862478db09eaf017c7ab4f9f8b42315a7cec11b1c3a04827cdc2f906ad3e6619e81a097532b1c105820517513e5e34a8d789f2b03d466987129f270d342948a849e9702fc7a54f9186ce38727c7c35b0d093e3629a8359037918ee0938bb905b23b4224ac4951ba515962b2863a9f1718945f94bab97562edc0fe8ac89f1314646ff4f259e4a0daa5e4c1e91791371e28e846683af004c0eb4609874a371a2d9c5b30c1134d669a85429f0f049c1a8822c98af145c25e8c569f0b0bf44154f8389ba15627c0c3630a76355c0de8131018d3b6e25685489d330d9434145bb8b760eaa6ecc0c51bb138a619a819a8e1b0bbc3864de785de3b6a6aec51f1c5134561058d5c99cf063c6734615867a3452080c1011bcd087e10f86148d23145c74c45938062164a2f7c3350bdd0c2e37b830a80b30164348499d932e12b44ce429d853a317414d4f7f866e06722cdc59b14ce129c532459b895a12cc538425985f6096207fc0ff0b3534ae05e8d2a9efb0d347424f7b802200240584f799422129c5094f7794b2129c52e4f7592da129c4b54f7380860e72611c64718453a96752839a9847076c2d34ae5985a2b946118af89ee3141427d846a9edf03a408d4d7d8a1a26aa08ac3410229354e21d8d5280fb01f40b64c2d94aa30b41dd8c3499af29545728c2387722baa52ac3c1078e308a150c2a119ad166e21f8d7c8b2f165c2cd829c9127142c52c4891912622442578a54912712d425388929edb3db445184af14e13db625a84a711493a960248ea49d370cdc74d4f6b813e22aa6a9c2711aa53da61a9897c9afb09c46be4f678a1e14344824f65940239ec46f45ff8bfe2eaa764c33f1d913d8e287850b12113d8651c8d3d14b93d7e1a98a008b3b16741cc4ee180723b840454f5d86620cbc46d4f5b96922c7406a8ace9eb301847abc03b01113d5636481b0845b14a411681b09ea7028404e88b49d4b0cfc02180471d493d4628689669e9f14345294f4d86a60d444f94f4b8a520d342a386c9036534ae1a98d2a9bc70d3c6f14f498a1a142c5354f478e8e11fa7a2c52508fd3b060088ec09e6b37b43928d3c8c7318fc31c4245842a091277fceff1d2d37966778dbb034134be08581a898e70d4479a4c298a3e379232fc33d0cbd032e0658c28812b02546394275803209d46974a199432264c4c582d5133d3d0e054810703413c4e1b385f31c62053a118c3491e2503ae740833d1a2a0d9c29d81bd058a31946ab80b9031e03ac1958095046206847188cb08bcf002c2f34f4182ee06f237dc00b00120332374c63d0d15032e00c801301951b861a98e86839b0734195463186a20b5c13586fa81d703ac113c6310399067e1358335031608541a782490dc21bc437984e90d5e1ba4380819f044e09f415b4f3f84d63cf61a886fa8347148408381a29e77376c1234ddd8c923772057c343015d3ce605f80da920f03cc4834f379906377a0d1c0ab03453cd636687010bd53cce10a83330d2517ae13582d90bd50ad613583491af2394415a4f0d9e1a3af2798c2d51d613c4e16a8f129e37191478d4f2f8032004c0674f238cb23c8a796c2d9056d3cae36286ad1b053ca6078846e850b0cd407982850cfd3c9e13b82ca850f09ac16a8286920f03dc4834f258d8237b20e0c0cf03813c8e2608d0a8e43193c3904f21825205aa763c0bf1af539fe0688b009a870c641664cd39d8e1b0a12dc3491d2d025612d809493cb393c09b89e51cfd093613b863f19a5092e1268d42848f092c18682469e3f197409f8471000a127a20bc42b082d3c76784850517893c6e1cb85a69e273c4c3904f198c8a18fc3064f179bc63c4e728836a9d57191433e4ded866a144c07c819a9af30d241b741198072046269ec3511d55307e09881cc979f082c60f46fd809235e2142c6c30dfa0a1237dc12d0a5a0adc6f681b0850f0dac37d8286946f135c33d4a19979e28641708a36979f0b5c16d8a1e8c7b003400980848c7319142c045ff9a7a2f3a2b0c63d0ac218e205ac1cf0bfe02d20ebc0090235073e0088009016900de01b8d4680e7073c74581cf1bfa01ca0a2ceff06d501ce7898a5f00e6229c4b7834d03ae27ac1978a4905ba0dac0a287149e2b0b7c5c44f1384c6073a683c21d014e341a788c34906d53c3e0a386cc9e130e4464a45c58bae1712782cded056512fe21b84bf0a3a0e44233414598a63bd20a0c1450282008277ac3511d79083e28e820e854300fc02082a0995b14746564ac795a62b1c0ff8ac499bf0d9c5a24c7d8122337c2f3c009019d025604a85e6839f31f417c81ce9de30cbc1b84ed18d9a3b1e0a3816a9b3f3b1c6cf829a9c130d847044ec78536168c14f4c7d83ae099a372c06b029d073e0eb81cf04cd177e29684ab18f9073e0e783410cbd163e04d8c8685930d4c03b8e86848710ac31341cf921a163c0eb89eb1da2073c50a82150dca1bbc629807306963b1c12482430c06079c05c896f0bbe06b41b082c8839f073c52f42c9824a0b22614c06302911b9619b86bf0dce066477a8226839f3c140e7422b842a089a107c4c118ad073e50a83390b1e083c137829d053e)))) (q (q (ReplayFast.packedGroup 6 0x7065c48ac902ae2dd2066c98910ad01c603880cd135e12bc4d640cd896a12ac4d9407190ba2184253885e803b224400e401f801a341200eca5714b612ac44a400f801e1eda00bc4f718d1003e3e287b71f7a005c007801d003e153c26c87cd010e070200ecfbd002e00742a68535019a01c200fcfbd18e2155c0c787af0f9e0e0426c801f1026154c54587a68fcb027c58747e38662143c64647e19ab61d823efc32d05c60dba3ecc5330d011f367de84d910311c2e1b0868686ab0d5438547c7978e30041208b528f8738f42a14713866e1c4a385c2eb0e151ebe00b800f07ca021a30cc20d04122b621c2c5e10cf50e0e1ad868280e301c41c18bde80e32d24038841f17dd0e061c08c70803f3ef400f800f09ba133c08d407180e220bc7de84c509b21f1c1c1801f002e1ebc40c8829070a14d43ef814b0f990e16038882f070a146c0c78c70870b1f0c038882f085a18641c247cf899e3ef23e6c129074a2e2a3e5c52f1e6e32ea3e3c071105e1f1626e8fbc8f87007400780b300e220bc3e28821013e1f0a3e2cfbd163a153c2a68a7918e11eee79b8ebc8af70d2c1b8438187060e042bd47b780e220ba3dac50f1fb91ece7be8c551cad1eae1988f948f4713942d647a18a1e0cc47c9479d825a3aca32fc35b1c3d084e1e08ae283830e0c1c08bdf17ae0eec567407180e207043d18fcb0a4e197c3ec80bf069a06cc629875f0426129426b85430a16208a109c34d15f220541098fd28cbf07040388017003a03343ef865f07060e9405f8b468cbf197c292834d10323f4c05f82128cbf137c40c43878c3e2d220e0c071003e005c00e83870382052c066865f0f561e843ce87b30f9603045a48b330256187c23087cc8f67184c73c84610cd61f3416e8c2d17111e860e0801d002e03341c3801f02960e0c7dd8129025a1e8405f865b168e11f45a947ab8cbe12940e0801d002e03342938071070e007c0a587ab0fb202fc1a68b33036630b43678c53100a1a643af84610a86180c628465f8382149c1c38af90f661ed440a865f0fb11ed61c381c10f663ed43ef8af9002e007406687b5095e1e9c32fc42b0cbd1ed605f8b4a8f672be400b801d038203345a48ecd0f751ae638980f50d711e8e2668cd68f3f150c39a87648d2b0e94210465f9fc61ebc03888290aff12bc7ed8f7c8afb1a541b7457b951229da2b9c3671c610afe05d8426839b1d7c6298d3c810b3f6c65d4071802e00747e580cd057e01c43e2857d002e003c00e826504c608843e387cb01820bdc0e680850f3a01dc55842f78a1e1d9a0e6c35b003e15fc3d9865f031e0cf417b82f1039901c6293801d002e03342bd8573001e099413181e100e21e7c3f187e1017e32ec6d686cb0d9e1f9c35786ad1c8e036c2c787b48f3f098c13280bf0f46037474a8e870d521aac1a98c530d5e1fb43f98e4717861edc3cf8d7b0fed1ede17887b68f472d040fe8205175e18945ad43eb83fa2eba15fcfcb0a4e007400b80cd0fca1f3c05f83eb0fea0afc25287e5002e003c13087ef0f46202c4008089101201ec558480188562d223d1c50d014238fc2a142bf8fca0fac3fa8613017e09843f782bf0d52314c77a846110010afe57c880901ba036c03780a1057e202a1f5c0bf07060e0465d835318a63a1c3af806f00ee01ec3d18809101a398431283ea901b129426a85430a1620320e0c01f002e007429d8e8b06ce3c4c0e04fcb803a3f2a7f1c50d10413f860608dde9fbf03dc31d4fdd8a861cec2f74fdb8d92150a7ecc12b1f290a1616f81d104d60a127ebccbb07e63762753c64909ae3a9a7e5c53b1f953f561a5836a9fa7178473043879c620d9c1c1801f002e0e1c5e185370cb205242514fd1842a383e0628e0e9f9f36740a74fc586723f127e3c3391f8d39261b38e489d1f09bc1b08e8e9f9b0eec5694fcb9d163f261b38ec29f8f09bc175829e9f8b0d647064fc38c3e02e25d5cddf0f161afa100c2011755197e32f87b28dc302f437047b78cbe1eda7e0c2e106013ed629185290a4a3ed2386c3610e193efe28185549f7b156457c842f10312c060608b009f7702fc599449b8a62126a6cec3591b393ee629a8fb38a3615527a3c4f706e539a67a3875e95f3003c00b83b501122be2616c12702561f62612cc2d077e0f241e28c2495cf0edc1de8ae699af14dc7344af987022be466b83bf076e3ecc1de862515cd3ede1e18aec99af2be47d98cd707060e041e483c50c4a309266bc38307022be47d98ae1078618945764af99f6e2be41c083830c4a30b257cc3830702335c57c86251f6f2bcc1c18381184e0eec6174f979f2e15223e9c12916e10e1628c83848f7702fc3e94553831e1eec217850309fa154a7d9cfb307060e047db4c79878e31e27dbcae3076e2ba27d9c3c51f653e6e19c8f9a9cd30e0c1c38e689f6b0e0c1c38e690fb136fe04f8dbe9f670e0c1c083bf18410afe1c1838108560faa15ec2bf0579262607b80f31191215e4c488c101ea215a691c05f1a45354662d8cc11aa234c2345c1770d15163629a8554805f16340174faf9f5e2faa7d8cfb1171611e45f34fb188ee11d45cb4faf97da0ef45ef4df18b06172c6f8846c996f0bbc65b4fad808a34a27d5c06d0f293ea63b98d589cdb01747364cb5847e3242250ccb509411c9e1eb8f58871b1c9c017c02f0719) (q (ReplayFast.packedGroup 6 0x1dc45bf8cc10a72015c5cb4d0d8caa09dc1664d058bb63aaa202c0091949024e0498405076530a60c78537086e10446144cf59f1619f2228c39d073e102c20184510a0d204e28384870a9a13820a7c00d0012053a39dc5ef0e76204a66bc51d1dee3ca2668c60f08c1332e26b846105ea196c305860f0c7219da15ac3310e2a1c5c62986af1882056c0cd42ad865a0ad2143c32d050d015602a82ac997f0d3c76744138a3a104a2adc53b0ab512f619684bc95cf0efc5734cb98b0634723c6c5ab0f1932ce2948dac827f0bd409f4539807239b20a1c53902850e0628b8380995f0bbc747431b86420c6a2fdc5fb1d7114261a7850898ef319476f430b8e3a0c2a154c303055109d60c98274856b0b5415a428786920a1a156c203055902d676080b498e316747524231865a08c2634c52b1dcd29561e48a5498a30bec6ee45eb86a217aa39fc75f18a63b1a275c2770c6502be08580ae89870d3477843718e7e26d41b8891f0986142c4d88d7d0a1e233427284e309ce314443184af09d6218c48f89a1069a3df46e58c53131a1c543ef4c518cbe042c4d080af069a25ec624c32f1e011cfe39f89a1179b0d6c718473f86e2247c1a6850b136210dc26184e309ce14dc72080bf1d7a129436786991bee108a2d6cb451c5d0dc628788cd0a1626c426184e309ce02e47458603130a0304212873f0e3e16b44d0834b06e21a0e18286f889871a0c26189a08d0714fc28589b10a1e233427284e309ce13ae74f886309d6247c2d6cdcb01d513ae1ad8e31136a04a4275899508c2180c05f8425190606ba275c35b1c6226d41a88d3d0b5a1b3c32786990d06180c05f8424898735f428788cd0986313c4bd44c386d2142c4d887e90a1e233427584e9065e31445e68c6905f631244da84c301f618fc322860f0c160f8a634c3691b960bfa5e6cc51132a0d24197853f0a1626c46be850f119a2f3443182dd1b9626341b5826b069213ac27487150e2e314c7998e91130a3a2c48f4bcd89ae042c057897b18a226545e6898d18b309646bb8ea6979b0b545e64c49934226541a4898d18920bfa628c65b08c217cc73c8603123e3f444c24c4985a60bd44ca826b04b630b438b891f1e663a2c4c2457d8afa1512622c34d1ed130b61a68f311a792fbe63b8bc697cb1abc3b083749797027c5764bbd81820bda5ddc3351cf52eb62208dbc975711442454aed95c202f46d442b185622d0256dcadb03fe2bb25d4c2f51e3d2e6e2568e8c97030e945d644fd89fa3efa5b9c61f0ab12d6e2998e2a95c72b8c1b84af98a522ee23bcc4b50ef12b8e38e875706e92b862948b86882710ac2094ad9873a11a2563c1bd06c6033a55bcba9158e2f040fe8bb09517145c6ff4a8989563f6253cc34d06d520162968129100911c67d88be117f211f45c7413f827e11c252dc5371e450ba613e8c4d02ce0ba252bc42b175d26ce1a68efe935b03045a14989967e08945a743eb87d62ef244ac26b1e59224616a8f3e90ff0b841b5487990f22b045cd816316e521e643c8ab702ba2e0243cc15902ae2b72430cae715c102ce00880090165217e73581b090bb3a9c6548258853f09bc176829e90af0d347568b86908f0d8c633482f975639ea414c52b074a109a39ac50d1f25185e09484af04590e8e29d8fc88713195c30b8e9881b30fcc35687350d320364200842300de0e241d183ee904713743fb48219c7a037240cc4af0a892056301868e901b0cf428d8db3101a0dca21fc5250ef1050e21f81430939204e2578e8c901b3e340078ea088d714cc7c7446788d6398c233480b98a63102404c5370d0120161a68ed1036120066ec8cba8fef146c6ff45df8252177a3d9c2c11d7d020e13e87b28103020c04080208cbb197409f849e801f024401f800e8feb196c67a47f380ce32923f7c0d7188a06723f6c5e10ce51f9e32d8cb88ef3142c2a2455b86ce156a3aecdc3099e312231bc5291eaa150a2c8c59106f232fc0ea86370bd91bf62e08255057a07ca007c00f18b11b960078f808c87003c7644639801e18e20a0c00f028104d600781348c1b003c78c40c7801e031a18dc00f06350d76007835c8bf3003c68b45a9801e17e22c0c00f0c190436007810c8813003c7294113801e044a203c00f19a10fd60078cca87c7003c2c04021801e0082082c5b100a216241038027020a34c41f1807f05b235ac6d143e38b121a9a082c5b10b12081c66440ff993e15dc1d840fb8a6e196434040e199520fdc2018d930dfa1f9c0708ca907ee100c6c986fd01f604146578bdf1952100c204877881f7364c65485050dfa192469440e1801e32a41fa83f70806101c20485051b26110c37e827b009216940e383e30dca022c0108ee102aa03846a980ff1a5236c43218b1b17ca3ebc5f18b770b0200ac2d480fb1ab11b9602f805d0dca01845dd8b8b17ca3ebc3ae8be287c732a41f1840317bd1f9e3f38d0d1aa632bc0308bde8fcf364c65483f70806102437e8bdf1f42354c657877980ce3d6a372c0611796023c7d645658b0a159451d448f81ca05d424786e500d61de41af8d950f9e0bbc65947cf88be05d46b0475388be1d4a3e6c03d07351f16013804f00fd1ede16a8d788f67056443c8847025a21fa044c06101111ebe01e8d468f4f16c46b44553817e248225ec2e30f650e0621b84bd08cd) (ReplayFast.packedGroup 6 0x9462e8c03011216145e381ed08be364c5d9817d00aa04145cb8ad502e204ba0bec02503da117c6c98bb3178e02240298c5d180605f456a83c1004e2f9c6c5848f0daa2e5c62d8d1e82fb2f1c01281ed08be02240be812f172e347c37186df03a504be023839f0aea039402e812f0041074e01281ed08be364c5d980471be62ffc1ea805303a6079c59141ed81120b4c2e4802518ba19e2044c02517a202240188bb2811302245e8412f808e0f546738ca68113022456a812f178e07b41e0872a83db014c4d2412f81122b540138053004a3174601858500a204bc0aa817f17f20f2465e8da2825f009462e85c90ce604bc0448ad5004a011c548845f07aa0e7c2b681ed07822f9c5f8848d04f107b6012804708be37cc5ff83d501122b5402885b100a62a4442d8bf103da103c201840b01d22c8c40981d317ce1b546a880e5172d04be0448ad500a60094009812f17ce01ac5cb81ef17f207b45f841ef8792057c42d41ed808e117c3a983d502360a3c207840b034d04be00980510b62009c029802518ba300c2c283c110b62fc40978b5300c62e5c0af8d5117f21b546d08752825f107c30f8c00811300940bd808c80a700940298bd100622ecc10581ff15aa348c5e340318b4a0112012c44717fa00c45e881ef004a014e106820300a500960448be703de04bc5cb81ed00622f442238bfd16fe00946018edd0502014e56a87af178d00960f7808917ce00c45e88025088e2ff45bf8cc308ba2b546c983c100a61b5c5d941ef81122f9c0188bd1004a111c5fe8b7f076a0f8420c8ad4825f04bc0f6c025088e2ff42c4858517661e1c601412f80622f442238bfd16fe02245f380251dba2b5401e82d0811300c45e88025088e2ff45bf8a91079e02245d985c71b262f1c22e8c03050203867d08b96811302240188bd1088e2ff45bf8589189a08246b4408980622f44012844717fa2dfc54885af0b6216ac5f38bc718020f3c2e38d950f0a174c12a8bb3172e11cc56a8c8f189a013c0ab80e3054e04ba018c44717fa00c4024c5af083a2f9a018ca9100622f1c0448bb30092169411a85c71b0e07845f38065045e2d4c065c6fd0a7102260188bc7004a032c56a844717fa082c04440cb807a0f840c08d3681130094044866f180502260188bc7004a111c5fe8b7f0b261b5435a808901c20ed41e08be70e9e34843c28d1b172d02265bf85930dbe1dcc2238d1917f900c62238bfd16fe02245d981ff01962b540288031001600240218b2303de300c2c986d518b607b406a823f019e2d4a0f7c66f004900c60448bb3006200940f78c030b4211741cf822587ba2fc20f7c44717fa07fc2c48b7f1956164a0f3c40f17e1032e0658024806302245d98025006203860da8ad480630ed42238bfd03fe079c012805107822f9c5f88031001600240218e391646038436a8c5b03da08fc06787c681c300945bf859303a6300c7328bfe806300945488e5d17fe00c4111822516461d6c207856d1b32073c1d68459090e09e2018ce5d17fe111c5fe81ff16fe00c40f380d30daa1b6462d877d03da187c60087c719721ecc1fd856d07390226012844717fa2a442d28d75164602241da8d9308b206d456a83c117ce038424387f301aa2d4a0dac3b51a050226012844717fa022410281b4811301242d281e11522078c6c28d7516460a4c6018025088e2ff45bf8089036b2b54065c3e11a0502262c28051005617440f787710eee0a9c62d86a503da01fc06a823f02aa055c5a98b97036a032a012c44717fa2dfc5488bf901122b541e4802517ce0ba45e8841d0aba2ecc02482930b8e300c5e38585040a34ca2aec44717fa00945f3841d17f2022456a83c916fe1624105855d1a662f1a2aec44717fa022456a820b004a2f9c1748bd116fe2fe40b283c90e9e060c42d8449879a2fc220ec5b10b562f1c7d58c0085d300945f3844717fa2fe40448ad507922dfc106841d176604146b782e9178e16ac1538c0104aa323a20ec44717fa2fe40448ad5041a00945f383c916fe2a442e38bc70aba1072012cb7f17f2022456a844717fa0f240128bd1083308342ae8052804b111c5fe85af16fe2fe40448ad502ca0f240128a9108322ecc024829318061614224876f0e5a08145cb8bc700d2361a20cc1651a2902265fc8419176602245f3844717fa16bc680858916fe0f445e8872f088e2ff42d7803d00ae35cc5cb43d1841235ba044c03d07a20222688cc97178d340601e844717fa0ed41de808917cd10665fc844717fa10641de8be70e4e2fc220ccd0117ce1c9c1e884189a0338545ff85a51a0200f40f08223088e2ff42d78df08833385401e85a503c635d46c98ca90a3a10643248f709a030fec1298ca88f670f34680478788ba364a395cc9717cd15862b0846d0efa1e1a29cc41f1801111e3128bf0888b083456a429185220f7e1f28bf0852300e4129c3df17e100e65fc83b517ba34445f385af00762f1c2e98c0100722f441048bb31c2a2ffc71b87730ee23224660803300ae2dfc29c8b968073174c60085af052200e45bf80330e46330402b841f172e2d4c12987b2852335b46b9815502f62e5c25d844716fd00ee2d781ff04062ecc5e8803b1c2a023c6b98bff18062e5c222805709761cac0ad8c8916fe00bc1488b23046e35c2688c3d717e11e4e2d787931a22))) (q (ReplayFast.packedGroup 6 0x432028c0150811013600a8112809300541f14021802a0082022c4130a0a3c22020c42f0ab100fe1f38558807705d46314039865a30b201bc3230a061a1a01ac2e11d35006e29884c50aa100560e481cb002a006c01a8e8b06ca184c12e4035839200540e3801b0ff2033c0608b490c4a357c3f44033825a2cca017c53516b63b0a016c1291f7500a62458506804f14d42168556804b37a47108680800300945ee844717fa00041da83b9078e2f9c5f88ad5004e325c3938bee804f111c5fe802517ba00041e38ad517e20ee45f380270e4e2eca013c02717a200041da802517ba111c5fe83b917ce00d41e38ad500c20f0c5fc8c97178e34945bf8c4d0daa316c6c080e0804f111c5fe802517ba00041e38ad5078606d45fc400197e200945ee802d088e2ff42c3800117ce16bc640802f15aa00045f3802d004a2f74014844717fa0aec2d7802707de161c5478a931a2639c428885d10ee20fcc66083a7086614ac388875f0a8613644db4001888e2ff420e802517ba00b42238bfd0b0e332401383d317f2111c5fe802d004a2f740178ad500521284601803716a6019c01c803b164600040aa816902be05945e88b9716fe00cc14a874f01ca2f1c6488d31047e0a9c06780d11962002c0db8491023e1db4676403b805e2b542238bfd1b22336c65a8bc6807300945ee802d088e31ec5fe4037804e0f4c5fc844717fa00b40128bdd005e2b5401484a11806161c01b8d1308861a9c0178ad5005a111c5fe802517ba01343518b7f01aa365c591815502d2057c01f8bd10d662e5a01bc02d088e2ff40128c7f17b900c67a381bc805f2fc40168027088e2ff40128bdd07ca0f5c5fc879317cd00b60168bff005e00c456a402f805e2f1c2238bfd152208341058bd1006e2eca018c027088e0a445fe402f888e2ff410281ff00622b52016c027004a111c5fe802d178e0814017402d804e00942238bfd005a2ecc105802f95aa0f7c01c402d804e00bc0128bdd088e2ff42c38a91005a1e5460085ab1b0e01041c68b22805f111c5fe8bd105221112016c44717fa2a44008800900ca017c0368b5315aa2f9c1068bd1046a00b411780ca805b08d40ee81e1051215b42b7825103e6088415e4027804a2f742238bfd0b0e2a440138ad500522694106820504162f445e38bb3005a00dc5ff85cb0ee63224738802f07f62c8c0208237039e361a01bc59f047211940ef800b00120a3414481f504a215dc11082bd194100d62238bfd0b623442019c051009e2f1c3a78b96805b111c0248bfc804f00cc0168be7004e2fe42238bfd004a1e4c5ee4027888e2ff40138bc7005a2f9c7ab8bb30b5e017c6928b7f1a060f445e84033888e2ff401a8bb304122f440198d0317f100ce0138bc7088e2ff401a8bb304122f446918b7f005a2f9c2d7802517ba00cc3918cc100ae125c5cb4035804e3d5c5e3402d9a22009e0138bb3088e2ff4016820317a200945ee8f591a062f9c01d8bf8805b00b45ff8027006338545d9402d804e2ecc0168f5917cd00b60128bdd088e2ff42d885870b9e1dcc644802f16461dc462d85b708b631b2013c44717fa07fc0168773004d00b62238bfd03fe00945ee80350dbe034c2c381d51912165473885b1038a01bc1bc802d17fe17b41fe8591086a09b431586b101bd00b63118bf0804f00947398bdc804b009c0128ad504a600b2012c025004f111c5fe4025804a00b41da8027178e00dc5f385af00621e446018bf107ba2fe40228bb3041634540e1816902be1dc45e88b97198201a41608e67196101160128031005a2fc41ee8bf9004e2f1c01b8be70b5e0ed42d28053008a0e840348bd1088636345cb403197e200b41da802507ba103c2068bf916462ffc0188bb304161b740aa815f01122e5a018c40b081e00b41ee83930722009c5e3806f004a011c0298045002601a40c387690235009e0168031072601540128027008a2eca013c0270d4a1ddc10285b1005a0ed468c4031804e1a943bb8205005a0ed401287911f46300a013c051040a00b41da802500622ecc2c4802700fe05545f883dd079a2fe45f3815f172e039404487911806070c3b8805918b6018c6368c90811303940238391081e102c3b48ca680630154018802480ab081401683b517a204145d9808900aa2c8c11b8ce117e2103c1d08dcb016d02262d8802d076a009435086a518b61ddc68f8a3b172e300c072879103ca313c14c405580460ed472d8bf107ba2fe2029c025008e2a44029820d04162f446c38bb280a7014c3ca8c0080a700dc5f385af005a0ed40128047152201545fc805317a2361c5d98089172e057c02b8cc70f8902260e48025008e03940b982c11942031c20f8b5280ab08940164053804a05a468a8bb30b4a35d47378b2317fe008c7d24037889200b6012804718ba300c2c28053011201540168ad5006e2ecc0138d8b0dbe1dcc0458df317fe1e34600812f19ca2f9c03685be825f0f241e08bf917ce3e9c5f8408b806e2ecc044802518ba300c029802d15aa009c6c586df0ee61b6c3c0827f0886117c2b283c917f100de0128c5d01120b4c2e48d9308be19e2016c055004a011c02f802d176616946c981e3021e022a016c12f17f201540448053004a31746018171004a31746018d8b005a00dc59141718dbe1dcc0e1872a825f015469f802480ab) (q (ReplayFast.packedGroup 6 0xdec1be865b1c1217cc23085230c061f7473c87fb1976031414740c7818e0d341a482250fb9031e0e981ef004e143c0638825104e129c2928253100e00bc3ee82390171094e01381ef0a1e118411cc603047107160f780271bda03e436187450501031e06380270662209c3d68015100e07140e587ff04d6094c32788910fba1fac7458f170ff5094e7408e790fba06dc3fd41cb89ae0bec75382590c92169433b882b00b2217430585fb1aed071616d87ea818f07bc0aa81d3018e209c16e84af100e17cc0e240c782aa009c0f7850f03160dfc1bd8827095e14940e28e810be6193c4038f45039604ac3a883130e0e0ada013c027018e20b2053c1a3014e02ac03f825285230b8c4d9428f990610a2091c12d1a7a048c24242898c9e3e3a063c7c105120a3406340ab814e02ac010428d904a129c0f64289818e0a3440f82890f5a3a7c40781d30102209c2568816851b0a243d68e9f101e14340e98015104e201c146853b06ce3a2c2d6428d86f20df43ee8d3d0d961ccc200809b1c5d0a2625781ec810310ac040428186f20dfc285844c818f031c0f6c1ed04b509b61bf837d031a14a46b1425b904e09565e6880e83db209c0e9c6590a6e009c416837b06fa38ac07d8e810ff6074c30187dd0a4e03142148c83036507861bd837d0a4e108209ac60f01f5031e3e08135018e009c1bc837f103e20b4292850d03c203c408588251a6a11320f0c027105a1434292837906fa07842a187610e66100405087f1068606820f0c027105a1434292837906fa07b2063c13504aa06ac0638e9f101e0d340f04255818e1f740f3c10b034a068c12a40c783de149413687dd104a359c62781a30ffe1fc40f388070502203c16a825b0e2a0d9c06386ef0dfe14243fd42818346142c290837906fe0dec1be8d4b190a03c4053844d00fe1d042ea878b0176108a0f3c50b06f60df472780bb03cd09b60f7826d104900be1bf837b005d09b6285818d0a4a09b4187854304f33bf43af426d8a1614941bf837d0e1e1d842a1425d869a312212ace2f0632029c080807f00420c5c26b82539e0606e2128c36300ca06e209ac1350f5908e61bd837d08421cdc2a1422f867a375209ac13502521f7409582258be6201a09ac1ef026a1f0411281410fb904d609a81ef0f820894117423585520ada117c37b06fe149424087510e0e203c41287dd1b9614ec7048e810ffe1c84403422586f60dfc29284810ea21b4c05f81ae844301343c741f5842a044a0f7c027105907b604d879f080105067e280ea826b04d40a041e78a861cdc21141e59aaa10a20e4c07517d105063ee8027105a142c1bc837f06f63a043278f450e921d443a18707089a03dc3ff8fc5101e3a2c2f987fb100e1fac09582dd03d20ae209ac02706fe0df40c6852d025204d43a886970da606c418787550a1620b2013c027039205040f287bf03da11ac1ad81ee83cb079c0f2802683df19ac70041e78282079c67584a503da12a43fb87b883db05040e487f70f7d05060e4882703da07bc29681e70a26009c1bc837f06f611ac327847f0e921d0c0a087ad089a388c07c87fe83df009c0f38ceb095212ac3d28e230fea1ff479a880283db009c67581ef0fa21a3c0f684a516e507be0f38027095207920f6c02703ce0dec1be8ea103da3e320f2c68f08d6180c32781e483db049405d8e4c83cf373441241e586fe0dec1be852b0842392c23f41cb86fe0dec0e541e38a9a146c6a58db7031e1a3c0498452836f0d4c0db41c9979a009e013880e810f30a4717402f825a34f40918480804f00bc40f8519004e021c2628087094a13740e24087810e078c7c4802f19d620443d4881d03ca145c40d84a90391079601780cf03be1f520f1c02f0a62078a043c087005e14d40f1c551103d021e0178ceb010e3e24408408782aa00bc675807903be1f542168551010e14c425887d6810f0de41bd8af3185e021c61341c986f20dec5f08bd902d30eac652856d00120e72017c1c90ae600bc3fb816883ab0e741c041698a6638ac0b441c98a6638ac0ea8169005e1fda0b7c3ab1ba607220b4c1d302de05a43d841d583c600bc6758e811f7202e46e981e503aa0dec0b787bd0952187c61741e582de1efa0f1c02f151507860b487dc83bf0d340b441d582de1ee20b4c0bf02d1074e1a5834d0f91072e0868d9a805f131426e8533094a382401781c48393183c3ec41c78e1231dc76083b2805f0d9c3848ec1005d07163d68827038a1f72043c03d00c2021a0e2c52d026a048c7be41c3880a0e6a0dbc0c502d106d60958230801f146c1a183f9001e0dca0bec26f05da38620b9c519004d05c629a851b0aad05be1bc837d1e0e14546df416986f60df42978ca30365014e1fb8052828314b409a87510da60634086830f1d0904d61bf837b02521202097c07705ca05ba08dc5270e2a1c743c58757084a139c2a14113869e3812086c37d06fe1c3a040c39109aa14740858d5d008a105421d843900a2029c04085d907e104162f0842b07e1022629a808903790386206859c81bf14543b340d38686069a067c4dd0b19005600a8cca801f00540074081802a0202065c0151019031e00a86e48117005431c4089802a050203fc015026901b600a860c80cb0054063405f802a0d7202cc0150bf1015e00a85a880ab00542c04053802a) (ReplayFast.packedGroup 6 0x180c7c68dd7024a067c52341e3801e208c08ac01914ea045412f826303c5097e12f811483d702ec05e8d5712d9045653a8a5d003227a40f58e8b12da0d3473c865b148e3af46298715022a3a5a0f5c01903c600644f48a13042a0d2c153896d017a2b843678c530dea1c541248e970c061184523811585b626d200cc265003100ee01d87f680330064136890b022a06c47018a6c836325b452e833116b6284c1a58f0c822b006452e8b5b001e375c7408709148e193c0928231055228b206ec33503390066132826114ea29740078a13069600644b68ae10d96314c357871501ba242c1988c4306d603c408a8a2d1bda0b545388015148d04560d889b505b6291c1b08e0904de118416385030c1e190a06ec00f14ea2974509801912da03746278a6c81bb2b84629875f0e2a1b2c3578529069614347838aed0a86242c04d80dd145a0cb41b582e1136903761a184a50212045417d81b10352166c41584fb0bc2190433d865700b2015c3058eae8033003c00c8a6d189e242c1988a750a1e284c1a58155017217cc3018e81148e149c060864f055228b416a823105020dac2a187150e2e1c6c377878b0d5e1ab412384271bda03740f583bf09750aa62f981f900be176c05c81db0c3e3b544da401994260064153c00f06ce14ec77587090be61a145168125148e0a66327823080bb01740a9403b8a660d9c3848b4500750a565b980b885270e2c200426d9046003a12fc65f001d06961cb809b19ad04061a18f42814f135c0d2810b1c5e0c6408080a6804f0bf430a4007800e009a11ac3750d923bd20d6c1f30af215b432685c481971c94723400f83ca380c0658a5d14da0794007896d069a06b450985331c4e180c05f852f0f7506b6007896d114a032c52e8a6d03ca02f41a6823506c2291c16e8127011302240d6864f0d9e314c3ec86f50e2a180c13642358a6602f434386030f9502261a682dd024e06b436786cd18a61bd438087150469003e0f28b5b019629745368a13001e00664858f07013e3caa007c1e51f7214d40c883671aae1c240078ec3168a02240058019012e318c229811e819729b40f280cb052625b2129c2631425032e53681e501963a8448580bb0a2a094c12f876713d1094e53681e50196242c28a809f1d4202ec452825313d20cdc3f780771369094e0f28f8d1d420d6419d825306ed0a4e1ad80b512160a4c5ad8a128527027c6c180bd0d521aac35b86af060a39ea013c0270ad5001e0138006851f36641ea8c62820b0e44269810483cb079453a428d869e22520f6c0651a0d07960f281ed0a76297445280b91d0238ac301860f0c16194432d80591426291c2ed834b0a4e030416e826913d2015c140828d0a86046c273868306d50a3645284a509723db46828a67072a308c17f428186961d7c3b586ef0e3e09b61c7824884d30d2c10a8ea31d2d07b60f68a7484b709ac6f141ed83ca14ec715814103d9094e50988a505e6291c3748e1b14fa26d20f2c1e514e9093616e8ec483cb0794126896d14ba22943098365069a14a401b8e790c9e118475e8a470d9a314c16e8127038a1c0438a82b7145a3a5c1348c6b13d10936452896d14ba284c294834d15c202f43678c530dea1c543af824d13d2096c129836a84b70cc4196890b145a313c6e58f6d04ab3d242a1425385ce26d2126c2151d2e092416e860308c2291a0f2ca7504c607920f7c35b1c19079613281e5109e21cc434835319662ef4684889d0b1e20ea0f2c0d104ca07b44b6852903ca07bc4c080bf00ee2d2474a861f08c227e20f7cae1017a0d4c10a86cf0d5a1bd412486030bca13dc642809b1b0507b613281e283cb14a44df81df12ed078e4858a13177a27a20f0c1270c6d077e05e82c883a7386c65080690ba9044619e8dae816b37146db851b031e14cc347846b1a4e1fdc04981e31c26141a044c3411b66146c741811101123b4c05a8d4881130d7c044809118cd07260628b32838b31cc5dc41b185f62d42067c51b019d062e06280d116a9040e2868546818f040c78440758b8601d2017c43d0091009e0138709005e3a02013c0270fb900be063837b0391009e063802703de143c294818b04da1514187875f0ec208b462986af024a077c407802f0f5a04a433f8bb9104e1ffc403866306a900be01381ef0a1e031c0c5826d005e135c546402f804e07bc28780c7031609b41848529061e323401381ef0a1e031c0c5826d0a5215143b086af061220943a1837f06f2112c31a81c50ffe066c078880f1f8e201c017825a8317062c14681ee831707b40f78529018e009c287869d031607bc25787ad08e60c3c294837b036234f40928479100e0bd432d82cf08c62a820c5c1ef0a52009c287818b06fe0df427a86d303a612bc69e87ad002a201a0e9c02703160df41bf81ef0a1e14a427a86d3104e096c62081b7824a296a091c5a10731043632484be818f07bc293810d018e0952086c0c703a60a9c086868d0f2e1dfc41387dd03de15a469e81230d9e06dc34c85b303c1043601381ef0a1e062c1bd837d0ae63a0405c8e8b00be195c30181f90bb601d4126810d0e720792126c3790ace158c1bd868d0f361dd454e8a9f0b4a173454d81ff152d01d6649807500ce0c52091c1ef0a4a0dfc1bd8122847319d42ed84eb0091089604586750bb6093402441d3900e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd467b860b0c1e09d4112801f0296047c0e781a8891b059c0078263025204ac09284af0a4a143429e83f51266244c3e18eba87eb0d6c32d84611c120bcc305860f0c3a187c27f82cf1a1a19ec1128239000a174c1fa84e10b420fb2243c35b0cb611846ea82f3087e39e430782cb8632178c165443f86b6196c6ea82f31a8510e61d28a30884312bc2868f4d0c6d076632d84610c06182c307895d095e1494286812907e610e421f85430ebe1e2c3a3842103b20e9450189ff0116134c3f6443f831a149428683f30a8618dc3af830f0f1610fa242c12b0252252223dc26f06c2196c2308de705de39e4305860f044a138416643ad875a111a236c147088d11961a8863688c7149440c41038a4e040a22ec53b06ce3ba222dc0bb048d0ca67458328851b04ac14644598a1a114e25785250e7e150a224c911088e24ca16fc66b17f5050e1a7814282071c743ab810282870b7c0a14447825605b2222c4af1e4110fe210847b0e210b3633d82cd0596175c2f1428b86a6185a10ec21d051509361a6824c86771c54116cc531df10586198850f0a520d340b085450afa0cec116416d80ee0b7c0b6443d942e17bc47843a7916a19fc4a140df85b2037a15ac32f0e69059e71983a682c30cc40b382b51cae1afc0b0880a82cf310c19882b502ce395a21ac529086910ee3ab86f6848b0d3c0f48244874f2f341d343d38a4e0f4a21cc5291fad10d625a8fde885322ec5de892e884f27b433f88e0883b02847b544198b82178a120cb4b04822fda20ac09f0142233a203c52702050cee0ac87e08133101c04c42b58a1e0ad214bc13506750a2e14b828a881b146c6fd41b18aee06c2205c4a7087d0c8619683208813015c00741ef867207ba202c3670a110c2e197830a88030d3442f43fd8a2e1d72066c15501990fae296857e87cf143c2a143e587d603ea1d3c573074e0f9410c8877127a0d3407d8bc3026a182c4fe833b024e0f9c50843e5940e0e9e2b983e5069614dc5e183e307fa196407d81350c160cec7a48401024e18dc25a83a714d510061d38a4287fb3d444b380fb026a180c305833b0a4e25ac25a82038a861d7c3c580c104050f8e29b885107c6227a1fcc2e3065a0daa1f8c5270a850f967a7857307ca14dc32c80fb12ba14a465d83a718a61d7c2a184b5026a182c19d8a4c87d704d4305833a87cf12d431b43e5911e14dc42483e38cb20e9a1f0c88f177228ca1efc50d03d50f4e2a18e3d07a50f5e1a58ef087a702846c143d1865e0db21e7c349069627f21e6c2730c8e012213bc27700910ed65d484ec83c312d40f0427984f219d209cc22702710ece3058048875b051c3b1854287530fac56743a18c322bfa101c5271bbd07ee2ff81fb04061e220fdcbb103f62f021c9c15d156505460a88ab31592059c568438f8c8a2b621aec50d113d015e1328056814b14a404240998042029404c42198a1a283a069c21901a50c8e140854286430cd447e42a78182091a151c305022504be07b84b5025e150a02bc0fb0a6e38ac2b980d100ae0dec1c341db869a0e82056c34905aa0daa02bc2230a6e38ac5e181350ae6196471880fb01a20c7c18b832106460d1c305805707f61804627800106760d7413980ad071e176c15381db0c8e34e461182a305f63dbc208433b81160cea1aec6031ec60d742948ef9017e1b3c6298b49169e1a643af861b08da109c2a18b4d0ef616d41de8fa886bb25ac4a3895311760cb416a8f2480af03ec30586031c620d1c32c8573026a2f0c29b8e2b072609cc02480570bb6191c611867309920cec1ae439387260ea41f980bf1ced0ea64a38953127a0cb416a852707e603041b5873d08490e4e5218967144e0e4c77c43a787e6031473b43a19d622b821c9c32d1e610e3e09a821b00910e36068837b16a90dfe73d8a3286fb03445a4837b817e030449a43798bae0122056c33f01590dde27c8ea8855f191c2ed867c8437086c157435d87321684638426d8c9609b21aac437093201ac685433b8982196433985e105a10c4e287837485db3f0445442e98a1e23f2168c4c1086e14dc32c8a5b101231bc24c413d893a126409e85be855b07a415642c985920b441dc8fcc85a32f8c1e38acc85932f545ed83c1159509061208bbe857b196430f8808827f197464b813e857713e46bf42b983b63b8c2f842a987ee0132153c3210be1084e57a8c790426308213cc56d0c9909b61cb8dc682670cb43db40a9827a04ca052c0a50151097e29482790a8d094e16a832d1f2d085e1908c65080d06ee26583a8828707a415941338266008209cc4070655034e052809909f6034a048c4cd020206ec09c849f028633fc03384f90042024406941f1866a3c320f5c5290d3a2b820f1c0130012047a0d8c0590c1e0e0a097c1f1025d067e060882e80a702846844045882e104c0228f7b00a503b602c8e98815302a401040c78876031a06fc0f702d5019631780ed088100ee03b82e502d900c61b182170686040400c825100ca01fc32981be803304c407e8030801f003c00c89e9022a00ec6f7890b033e094a01dc03b12da045400c89e9001e2d6c50980bd03c6242c0d88a6d1f12134453885130ecd00ee08a800f003227a45ad8d571c0602ec53680df0076242a0cfc68f0c06027410a81eb033e383c4b6419f9c4628b4235864f0d1e) (ReplayFast.packedGroup 6 0x79c1d180970a0e1104150c57100bd091e4e08e4311cd029e19480a713e20aac17d89c100be191c6ab80bb05420bdc47340a7814e02e42f986031d02193c50d80c1131a0b6c0f483e3048e0c0c24186f2814f0ca405382ab8a760bec02f864719be0ae2134c43b0a85029e25f836919f60d2c19489c9042a0d9c05c85730be63a04301800f1436193c29380c1177a1be41f08ce304d223b427884f3144e1bc43798693014e1a5c1558e5f145512fe19482fb0696017c05c85730396191c1578603001e20ac2528d5701760a847b184bf13be0fc4265c737105112fe67186f709771d5c1f842a19ace0a8470b420f8c92083a25ccc551ef912d632d84610cea182c307808a892333bc24844ab84d607a469e812d1e09116e38186f508b6355a077c31901dd054e006800902a5057e5bd8b7102be2aca250c0470739125e4968497128903960728ccc892f074448e449199c2382c20d448f9c0e338a246cc531dc912262558f94887b0fcc21e44838e02378a232c35f13c9118e6ed8ce286470cc4191406d80da19da22cc0c1017e2112224c831025a20e2202c0f11b9d0db61b687150dde1bfc202443d8a5638b20e3c7f5038d0a4e28883f30525092629583f30d29079612482650492079445344278a6a370a0f2c89f012602dc0f28ceb011a2a9420cc89b00f6218a1d6ce55107d09261d6826104910f8e65f8715060b0d2c1f14249912e229c2138877017a0d3443185330fea106477c86cf18a61bd438a836b060a044c124888d0c061c2a213c32910a1106643182db11190f8e16d836a875b229c5ad889f112e21dc19483ac87c30fcc060852b0df10eb6435834b10a2028405e8dab07c614b400743239bda0b8469640a381461bac72a42eb86923a6a12acae5184a21820f2c0a1013e20d205ac86703d2214a049c46b0a661a3c0c7851b1b6e02d47d98d27012612220e3c0b90ae6146c0e341618cb21f6206fc2eb039e059c5368525095e058452180df025602e47408e8b0c06193c0f284e709ca086424180c11bea1d320f2c12b095e14940f282dd141e030419141e58a4a106450041c78a760d9c0e340df82c2059c0e782eb14da12bc29281e512ce0f84629875f01be289c6e5825481bf073c175896702c2290c0b38a6d0a4a0f8462987150d9a1c040a3828b095e079406f85eb0c760b6432780f11cf20eb41a18cd514d50eb65298a0f0842278a0b0c167039e0bac53685250be611844b386030c2605842738801043105860b08c530ebe12bc292854285d7073c0f2814102ce003c24381ef095e0bac7a88371148634f41d3cf0f088d0bae14584af05d6250c2328a1685d70a2c257852705d60e9c1d68918874f12bc23242eb851625344c8803b1e1e3b1a0f2c1e5039e24141758329074d0bae0f281cf120a0ca4175429982560a6474043a782ce073c53689670a4a12bc1d383e19efa0f821d3c50f1fb50bae0e781670a7a29b423d84610c26259c0b086cb0d5e17bc51341e583de0792112cddb0489079611281cf0a7a059c0f28525095e17cc740864f0172180c7b38e8b04ca0e9c09582eb11c2106606083d387a6150a175c2eb13da2ef44e243a791e227dc5de89ce844b07bc112853d02ce079425781cf090e0a2c7b383a705d6114c45a43a7839e114c4a14225839e14f40b381e5090e0a2c2578f67142e264447882e504490bae16c8225844a19fa0a5c14b039e059c29e81e5095e290c2a48763028e111c4d5420383de059c0a581cf04060bac513800f095e1494521812b05b2294c1968349026615f438a84e50e8e120c1abc64f1d01080e101814105d5080e194820285d7052c0b3814d039e29b45cc828b825604a44a642038296073c0b38f6714da12bc23187610d5e0e9c7c3843c829717cc20c814a82c33df47af8e848297073c0b3814b14da05847a88f4f097a289a0b0c4630ebe314c175414b82c2059c29e833d05e60d5c0a54161839e059c1018161051623dc7b384630ebe314c7be85f311690a2e2f98f6702ce073c101816108c61d84357867f0ebe314c145841982ce14f423d42eb92ce3df4529428b943a3df41d34161949e24040b085f312c5080e2f98167039e29b410182eb06723d9c4b383570516283a101cf6702ce073c53684630ec21abc1d3828b04c6109a0b6c5f502d9073e0b381cf0172180c74585f304050fd616e8420840714340078525095e150c3b18147040627f422389848407143429284af0405073e0e781670a1a14f41fa800f0a4a12bc1f58543125e1dac197871f0832108449e861308c23c444a94421865e3f5220cc2e305ba251c23d895287eb143400783eb04c224f4286826107d60fd40a68953025603440608b3287eb0d2c2868525095e150c3b5871f07d614f423d83f9128d0f4e66c875e854b1afc3a38e5e84eb11843868419195d08960798cd283b30ce46ea41cf8652059c0e7800f095e149429e850d03b2184c73c864f0a861d7c629874708c20a942428b8f171a397c21884d31d8e25620ecc167039e003c0ec8485084225720e7c167001e073c13184af0a4a143429e845908f6150c25787650ec61ab40a382250891073e131848d02ce003c25785250a1a073c2a184af0eca1d8c3568147044a24c401d8910844b14341e98ebb04ca243a0e7c16708b2003a0a5c33d06b6196c23082f304ca)) (q (ReplayFast.packedGroup 6 0x5e01b8c59006e015400b8e2a82fb142c4f340c98ebe314c1c240559ec6032402a8f9b02fa3d2c469417d8f42276a02ac0c90a523d8c02a85450ed61c7c2618e450ebe314c7cd8e331bfa23bc69e800e80ab12940648f63006e0bec10e817d11ae129c25988d900aa23520bec7a102fa003c0d3c4a713cd05f601b8bcd02fa069a10ec0c91ec638cc6fe800f094e0872064c235019200dc17d8e8b1c86129445b84a70966003c459805584e6196402a8d3a81933a2c45d82350a4e391202ac0c900a908d6745892e843f143c46d421d84be390c1a888f2840f10747a98928834f08d44e5407d80fa0e8456f407d80fa2f3c603407d840e18646064037806e09ec130807c806f0cfc13d807d0a7a00dc0b380df1c5613fc7cd82a106ba21441d388a5043a223469e812d0c6e1b2c25286af1cea069a10ec03702ce037c13d807d1f36229429e82a1067e21441d38e790c9e3db4451879d1119069e44f83ad10d500de13d807d006e12941b28e33058e38ac73c84ff0cae014410f805904da3db2058c84d094e213a01bc27b00fa02c429e83650c2603ec1638e2b1cf2195c028821f00b2176c313842b092a02340d3803709c1069e5f08ad117ea0f0444d41178a16228a058c27b00fa02c425780f0806f372c01b40f18c2603ec00740b1867e09ec03e853d0162372c290834106ca184c15080fb1c5639e4163814d0cae014410f80590bb6189c2158495011a13840d38b8f15a22fd42078a5512bd02c613d807d01e200de324851d06ca184c7158e79006e0b1c27f85010cae014410f80590bb60e5c237841b0b4e045c10e80b081e303c413d807d1ec638cc12183eb001d090e13d807d01e238cc29e833f04d204a41b28613054239e4163814d0cae01445c7866704861382134c27b00fa3e6c52e416b8bb609a2078c33f04f601f47cd820f06ca184c7158e79058e149c27f84f70cae014410f80ed0bb6191c313842b092a02342a187610d5e05ac1cb846f059203c44aa8c4311650e9e1a6835111090e4e25783a715f10e164858d3d11e909565728255184a2b9c7db433f84f63a2c03e42b9801e0cfc27082b917f50cfe2158bf286732bec561847d15d50ae625782b882b305641c942b9894e12b444c42578a16029203ec1ef00f905ae45d896b0e2624ba03ec003045a029c29e807d02d60d2c42882a1111a34f40968c530e2a095c6e5883f06620c14431425788e63db4451850b0c6d0726053885082d7225c03ec00308e608b405380df07f60ae40b584430c9201f41118601039204a412b82750299095e5ca8561172507260b5853d1b960d2c25788bb123e0a8419882e712a60dac236871880fb029c1168003057205ac6e5807d000608b41a58e8518a61c5429e82a1067e143c1f5407d82d614f42578473125e0a840a6895302560b745c7842109a61c644b0814700fa247a0b5c34b01be12bc239853d02d604a474286cb18a61abc38a8339070a0a840a68b8f09c21784777825703910e16150833f1ba229141fa89e6867f236c1fa88f486730d2c0b580df095e3594078880505ba14f419f850b06710cfe1508a4486733a1436681470d961d0c19c416b81be12bc29e896b0542254c09582dd02d61eac45d416b9aca313c078892f02d61af421042b992ba0ae46e584af05d2029215cc2b912b90ce62ef864f08e614f42228e3505a618d433a86770bc2138215cc89308a50aae0a6848517310a7e4248d3d1109000e001800e8317062c11642698bae18743108d89009107860f0892e80072f3400142458bae01420f0ce431175000e0078003021e059a001c00f000608b4138840909820d4c5e1810f01f6180c7e8886b13ce275c28581e0800708b4053896d178609cc0878659026a03ec13880030c06182c252810d079a01242ed867505a61024134892f123e254c1228e93084109a62938949122a249c134824484e309cc32c813501f6182c1e680490bb619ca107c50f11750436285896a800714dc32c8a5b021a10dc260820f06aa126464d8003196d09660968636845b01744f8419b86720bec0848e1f1f320c7c6cf405d83de0172087c2fb026a043c07d81858c160f32087c4cd1cf901760cd82fb014e096419f8057045a043c26b864918a20a7c138818500ba318212cc19b05f608b412c84d70c9231846d2867c845b029c49e819b05f6281c10b822d142212942598f79141619641c2422d8a52150c116875e833727c40f780a710ee14f41508a07127a27f406f8af90d961abc15588e70a1e0cc40cd80f10572083c1f58a12855724f4503853d054227f457c8c530e2a0b741a680df189e3a5c4e042a1978611ea10bc50b1421029e10b80a71f8a27c210bc2ab04ca029a073c19102020d0c00c8c5f19be085c0d0832b0542039a155c3a9055610121d4c3a9004e029e15580a714410ea605382ab1442099405382ab1442104c17981d3087626341d4848303ba2ada241c00d0012179c7e785d4875326346dc8625075110ee0fb863d0baa36743454413814e0aac5108615080b27245de88ec85570ca415583291f22099a192c5dd06490f8e1a782150a4e030467186f90dee139c25d43a3894e39121b4c0c110420fc2181c51d08260e4420b8505080a11ba0e7ca27039e220a15cca1101ea21da0f3c7570a85025e38481311aae392429d81910a42) (q (ReplayFast.packedGroup 6 0x21020dcc3530955019e6528db100ce06e20e6c52507a5038e38187050d321d2c277407580ea3a02061c473094e3de452283051361021629284ad014a150c0e689f2805714942a1875f18a634f4519802b13e5013e4ae826d1176259c49782eb12a500ae2868084800f001c69e8cbb1416283c12989fc800f24f44b589670fb62584219838b05260fcc12483a5090211fc1ff844b089a0f2c01584230c0a181c071804f0b1618a4061800683db07445c041e188e6166c292834d0a8618dc3af812d0e8e29143048a3c814f029c71741b198a60a5a097c32d010e04bc7c941a792d6102c4b6413386621dac38f813306de0b844ca413d8cb2133409e80fa81470cdc051417d8a5e20020a5c1550405037e0aa80de825f0d740f240c98ada06c204ac22d13dd021e0aa814a80fb142c097406d87ba1142022c2a1008a01f4064817d012a135418980871d3e0bf4294875f18a634f45c3824713ae196c0368460812b05f404a80c90a1e01f4022825f06a200544e64095810e09fc03e80c9012a01145cd875f18a624bc69e801513ad0326043807d1d3e236c022ce43010e01f40d3817d0a523a7c7c286450c7e00545e681b1008a3d9c0648546834f390c043807d1d3e23fc043807d02fa14a474f88cd00f61b840f6417d810e025403e8e9f03c101f604a827d00fa24ac0be825f03d60d444de8dfd13a101f613e807d010e197c04381a7094e09fa0d3c1a7010e098c294850b0a8a1d843578ded1a56233a03ec27d012a000c491808705fa0a2419e82631baa24844928de5121e07a416b8c131d7e07cc2eb807c8513025400189230a160a24455427d84fa021c00182c9067a37945da8a2b03a226c2164c27d1c86242215ac263045909f613e84a70543021c13fcbcd001d09f6043809500060a8419e82631bca0ad417e850b08660b242058bd3176a1d8413f827d089d0b26285822d1a56251a150c2a1056b003c2668bfa8543149472280870a16025445d8d2b03db098c473410383da28b2043c10313b6021c2868103012a257429485470eca1ab40508f38844f1494294895a810f040c0438a528207040c04389e3080e000c67c8227069a1aea129c4610c060922113c095125e040e12982b504a6025411381031f82247a136c2e105aa244a113c50d012a000c1134253812a021c12e8966849f0d2c49e420f90ae283a0f6c4a71455025e1278946810f083c04b81ed04a6021c1364253812e07b41078253001d07b610780950ebe314c0f6895d0a522e1c29b8e2b140d07b6007875f18a607b41078525170e0a5c6fe8a06852f34f451c41ed841e07b2136c89306e9094e1ba8549112612b40408a4a84873b6c007420f8486000c67c820f069a2724129871506de0b84121897a84a7314c12180951df224ba121c25d0006025404b894704860cbc1298e3101f60d1c3058297021a2b8a129c527001e09b40868081002a25844a984ad04a509b61978547150a1dac1a583490e3e3f041368939002a24ca136cdfd1225093e0e8891e84870cbc2858527150a0d2c1a4893d1bfa254a113c32f0a4e2a141a58349045a37f449f4097812a025c00180d1198a0d141b28dfd1cf22a54113824e846b08b46f68a02841f02544974097812a025c10782510485083e12888b0812f083c3d0820f012a025c04a826d0a1e390c11a8374812f09b4287809706e909b60018e431245083e1078251817e2d52107c095041e000c45683750ed61c7c17642439c86249a11ac76b0e3e04cc00a892483db02544ae41a78006272204bc7610ed61abc38f8ded1f82246a04ac097012a068e26b82fd033502561b3853b012e3a2c2d68003068a3a2c04b8d571e5e3a041b38191002a025405c419b9a0a017a09bc137183d0116028804481df143452140a789ae042c28f8cfd08d219147b9404589aa011204bc0ef034e025c1198e8b1422279c1998141014d03be04b80031455029e52c819b1489025e74581a700fe1c240928d57017608cc7248141001e029c04b84a70a4a142c12180ee812f1494285809683370b541b640ef8a1615043b589e314a6290c38f819a812f090c507407f812e068c077813103da01fa077c36304a206f407e801909fe03ba0d3c1a713ce390c0d38e8b11c608cc0fc88f3179223220d3c57306ce14ec1508235001e1494205875f0ec21d1c3578ded034e09b211ac3670a760b240de800f024a08d420542c991fa0a86007840b0ec21abc1508ded058f3a2c05342a1801e102c3b5871f054204cc11988f48543003c205876b0e3e000c4688ef1069208cc47441a7837a04940d3428997ca37b2136c003001e0e8c4e14243894e0fcc2a0875f0f161d1c21286891cbd08d63af8747034f0a2472f419b85aa0f4202ec8cf03a222fa00bc31b0bd1000e13d8017014e069c0cd8235006e000c02e8243081631644b542438ed61c7c1eb895c833700dc62c827b002e000c0cd84a7034e029c4b5419b806e066c13d80170006149411a81a7014e391445d4235834e09ec00b80a7125d069e01b81a71de609ec00b81eb00b9069e01b82fb034e3d8c32484d719e9069e13d8017000608d42538269034e149402e803700aa072c12188f884d3388c01b41a784f6005c02e80370006072c0d38d2a84873d7442b423584f6005c695805c843b030408940cb9de63d8a02ac0cb1d6d) (ReplayFast.packedGroup 6 0x12bc09580e2807300e40158527015a03167198e791bfa003c0a6864f018a225c0e28a38818b09ec4288949090a0b6417f8b88815b00e401580ad178611840078603140e257444b817d09ce114a056c0d100720dec015837d12ba225c51c827d01be049c2158b3305a2053201cc0391bfa1184068808b070d00e6015803904c238cc73c800f0c9e02b4448888d0522275a056c851036a254a01cc0d101162d2415e8039001d022e06080bf12790206196887e80eb0eac6e9857904f1014e32c8eec805700ac02b804f9c66099a017c0fb0c1604d429b85e10bb600bc09e402b801e00ac00a8dfd08c217cc0768603094a137c02788930a4a0dec2a1875f0f16014c052882913fd014e4148954809f013c1b8891f014a2612027c32d05c2013c49e834d017e046c1b5404f83b604340458960805700ac00785250102013c0298e8b00be02e4301808500ea23144be899d132e030426583e680eb017c0428e8b05d20c84007807513e628c4256808b80f60da2042c56d0856137c19240758172180c740864f00be17f403a8e8b0a4a02142a184a5095a129c0cd81e908b605fa042c56f0ada1d7c3b086ff0d5e05fc46f8235033a38a404581a480a70ba4007827b00a6098473c86131c560e24327865109ee0312029c00f01a2014c056891f188a25f409680bd0c6e2d24215899c80a703444a9837b169202142158a30809f02040078525009e3a2c74080b90c9e180c02988cd130a265406082d504620a0405183e70e2a11dc34f4053809e02e4301802b00be17f474580810642003c02988f513fa143c1a5809701820c8c38b811b148a1abc2568645060628f2029c0b90c063a043278e8b001e149402982e10462028c09284770e2a0c543c582be80a7014c17080a30e2a1bfc0bf83e711cd013e007804f027600e2040c02b001e09ec290807f009e02041308e790c2638ac1c4864f0ca2031628080510922005c2ed86270856374c062898f133a04da062c0c50c62272c21c8a31017e074403d8b5918ea2b5a062c95503da249a040c02b0a4201fc027800f147202b41b8891f188a04b431b84a7133a02044cd40ad940e09244ae404f8056003c13d803904c239e43098e2b0712193c328850100a2124400b85db0c4e10ac6e9804f123e22444ca404f865a0b84027834d0289013e49781ed12c100e62928039123e24f44a9826d01460d2c0f4826b0e2a1c743c586ff0eae05fc159847908fa0fc406084e7084500ae062802b0642003c292804f1d163a0405c80750c9e180c05684a5095a129c0d0819b036206b4462819f133106c6477819f1465066e02f85db06ce14ec4ff8a0303360e547a083ee835b05fc0f487030dea0a9a0d0c0b90c063a043278321035a06844668985033e26aa0d6c8f513fa067c52141a186920b841b582310e2a049437f831502fe02ec473882f141d02b67b38321015a150c3af87610dfe1abc7b281a102fe231473d899883430dfc477417f85ae096a056cf670642150c3b0876b0d5e1c7c05688f51cf6290a029c2e10ed61c7c051404f864205fc1308e790c9e013c0298a3906a218c40d8417f82fe00e419081a112fa27cc16b81ac83430d4c0d08249036323147868998834323bc7868a32807300e40d0417f8642247c49e895d012e259c75a88ba80a7224402940c5801e005407684a5018903b6230860b19a20bd432d83611bfa1f9c16685db04ed031623086031e9217cc6fe852501da150c3af876b18a61c7c0bf832d069a06cc062836b05c226120bfc5250a861d7c629818d06f602940d98a031402042e187843c81db247c49e85430ebe1dac3c5871f012e3f844ab4097865a0b847ea402b831e003c13d802b0512129c25280ed04c239e4715864f09fe05fc13580971e7a22440d8409792ba09ec497809712d60a1c31a8cfc81db129c0768953034228cc4f98a3515da042c28f809b196606a41a189ca83430cb44fe899505c2076a076c267068603b40d081ad03630b5c4d041ad940e06e44d041a19a7a314c38a832d1932030a076c26b0a7e129c25684a50a4a247c49e82d703d20d3c076895706f625544ac85e10216147c0d4809b01b21c0c6f18479056503b6051896712d6258438d810b0a3e03042f08ed701b100ae007802b1d16098473c864f01da05fe4a98a3900a70d34521805313ad03b609b82d701d904de48f835103cd03b613585251e7a3d442a1875f0ed6314c38f80ec81df314c4a98ef9036103b669e895d01470cb4788402b801e03b40bf8525005603bc1a7813703ce09ec29e82d70342028c32781f3035a175c51b40ef92a603bc05241e786e2096448f41a18a4a06e412d8f5103ce1c120bfc0ed001e14940bf802b8432150c3af8c53127a3be4015417f8a4a05fc1b885430ebe314c65d891e82ff0344133827b0a7a0d0c12084df02fe19c421881a1052608dc76a424197d6187c3128293048104de29281e906e2150c3af8c531a7a247a076c18f04f604da00bc389002e03b2051cc0f01463042149c343193207cc0128e210af215b427b864d06e605fc33942899d1604de02f83670e1215c422e813706560d0c13340a389be10c201ac03503a20c34051427d9472296421a889684bf233445d824911e9094e1528dec84930b5c0dc40e381c62252123c2150145080e69e8cbb10d907260e4884303a2)))) (q (q (ReplayFast.packedGroup 6 0x2572028c00702ce015c022403b800e1de44b5824d148900e61a6824e80673d3c44980af05d100ae00388970f42214200bc26504c600ac5e6800f067a005c13480eb000e0344019814b0a4203746ea814d007208b43cc894680730534003814b01a200e449e812900fa2cf4071855280730534003814b01a21e6408d891301c62492019c01704d2220c015826901d6005c22c80d1179a003c19e835b000e00e40a6861101622cf45af852101ba2d740e48033025a02d40e88858807308bc015c02b002e0ca2015c017179a03241348007001e098c01c80d1029a2d545cc8459025204ac49f873b115d005e00382650089001e02880c7002e00ac4a380370396043c0868f75000e37f41308953125e0d241f8876b0e3e3a5c16d891e800f031c00b802b128e00dc08781cb1eea043400785250076150c3b287310ec21d0c399875f0e8e1e2c629822d05f60344045800706d2178426f8b6d16ca083448f403b802e031c015822d128e00dc08781cb1eea043402a88bb0682042401d405580a20cc4015822d002e031c4a38037021e003c29281cb1eea04342a1876b0e3e09d448f830512a50146063801700aa257201dc521022e06a200bc0591cf2193c1308dfd00aa00ec01b810f001e072c29480171e92017425284a700a20d342cd8a6b13ce3af42f080a1017e0364367405d9e9214a40d5805500ba150c077875e80a33ddc02e8a38802f016471585011cf2194432783891bfa184c02a803b006e043c00782fb039614a40288017055e0214252805d00be291428581e080bf032c51a84390a8610cc7344059807600dc0e580591e9200ac1168ae118a61c5436786f5017a0154087800f014a129425380ed1eee291406182a313610166015822d007600dc17d81cb00be313c10d8f63014a129415780590cee19ec320837880bf0154133403b805600ec00784091c6603ec116860300be272201dc529005601c4037822d1bfa09844e48a2714360284096803a80df01c4239802b01be2bb40e78a271796026c28688ed014a0d0c037810281bf00ac57689c90142289a038c473005601c4130822d01be28ac081825681bf00ac0388261045a2b84629875f0d9e1a6405e860115da026c20b8139144501c6239802b00e208b473c86131c5637f41c4864f0ca213dc2808051002e176c2488f1b0206017450d40718056037c05284a714562b84629875f01be01c405e802b1392288c17b80ab11d9037e57086d1017a063402a802b09d228844e4805f0616180c2308a1a80ab09a4015805504ca272202ac0c70056251c01582b5020a00ac659805501be21f202ac055067a088c02f86030bca13dc06e83830ca2031c11f80d1017a032457680511311041632f805583de099401589c90056098c11680c700aa2ef44564055979a003c01582b500aa23b2063c02b058d02ae2f0842b020a0e4426980c707d201840558bc505523c7208bc09b022d04e603884e718d104de0f482d71649045e6c18e3d07e1038e0e88077158a295c04640dd99de36ec0d44071895a0fc200cc191068631940808019027101be28f8d2e80bf2b8405e8353091d01761a8812d0f4618da01dc0bf01b6369c0d7402d988e0372015c02b04ca00ac5e6800f005a17cc05c86031d02193c745814104f6017402f803b11ce12bc03788bd07c6230a037c4af11ea09ac0958116807720d441c8837007620ca02fcbcd001e3a2c2f981f900be176c05c86031d02193c29d814106b60bf40d18ec30e12355c7b1800b024a02ec0ee81fb1192129c0e6405d80562f340078525005a17cc05c86031d02193c745806f00ba12bc3da405d8a1e01c4432886d00ba2152038cbbd10ce214c05a80c11e7605fa037c02d1d1617cc0fc805f0bb63a04327853b00560d6c13d82fd03463b0c384800b024a077412981fb12fe2ef44ba405d850a21da01dc22502fd00b60168487005500e632d82f306b610fc1658dd4805b00ac131802b179a003c01c805d029a00ec015826501a20d6c308806f005a00ca037c0bd16822ccc094844900aa02d202ec02b05fa00ec015826501a22f34007803900de01c405f805d05ee237202ec27b025a34f436586af1c8e22fc02e82d716ae2cd40a981dc80e303440078553043e233c4dc8971066a0d4409682d70c623c3431b8b63166a11d44dd842b1b622d82037c26500de015412f406f92f609244eb403b807200ac1328429127900e601582630056197c5e6803901c60534293800f00e202c401d893d006601f41c989fc8067034422c803310d900ee0688137170e1b340a3806f095e04a401d807d86e2114a037cb870d9602f403e88590dc201bc03d8105110d04de4288953023712bc135812b123e045e0b6814281630344293800f01be1164058886510de211443680a106a236aa058c851170e02c436540e388c20bcc30e84b481630534446807d86a60634135812d049229ec7998852807300ac131802b179a003c32f833d007201f425784a710e101f610b802b179a003c6ea83f1042e1d7c629893d08a6080a01cc02b179a149c007833d0cbe14f46ea807d095e129c01c80b080fb01f4052850b022e0dc41c98a4480fb04342a18763028e038c428807d123d038e426894f088e246a038c265005500e60388249111100ae0158329007102b60078525140e225c51c80c1069e) (q (ReplayFast.packedGroup 6 0x5945c7413395a2056c55e412f89f63532096c4dd0cf9047e08f804d125e33ac13d8155025a133c28b8dc31b82156427f842d001e04a4097801f08ce33b41c7412f816e236c5c78b1309623962096c8db04f6055408e89e701e633ac09787f5025904be6f6848d0d7d04b60aa89cd096e2dec262814d0fa6274a08fc04d0a6a370c29a811f19d609ec0aa811d094a236c0798551016e04b425b89e6825b1f944ee411f91b6047c02684c509b2133c09689db001e3a8405d8f8d024a05cc4ef89e31df6279a096c4cf09b20b8c4f383350d7201e44ef411f91b603cc13d815516f60474213804c823336bc178831908c903f610085bd19e1022e02c808b01fa01dc00c809501e60b945ba8ac90c7a046208dc415013a238208bc1c1157a058c5b8410f94fe29dc0ab8a80821b098c078410b8182022a084cbf508ee2f8a001c003120d041e00181e4820b000c50c41038006157a080c003127503f6001887481e3000c50a40ef800629ba076c003121903ae00189fa81cf000c52040e38006292206fc00312d1037600188a081b3000c45c40d380062592067c00312a1032e00189448193000c52840c78006271a062c0031449030e0018880816b000c51440b18006287a057c003111502b6001883c8157000c45340a980062752053c0031259029600189e08133000c4ec40918006262a045c003130502260018978810f000c48e40858006264a040c003133d01fe00189b680fb000c47d40758006240a039c00311d501c600189ae80df000c465405f800626a202ec0031419016600188e480af000c502405585ba049c1a680bd0111013e02788bd0142231a027c09d013e25ca01bc023001e00dc0274051800625ba026c00313d501162078d988083000c24b403784ca0984011800f0cb2008c007809101a2008c0078101099a034c05482bb1b92008c00780910202034c054849f099a0aec71d834306e600dc0dd8061030e0b4c09f80150073000c01c403b800629a201cc03312dd00de08380fd013100ce0018a2f14920cec05140238046389400c40239046008a018c65509d500ae26d80408047000c517800704c6008a013c33b0101008e0018007002a08a40018dfd149222443278e78800f208c003801d802e00660018072802f000c5174007800e033c0018a15000e033c0018007002e0d2c13d807f046614ec1b38a6f0172180c34283e1003208544f540178006009c52f4007800e005c49e84dd19d610342ac8a0b09fe034405f842d014e2d2c2548a10802f000c50a8007802e001c26e8ceb081a15644b084ff01a2030421680a712ce00744b54007800e005c1a5832d04f611cc0aa852d017a00ac16982e101a21374675840d0ab213fc21686250c46029c6d586e1169a01d45a780230b061dbc5a3402b86963ac475b401d851e0e2c2548b66802f000c003834b12de3adc6298715010226da00ac00314bd001e32f80031046297a001c015058e001c00b800304c200ac02f8015045a005c00e8007000600dc627834b0812149402b88bb0fc6072c7ba402b800e00540c5401d802a08b402f834b000e005c00180370812149402b802b003a072c4b38f511eea25ac0d38c8d08661d7c18483071bf1007600383df15c2314c38a801c805709d400bc015058e00544a38033002e00c40788015000e09841a689c9110612e47784017802a005c003822d006600ac67d857b0e2a314c570894680570054116802b0067005400b8a208063001c0228261000e011400a822d006200ae019802b128d00ce00a8c4f128e001c1ef8a268063001c0228015002e00cc0f589408057001c3d088ec803b001c5218e8913550056003801d00620b8c00a8e331cf2003c5e984af05bd005600e8155065200c400a8017000e007419080390fbe1c5c38e86af0eae17bc01588bb121614a45e183e5007500c6003801d02aa005c0188e331d1637f4155800e8063001c00e8155002e0ca41c6402b800e12f445d401d803a17cc7458e810056193c00a80070062143c1e7813306e900c647a88cd055a239a015ce8b0be63a0432780170172180c5038a39035a268200ec015002e0074003804504c203445aa802b018224f2015c007008a09840688250803b00ac41f4015803a00c400a800700a201140268851010e0b8c18080ab0e3a0b444b087570485013600380450a52013412e886a80a300541968007189e098420480390a4a01447a88a8480a31494003832d041e14347a5404d865a0b8c25e8401036e003a018c27b000e00c429b865900ae0144022852101f638c418b875906e6078c66e811f01d2127425184c90b7d00c600a80070062011402680070a7a0ae2026c007008a021c0978850806300540078c4f0a4a3d24130832d000e00e4542401d803a0ca200ac0150ae6005c00a801d0a763a2c05c8e091d02180c32780ac803b0d9c29d827b000e011401880e6802b063c00e80150a6e19640288437195a13041aa83f7009a08842088c94802b005c1138015018a017a00ac01d002e089c00380450066151c3af8c53002a015200ec017003a38cc02e401d802e149c44980070a7a003c02c801d0a8a1d7c629805f1bfa0aac14f405f802e0176003838c80b301640038c4f0089016600b889300a2089c02c8a530ebe003c629895d14b206340858ebc80b3001c2a340559ec2) (ReplayFast.packedGroup 6 0x41c132807500ee039c05280a101a5039e09f8db68143001c08382650236013c0a0807500ee030465d8fd10d9e180c35686f501ae07d404d8db708c2039a03ac97301422462027c007020e099405b8075009e055402f40a180be20547e8407584ca046c003810700ea0284103852f03bd028603a826301a2099405b8b01023501d6003826304ca046c08380751d4207dc03b8fc3159d01d605280a100ea019e19b801d01e60744108400784ca001c0528019018a017c0e8811b04c603040338141067a37940688b3e80cf046c0608265000e029400c80c50666017c0e88215014208ac3738c530dde044c07382331786034c75b800e800f046c1328263000e02dc0ac804f018239fc4638265016e00ac13186911d423e3474e813106b2019c4d385e7001e38747ce8117130e03e458841598056098c03d81591d423a741ac80670bce003c76c811715990566132811b000e02dc13180d102b2081c06081271611056608d852f0dc1001e28d800702b1046e131810d0236024c47041599bc2003a09fccf31561046e0cb813f020e0994131811b016e04340aac133085e2c7209fc26504c6046c05b810d026b00ac17e8f8309ba189458f867b164203940478b1b075e2a92099c155011a01e4552403b80762f5a084c13302ee06040bd8f8919d60422057c13f17c62fd40578bda821304d46a2800f08e2199433483fd02121f3409fc13f01ca04145ea413f97c2032c5ec41359bc213e415d83af093504260848b9082670bd4019412b9df2036200dc3c5003504761e3801a820b0f0c00d407b80f6006a081c4b1003503ee1e0801a81ef0efc00d40e5877a006a06fc3bb0035032e1dc801a815f0edc00d408f8792006a038c133025501ae137810280cb3c1c0b1405382ea0392003c23f000d00be2498064804b166425040038006058426286591b9203d415d806b19d616fa001c3e50ae6009432c8001027e03ec29b81351c56382471880d101720c5c017800303c6326c64e82b11665000e001837316621484083814b019603dc06f402f819e052c0574003823a000c598402581f614dc5e68659099a00dc7158e09005e034405c8025020a014c3398b4d168201c41028d5f011e2ac209fcbcd002903ee0b280fb05de00ca07dce31062e0c7c07d82730cb204fc33a8135030904fe2dc8597076504ce09f8ba508fa30fa095cba1186a11e461d40bf817e030448840f58a6203d203cc0790035046e08d80851375030e0c180c2816b02d400d4117874a006a081c2ef053903761f682130035015612a801a80770e2c00dc05503de288c01d801b01ba23fc19a80f30332099404e89de807704ac44d401b80361afc629803b0256040c43d8fc510962f343fa8159001d040e00d8a2300761afc629827f02060be47e284730256245c0ec894b022d040e69e87f51479006e00d87f50075006e35f86ff007604ac51e889b026604ac44d82d901ba23fc079833504f600ec532811d1512299c00d8a6301ba23fc04f81028267109c2358b5b179a193c00785eb051a24da095c03b1f06049e30f868e80ab015452540dd80aa292c049803a80ab04cc01d87f5147a27d402a88ff066205b40be810705ba049c26784c5001e03747858a60824f00ec3fa8a3d02da01540be810705ba23fc198813313ea049c2b98e81001e193c095836b0e2a1c5c37786ff0d5e0adc18881331e0e268c10e8a0882fb00ec09984dd052a049a0b6ce03007501560998a0b0076380c01d88230fea28f40e3810700aa25820b2c4c504e1056669e8a3c82672d6c01d411783b228f40a68f1481bb04ac16e848880270eac2bc8577194a00440098bac818704cc08340ad8382056408b40a381460b9c17280b08147020417180908007000c05680c301f20372001c003014601ca0a5c01d069a0592093cf8911fe0cc43fa89f514c63c344b04125873a3e7c1cd411580de02440f8805e8207099405b8b0e80c71c240318d5681e303c4058833100e503c6196833500f9038e0628035018d02e605f80c1020100e605b80a1163100ce03f803904c6038c74580510032005c16b8032807302e4055807f01e2040c01c82fd01c6006400b82d7022a01440e98bb6822b01fc078810300720bf4071834f0032005c16b826b031a092405e8115076a099454c804d1e661bc40fa403981c6006400b82d7002a052c1ab803880af030402b40a1810a028405240b98172049c071801500a2006400b82990ae6045205cc12700a2038c132804d0032005c74580b91d02355c38480f10c06193c05d8125069e118c44a412781c60d440938019002e09ac16c852f1dea0714366864f0e0239e408182b282cf314c38a8a78806700cc00a411f823e031a0b2c33b07f1058e00c8bbb0161057e2f38ed882732e2c0ab8b76812b04e41458a3e806b057c01b8035016201cc74d834d0696032c7458094806b00dc00a80ed006a01fa0afc015003a0b8403f40a18142027403a415b83aa0e040238c5681eb1ca42aa40b59832306c1dd8adc814703d405a4085813e028446d407181020214037809100e237b436080a28297096c7288096828f01bc04f805e828b051460b81fd1815051610582051809050e1ec8d4481cb117c072413f88ea11dc5d3413d862e08f2087ce11021d04ee5c8815716f904e6145812712c504ce0af813302ae))) (q (ReplayFast.packedGroup 6 0x2c004814f158d018e0358075004e0154028839b0806156c38480631e2502660df8099027a099a035c055004e02340358ace8107009c0288d93010a015411d809b0322053418e832705362a0453f8a8301062a1a060c0cd003102fe0428051004e007202dcb9d00b62b0205ecab91576039455a406b80f21062029cd9300a61f3c1a0806a805f141c316802f0ce9027604d809c806700cc61e409d810a02f40288055029e053404e839a817b333c7d080dc81172b045d1811d1739020607d8ba280ef020403b408788fa2ba2036c0750112363c023845f081e100c03685070ae2022c0748087088102a62cc805100fe0e62053c07501120e6c1cc800b0ae215bc5d58dbc8117011c07487691edd00460b4808b002202a40058009193e03fc2b6839908aa029a008c01107a9007665283ab0ada0072019c033186500e601c8af101ca2bf201cc0f7011e30ea00dc039003604740478bd8809319b42ed80488177043c083401b803600e205cc01f0185006e5fa801b17b5015e02b808f01f62f8205bcc5d0311001e6e6800680bb017400340b39916001a058c4fd000d02ae07a80068153049400340a782b6001a052c12f000d028e0b88006814305bc003409d82e6001a04dc7f5000d02664238006812f1a44003409398c6001a048cceb000d022e2988006811315340034087898e001a042c4c5000d020629a800680ff10b4003407d8ab2001a03bc557000d01d62a7800680e7146c003406f8a32001a02ac4dd000d01462678006806703ec57b402789b2001a00cc007085a041a00bc3ef00a9005632a8f26800f001c00a803300de00642f9801700fe009c028406f869a0d2c1a4806f1d1637f4067406f820217cc07540658c4a00aa02ccbd7159e037c5ef40118942115c2b680590022327a02fcc1915ba047460e405d99d20eaa02dc0df173d01662b78397076101360268ace80af2b440728acc80732b4c02d8ad0806f2f7c5eb80cb17d900d60558e03020d00b6002842f003210ac0168037020e00547e1814b00a100b6217842b01de10bc21580750072015c00c802d00de01cc01a8059012e1c546298fc3025500d62178019085601d401c8057005a00d413088da805b006401a82d301e2027c73d86c50d5e1ab438b80db06d60174016810a80bb0d347458261014d015e00c8081019201f402e809f04c200b201cc42f085600e402b80c9013e01f202bc42f085603bc217842b0072051c00c80f1013e01cc1708fc301b2059c095403980ea10bc00c842b00ae017401c805f006a022202ec099006a032201cc42f003210ac03a805701c60b8401c4057885e0064215807704c200b403e807300b2360c3308096805b006402e80c90162015c28a802c80bb006402e86ad01b602ec6ab80b880bb1b1438d8065018a025c02e40778032017c048806f0a2a00b4130810a80eb10bc00c842b020e028c03a803904c201dc58c85f7016608dc66d80fd02162d0a03bc08b020e051c03b8ac903ee26b203ac42f00320bfc30f846080cf019c03a847908fa2da203acb39166d019e5b58b6f08ee2cea024c6330091016e0828aca8047008c007404f985630cc06f8af6809b2fb408e8bd6805700ac5658ad301962b32020cabd007f11f4566402b80562f6c06f8be2805703ec08e8bd4803b00241cf4005800a380c003c01d04ca0014026833300fe07440868263000e09ec015822b0dda1b1c3738c53006600fc0768f7f09c62e1c0288e4f18fa024a01fc111006500ae04d809d190e03b2003c04d00fe04340558077000e050402880bd0032005c0e883330b1e035c34d822a800f02ac076809d00cd00160158019005604340028265000e013c04280b704c6010401f807e8083022408f80c7020e0bf408c81d3026e02a201fc01703a2024a015c00504ca001c02780b7005600fc0208ceb00f23e0c0834041810a2aaa01fc005085e001c132804f016e021409981071d42098c2f38f2f0d220d6470e8121085e137417e8eca80573a84131802b085e057a015cf8d1d42098c2ac817903ed00161328007009e02dc1318005010e016c01f802b00ea021405f8041160638546d2862680eb021c01f802b00b600141328007009e021405b82630c4a10bc05f808d1606343c2d180a4807f016c0438265000e013c04280b704c6034405f803f1545016e0438265000e013c04280b700ea2a9413280a1010e369468785a300b60296084812c80b733ac046402b84c6016c0158a72814300140438127175d021e0028265000e013c04280b704c60434043801901272c546da8db91ae22c5c59082051549021e037824701110016132804f016e001c131800501a20104347810d0032021c1a98114808302fc042861f161100fe05f80d1010a02dc5848625085e2c3403c8431011e03ec08e810716162c1c58284d1098e070a002c265000e013c04280b704c6010403a8093007e029404680a1155a187c0ff80d1155e2a9c551841f000a2aa2052c00704ca013c05b8085008201d4049803f085e2aac59781ff04122c9c5948d4108d500fe03a8265000e013c04280b70c4a028401f8aaa814302345554093800e01040278265010a099405b813480eb01dc03d802b020d010613280190082013c08680bd000e021405b82631cfd013e049822f0065001e131804f0282034408d80c1000e) (q (ReplayFast.packedGroup 5 0x261c04f88c080270514009401582d219942d081230eb60e7404b86fb02a6019c038801501f6039419c401580e2005457580d51655005601c808f08f22afa005c109000a01fc33e800b007a37aa005c0031a8a02ba002c07d0003009c000800b000a19c4681804c80272b6c56b400180a2009c00286710016340c6c9866b010a01545d78001017e00cc007809d10c6004c23e8ae9041630c2000c051004e00140058d03010a015400a8047073e15b400c805d0016001433880270002004a00cc05300b100060058005004e19ac0008085001e11f403c8ae8802b002c5bc800b000a19ac3388027010a0144007809d003a00040098157010d004e0148ac08017009c042805500a2022403a800b028601fc6528009002606540c781930176075c010400b800a19c401380550016018c015823b00d9002e0138055011a002c002866b000219c4013808500aa003c0208019027203ec09d400b800a19c4013808500aa0144031802b002a01d4044814f029a0e7c1cd819100150056042800f00a2009c002867100c600ac02280931b26015417782c1156e045c0608b76800b00bc03f8085001e001401a8085004e16ec02a808d10c6045c03d8ae8800b00bc0378085006e015400280770299001601b801500d2001401a86670cda00bc2de862104960ddc018816a802b001401a80370cce19b4017805100760054245806f0bae09142a582388077001401a86670cda00bc028831f0076122c01a8667005e01bc00285d7048a152c024403b89d618841bb403780c6009c0028085006a16ec05a805b02ba199c027803f001d00d60028027006e03747d0808b00be015401a40378076018401b403b80aa009c625802f000a0294059402f800a009c0428055020e00bc0398065007601d4035814300bf017c0ae8ace807700bc0428143007602240398065005e01540838027010a01440098a8702ba29da01dc07700e601940138085005e0154083800500a2374c3c282cf012a003c094803b12d501ce0138fa1005d01ae0138085005e1e0c1ed8055020e0144039807503ae21e2032c08500ca009c2dd802e80cb00bc0028027010a0144032808b011201d4540801280cb00bc0428142806f00140138036805f0014013802f00ca018e02a8027011900be02a8027011a00ba02cc14f029a028c653402f804e001402c402981022e7a002c083004e021402a805100d601b4002802900fe041c3e680ac805301d4044801f073e0e6c005c571080600a2002c06b00ea02240418027010a0144002835f037a002c0538403005d002e01380a8800b0154013806b0112014402280e11b260014042809900c6) (ReplayFast.packedGroup 3 0xa3f0c0008003000e00b4312801a8007000c016807f000e041c0058009073601441f2800f02d2040c02b8bf48013001c000804700120034001807f020e00b40618151003e052416280b1002202aa005c07f005a000c02580251a9e01441f280b8800f000c016808c8007024400080050c4a000c00580070cf619f46e980b7002d001e0058003000e028400b400785ea002c0018005001e008c03f8169002a004c003839a802719cc65482fb0012010c02382c3022e004c00e8019011e30dc6048b83182a16143d3859280332b5c05e8aa900322bba00ecb8518162cb461c80198506))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21970 : (runProg 6 (evenMask 217) (s21970,get4 s21970 0) p21970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h62 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s21970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z5533,Z997,Z997⟩,⟨(R Z1946 u40 40),(R (R Z7484 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u120 Z2776 120)⟩,⟨⟨Z176,Z4986,Z176,Z176⟩,⟨Z1323,(R (R Z6234 u16 16) u80 80),Z1323,Z1323⟩,Z2211,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z489,Z5159,Z489,Z489⟩,⟨(R u29 Z1468 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨Z611,(R Z5334 u84 84),Z611,Z611⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7240 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2521 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4616 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R Z5606 u62 62) u126 126),Z1091,Z1091⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7733 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨(R u8 Z263 8),Z5037,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1357,Z6595,Z1357,Z1357⟩,Z2240,Z3351⟩,⟨⟨Z510,Z5208,Z510,Z510⟩,⟨(R u93 Z1490 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2364 109),Z3620⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5371 u62 62) u84 84) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1763,Z7364,Z1763,Z1763⟩,(R u113 Z2556 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4921 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5675,Z1167,Z1167⟩,Z2133,(R u124 Z2976 124)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z5075 u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1394,(R Z6771 u40 40),Z1394,Z1394⟩,(R u124 Z2271 124),Z3452⟩,⟨⟨Z550,Z5236,Z550,Z550⟩,⟨(R u93 Z1532 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2456 u40 40),Z3707⟩,⟨⟨Z776,(R (R Z5429 u62 62) u126 126),Z776,Z776⟩,⟨Z1828,(R (R Z7417 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2614 113),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4947 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5754,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2179,(R u127 Z3043 127)⟩,⟨⟨Z406,Z5106,Z406,Z406⟩,⟨Z1424,Z6839,Z1424,Z1424⟩,Z2290,Z3498⟩,⟨⟨Z575,(R (R Z5275 u62 62) u126 126),Z575,Z575⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7119,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2492 49),Z3759⟩,⟨⟨(R Z932 u84 84),Z5476,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,(R (R Z7454 u16 16) u80 80),Z1859,Z1859⟩,(R u124 (R u120 Z2671 120) 124),(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4516,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,Z5542,Z1004,Z1004⟩,⟨Z1957,Z7532,Z1957,Z1957⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4995,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,(R (R Z6310 u16 16) u80 80),Z1335,Z1335⟩,Z2218,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z497,(R (R Z5176 u62 62) u126 126),Z497,Z497⟩,⟨(R u29 Z1472 29),(R Z6893 u40 40),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2329,Z3581⟩,⟨⟨(R Z617 u80 80),(R Z5345 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,(R (R Z7296 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2526 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4688 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z5633,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2003 39),(R Z7742 u40 40),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z290,(R Z5057 u84 84),Z290,Z290⟩,⟨Z1362,Z6722,Z1362,Z1362⟩,Z2244,Z3392⟩,⟨⟨Z519,Z5213,Z519,Z519⟩,⟨(R u93 Z1496 93),(R Z6984 u40 40),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2386 45),Z3642⟩,⟨⟨Z722,(R Z5385 u84 84),Z722,Z722⟩,⟨Z1800,(R (R Z7398 u16 16) u80 80),Z1800,Z1800⟩,Z2575,Z4087⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R (R Z5700 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2152,(R u124 Z2988 124)⟩,⟨⟨Z343,(R Z5081 u84 84),Z343,Z343⟩,⟨Z1407,(R (R Z6782 u16 16) u80 80),Z1407,Z1407⟩,(R u124 Z2276 124),Z3460⟩,⟨⟨Z559,Z5247,Z559,Z559⟩,⟨(R u29 Z1554 29),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2460 u16 16) u40 40),Z3718⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5441 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R (R (R Z7422 u16 16) u80 80) u128 128),Z1838,Z1838⟩,Z2628,Z4199⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4960,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5781 u62 62) u126 126),Z1254,Z1254⟩,Z2184,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z441 65),Z5115,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u60 60),(R Z6848 u40 40),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 Z2300 45),Z3528⟩,⟨⟨Z585,Z5293,Z585,Z585⟩,⟨Z1606,Z7138,Z1606,Z1606⟩,(R u49 Z2500 49),Z3763⟩,⟨⟨Z941,(R (R Z5497 u62 62) u126 126),Z941,Z941⟩,⟨Z1865,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1865,Z1865⟩,(R Z2731 u125 125),(R (R (R Z4306 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4555,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u24 24),(R (R Z5570 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1968,Z7581,Z1968,Z1968⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z221 65),Z5005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R (R Z6342 u16 16) u80 80),Z1347,Z1347⟩,Z2230,Z3324⟩,⟨⟨Z502,(R Z5194 u84 84),Z502,Z502⟩,⟨(R u29 Z1477 29),Z6908,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2334 45),Z3595⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5354 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1749,(R (R Z7301 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2530 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4904,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1124 88),Z5653,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7770 u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z294 u72 72),Z5062,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1380,(R (R Z6733 u16 16) u80 80),Z1380,Z1380⟩,Z2251,Z3399⟩,⟨⟨Z539,Z5222,Z539,Z539⟩,⟨(R u29 Z1503 29),(R (R Z7038 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2409 109),Z3656⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5401 u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1815,(R (R Z7405 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2579 49),Z4123⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4935 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1179 88),Z5720,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2164,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5089,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,(R (R Z6786 u16 16) u80 80),Z1411,Z1411⟩,Z2281,Z3465⟩,⟨⟨Z563,Z5253,Z563,Z563⟩,⟨(R u29 Z1565 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2482 u128 128),Z3724⟩,⟨⟨Z894,Z5447,Z894,Z894⟩,⟨Z1848,(R (R Z7442 u16 16) u80 80),Z1848,Z1848⟩,(R Z2652 u60 60),Z4215⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4972,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1286 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2188,(R u124 Z3098 124)⟩,⟨⟨Z459,Z5129,Z459,Z459⟩,⟨Z1445,Z6854,Z1445,Z1445⟩,(R u45 Z2309 45),Z3538⟩,⟨⟨Z593,(R Z5313 u84 84),Z593,Z593⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7173 u16 16) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2508 113),Z3793⟩,⟨⟨(R Z983 u84 84),(R (R Z5519 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1870,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1870,Z1870⟩,(R Z2757 u56 56),(R (R Z4363 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4584 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5593,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,(R Z7689 u40 40),Z1974,Z1974⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z244,Z5014,Z244,Z244⟩,⟨Z1353,Z6407,Z1353,Z1353⟩,Z2236,Z3335⟩,⟨⟨Z506,(R Z5199 u84 84),Z506,Z506⟩,⟨(R u93 Z1485 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2357 109),Z3616⟩,⟨⟨(R Z692 u16 16),(R Z5364 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1759,(R (R (R Z7306 u16 16) u80 80) u128 128),Z1759,Z1759⟩,(R u113 Z2551 113),Z3888⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4909,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),(R (R Z5661 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2115 109),Z7784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z299 u72 72),Z5068,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1384,Z6757,Z1384,Z1384⟩,Z2260,Z3433⟩,⟨⟨Z545,Z5228,Z545,Z545⟩,⟨(R u93 Z1527 93),Z7061,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2421 109),Z3682⟩,⟨⟨(R Z771 u80 80),Z5419,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1821,(R (R Z7413 u16 16) u80 80),Z1821,Z1821⟩,(R u113 Z2602 113),Z4151⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4940 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,(R (R Z5736 u62 62) u126 126),Z1187,Z1187⟩,Z2173,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5096,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1416,(R Z6805 u128 128),Z1416,Z1416⟩,(R u124 Z2285 124),Z3491⟩,⟨⟨Z568,Z5261,Z568,Z568⟩,⟨(R u93 Z1582 93),Z7086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2486 u80 80) u128 128),Z3737⟩,⟨⟨Z926,Z5459,Z926,Z926⟩,⟨Z1853,(R (R Z7446 u16 16) u80 80),Z1853,Z1853⟩,(R u120 Z2660 120),Z4232⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4979,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1304,(R (R Z6042 u16 16) u80 80),Z1304,Z1304⟩,Z2199,(R u124 Z3102 124)⟩,⟨⟨Z478,Z5141,Z478,Z478⟩,⟨(R u124 Z1452 124),Z6863,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2314 109),Z3543⟩,⟨⟨Z600,(R Z5322 u84 84),Z600,Z600⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2512 113),Z3800⟩,⟨⟨Z988,Z5526,Z988,Z988⟩,⟨(R Z1920 u103 103),(R (R Z7472 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2764 120),(R (R Z4414 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4475,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z998,Z5535,Z998,Z998⟩,⟨Z1951,(R (R Z7486 u16 16) u80 80),Z1951,Z1951⟩,Z2787⟩,⟨⟨Z182,(R (R Z4989 u62 62) u126 126),Z182,Z182⟩,⟨Z1327,(R (R Z6294 u16 16) u80 80),Z1327,Z1327⟩,Z2212,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z492,Z5160,Z492,Z492⟩,⟨(R u29 Z1469 29),Z6887,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2321 109),Z3577⟩,⟨⟨(R Z613 u80 80),(R Z5335 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2523 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5615 u62 62) u126 126),Z1095,Z1095⟩,⟨(R (R u39 Z1999 39) u40 40),Z7734,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z267,(R (R Z5040 u62 62) u126 126),Z267,Z267⟩,⟨Z1358,Z6713,Z1358,Z1358⟩,Z2241,Z3352⟩,⟨⟨Z511,Z5209,Z511,Z511⟩,⟨(R u93 Z1491 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2382,Z3632⟩,⟨⟨(R Z719 u80 80),(R Z5373 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,(R Z7371 u40 40),Z1765,Z1765⟩,(R u113 Z2557 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4922,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R (R Z5678 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2136,Z2982⟩,⟨⟨(R u39 Z316 39),(R Z5076 u84 84),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1395,Z6772,Z1395,Z1395⟩,Z2272,Z3454⟩,⟨⟨Z551,Z5238,Z551,Z551⟩,⟨(R u93 Z1534 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2457 u16 16) u40 40),Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5432,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R (R Z7418 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2615 113),(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5759 u62 62) u126 126),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2180,(R u127 Z3044 127)⟩,⟨⟨(R u1 Z408 1),Z5108,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R Z6840 u40 40),Z1425,Z1425⟩,(R u45 Z2297 45),Z3500⟩,⟨⟨Z579,Z5279,Z579,Z579⟩,⟨(R u93 Z1593 93),(R Z7120 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2493 49),Z3760⟩,⟨⟨(R Z933 u84 84),(R (R Z5479 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1860,(R (R Z7455 u16 16) u80 80),Z1860,Z1860⟩,(R u49 Z2682 49),(R Z4260 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z5549 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1961,Z7533,Z1961,Z1961⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R Z191 u84 84),Z4997,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1341,(R (R Z6314 u16 16) u80 80),Z1341,Z1341⟩,Z2219,(R (R (R (R Z3285 u56 56) u60 60) u62 62) u63 63)⟩,⟨⟨Z498,(R (R Z5181 u62 62) u126 126),Z498,Z498⟩,⟨(R u29 Z1473 29),Z6894,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2330 45),Z3582⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5347 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R (R Z7298 u16 16) u80 80),Z1723,Z1723⟩,(R u49 Z2527 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4702 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R (R Z5636 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 Z2068 120),(R Z7746 u40 40),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2916⟩,⟨⟨Z291,Z5058,Z291,Z291⟩,⟨Z1363,(R Z6723 u40 40),Z1363,Z1363⟩,Z2246,Z3393⟩,⟨⟨Z522,Z5215,Z522,Z522⟩,⟨(R (R u93 Z1499 93) u125 125),Z7002,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 (R u39 Z2393 39) 45),Z3644⟩,⟨⟨Z724,(R (R (R Z5388 u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R Z1812 u103 103),(R (R Z7400 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2576 49),Z4100⟩⟩,⟨⟨⟨Z88,Z4927,Z88,Z88⟩,⟨(R Z1173 u24 24),(R (R Z5715 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2157,Z2992⟩,⟨⟨(R Z347 u72 72),(R Z5083 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,(R (R Z6783 u16 16) u80 80),Z1408,Z1408⟩,Z2277,Z3462⟩,⟨⟨Z560,Z5248,Z560,Z560⟩,⟨(R u29 Z1555 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2461 u16 16) u40 40),Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5443,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1840 u40 40),(R (R Z7435 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R (R Z2649 u56 56) u60 60),Z4200⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4964 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2185,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z446 65),Z5122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z6849,Z1440,Z1440⟩,(R u45 Z2301 45),Z3531⟩,⟨⟨(R Z588 u16 16),(R (R Z5296 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7143,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2505 49),Z3764⟩,⟨⟨Z954,(R (R Z5501 u62 62) u126 126),Z954,Z954⟩,⟨Z1866,(R (R (R Z7461 u16 16) u40 40) u80 80),Z1866,Z1866⟩,Z2734,(R (R (R Z4307 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5575 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1971,(R Z7587 u128 128),Z1971,Z1971⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R u65 Z227 65),Z5006,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R Z6343 u16 16) u80 80),Z1348,Z1348⟩,Z2231,Z3325⟩,⟨⟨Z503,(R Z5196 u84 84),Z503,Z503⟩,⟨(R u29 Z1479 29),(R (R Z6917 u16 16) u80 80),(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u45 Z2336 45),Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5358 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1750,(R (R Z7302 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2531 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4905 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1125 88),Z5654,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2084 45),(R Z7774 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z295 u72 72),Z5063,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1381,(R (R Z6749 u16 16) u80 80),Z1381,Z1381⟩,Z2253,Z3413⟩,⟨⟨Z542,Z5223,Z542,Z542⟩,⟨(R u29 Z1505 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3672⟩,⟨⟨(R Z748 u16 16),(R Z5403 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z7409 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2586 49),Z4124⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4937 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1180 88),(R (R Z5723 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2166,(R u124 Z3028 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5091,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1413,(R (R Z6787 u16 16) u80 80),Z1413,Z1413⟩,(R u124 Z2282 124),Z3467⟩,⟨⟨Z564,(R (R Z5256 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1567 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2483 u80 80),Z3729⟩,⟨⟨Z906,Z5448,Z906,Z906⟩,⟨Z1849,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1849,Z1849⟩,(R (R Z2653 u56 56) u60 60),Z4216⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4973,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1287 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2189,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z471,Z5131,Z471,Z471⟩,⟨(R u124 Z1446 124),(R Z6856 u40 40),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2310 45),Z3539⟩,⟨⟨Z594,(R Z5318 u84 84),Z594,Z594⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z7180 u40 40),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2509 113),Z3794⟩,⟨⟨(R Z984 u84 84),Z5521,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2758 u56 56) u62 62),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,(R Z7697 u40 40),Z1975,Z1975⟩,(R u120 Z2872 120)⟩,⟨⟨Z247,(R (R Z5019 u62 62) u126 126),Z247,Z247⟩,⟨Z1354,Z6415,Z1354,Z1354⟩,Z2237,Z3337⟩,⟨⟨Z507,(R Z5201 u84 84),Z507,Z507⟩,⟨(R u93 Z1486 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2359 109),Z3617⟩,⟨⟨(R Z694 u16 16),(R Z5366 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1760,(R Z7345 u40 40),Z1760,Z1760⟩,(R u113 Z2552 113),Z3889⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4915,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),Z5666,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z2116 109),Z7785,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,(R (R Z5071 u62 62) u126 126),Z300,Z300⟩,⟨Z1385,Z6758,Z1385,Z1385⟩,(R Z2266 u60 60),Z3434⟩,⟨⟨Z546,Z5230,Z546,Z546⟩,⟨(R u93 Z1528 93),Z7066,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3684⟩,⟨⟨(R Z772 u80 80),Z5422,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R (R Z7414 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2604 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4942 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z5738,Z1190,Z1190⟩,Z2175,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5100 u62 62) u126 126),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1418,Z6809,Z1418,Z1418⟩,Z2286,Z3493⟩,⟨⟨Z569,Z5262,Z569,Z569⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7089,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2487 u80 80) u128 128),Z3741⟩,⟨⟨Z927,(R (R Z5462 u62 62) u126 126),Z927,Z927⟩,⟨Z1854,(R (R Z7447 u16 16) u80 80),Z1854,Z1854⟩,(R u124 (R u120 Z2665 120) 124),(R (R Z4245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4981,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1307,Z6107,Z1307,Z1307⟩,Z2203,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z483,Z5143,Z483,Z483⟩,⟨(R u124 Z1455 124),Z6867,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2315 109),Z3564⟩,⟨⟨Z605,(R (R (R Z5325 u62 62) u84 84) u126 126),Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7195 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2513 113),Z3811⟩,⟨⟨Z991,Z5527,Z991,Z991⟩,⟨Z1924,(R (R (R Z7473 u16 16) u80 80) u128 128),Z1924,Z1924⟩,Z2770,(R (R Z4415 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4492,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z999,Z5537,Z999,Z999⟩,⟨Z1954,Z7492,Z1954,Z1954⟩,(R u39 Z2803 39)⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4991,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1328,(R (R Z6298 u16 16) u80 80),Z1328,Z1328⟩,Z2215,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z495,(R (R Z5163 u62 62) u126 126),Z495,Z495⟩,⟨(R u29 Z1470 29),Z6891,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2322 109),Z3578⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5338 u62 62) u84 84) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7259,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2524 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4667 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5620,Z1114,Z1114⟩,⟨(R (R u39 Z2001 39) u40 40),Z7735,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z281,(R (R Z5045 u62 62) u126 126),Z281,Z281⟩,⟨Z1359,(R (R Z6716 u16 16) u80 80),Z1359,Z1359⟩,Z2242,Z3357⟩,⟨⟨Z512,Z5210,Z512,Z512⟩,⟨(R u93 Z1493 93),Z6960,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2383 45),Z3633⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5380 u62 62) u84 84) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1770 39),Z7377,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2558 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),(R (R Z5691 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2150,(R u124 Z2986 124)⟩,⟨⟨(R u39 Z320 39),(R Z5077 u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1396,(R (R Z6779 u16 16) u80 80),Z1396,Z1396⟩,(R u124 Z2274 124),Z3455⟩,⟨⟨Z555,Z5242,Z555,Z555⟩,⟨(R Z1552 u126 126),(R (R Z7072 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R Z2458 u16 16),Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z7419 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2616 113),(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4952,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5772 u62 62) u126 126),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2182,(R u124 Z3082 124)⟩,⟨⟨(R u65 Z434 65),Z5110,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z6841,Z1427,Z1427⟩,(R u45 Z2298 45),Z3512⟩,⟨⟨Z580,Z5280,Z580,Z580⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7121,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2496 49),Z3761⟩,⟨⟨Z934,Z5489,Z934,Z934⟩,⟨Z1862,(R (R Z7456 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2719 113),(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z5554,Z1009,Z1009⟩,⟨Z1962,(R Z7556 u128 128),Z1962,Z1962⟩,(R u120 Z2817 120)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5000 u62 62) u126 126),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1344,(R (R Z6323 u16 16) u80 80),Z1344,Z1344⟩,Z2220,(R (R (R (R Z3286 u56 56) u60 60) u62 62) u63 63)⟩,⟨⟨Z500,(R (R Z5185 u62 62) u126 126),Z500,Z500⟩,⟨(R u29 Z1474 29),Z6895,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,(R (R (R Z7299 u16 16) u40 40) u80 80),Z1735,Z1735⟩,(R u49 Z2528 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4703 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R (R Z5641 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u120 Z2070 120),Z7748,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u113 Z2927 113)⟩,⟨⟨Z292,Z5060,Z292,Z292⟩,⟨Z1368,Z6725,Z1368,Z1368⟩,Z2247,Z3395⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨(R u29 Z1501 29),Z7003,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2395 45),Z3647⟩,⟨⟨(R Z745 u16 16),(R Z5397 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1813 u103 103),(R (R Z7402 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2577 49),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4930,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),Z5718,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2158,(R Z2997 u126 126)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z5086 u62 62) u84 84) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,(R (R Z6784 u16 16) u80 80),Z1409,Z1409⟩,(R u124 Z2278 124),Z3463⟩,⟨⟨Z561,Z5249,Z561,Z561⟩,⟨(R u29 Z1556 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2466,Z3721⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5444,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1845,(R (R Z7437 u16 16) u80 80),Z1845,Z1845⟩,(R (R Z2650 u56 56) u60 60),Z4208⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4967,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2186,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5125 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1442,Z6850,Z1442,Z1442⟩,(R u45 Z2304 45),Z3533⟩,⟨⟨(R Z590 u16 16),(R (R Z5301 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1628 u24 24),Z7152,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2506 113),Z3765⟩,⟨⟨Z959,Z5512,Z959,Z959⟩,⟨Z1867,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1867,Z1867⟩,Z2744,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,Z7598,Z1972,Z1972⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z232 65),Z5007,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1349,Z1349⟩,Z2232,Z3328⟩,⟨⟨Z504,(R Z5197 u84 84),Z504,Z504⟩,⟨(R u29 Z1483 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2338 45),Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1752,(R (R Z7304 u16 16) u80 80),Z1752,Z1752⟩,(R u49 Z2532 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4906,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1132 88),Z5656,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z2089 45),Z7776,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2946⟩,⟨⟨(R Z296 u72 72),Z5064,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1382,Z6755,Z1382,Z1382⟩,Z2255,Z3422⟩,⟨⟨Z543,Z5224,Z543,Z543⟩,⟨(R u29 Z1506 29),Z7057,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2412 109),Z3675⟩,⟨⟨Z767,(R (R (R Z5406 u62 62) u84 84) u126 126),Z767,Z767⟩,⟨Z1818,(R (R (R Z7410 u16 16) u80 80) u128 128),Z1818,Z1818⟩,(R u49 Z2589 49),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4938 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1181 88),Z5732,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2170,(R u124 Z3029 124)⟩,⟨⟨(R u8 Z354 8),Z5092,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1414,(R (R Z6791 u16 16) u80 80),Z1414,Z1414⟩,Z2283,Z3488⟩,⟨⟨Z565,Z5258,Z565,Z565⟩,⟨(R u93 Z1580 93),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2484 u80 80) u128 128),Z3733⟩,⟨⟨Z907,Z5449,Z907,Z907⟩,⟨Z1850,(R (R Z7444 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2654 u56 56) u60 60),Z4219⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4974,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1292 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2197,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z472,(R (R Z5136 u62 62) u126 126),Z472,Z472⟩,⟨(R u124 Z1449 124),(R Z6857 u40 40),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2312 45),Z3540⟩,⟨⟨Z595,(R Z5320 u84 84),Z595,Z595⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z7191 u16 16) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2510 113),Z3795⟩,⟨⟨(R Z985 u84 84),Z5522,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z7468 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2760 u56 56) u62 62),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4599,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5599,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,(R Z7706 u40 40),Z1976,Z1976⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨(R u8 Z261 8),Z5023,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1355,Z6535,Z1355,Z1355⟩,Z2238,Z3339⟩,⟨⟨Z508,(R Z5203 u84 84),Z508,Z508⟩,⟨(R u93 Z1487 93),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2360 109),Z3618⟩,⟨⟨(R Z695 u16 16),(R Z5367 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1761,(R Z7354 u40 40),Z1761,Z1761⟩,(R u113 Z2554 113),Z4056⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4916,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R (R Z5670 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R Z7806 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u8 Z308 8),(R Z5073 u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,(R (R Z6764 u16 16) u80 80),Z1388,Z1388⟩,Z2269,Z3437⟩,⟨⟨Z547,(R (R Z5233 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1529 93),(R Z7067 u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2435,Z3686⟩,⟨⟨(R Z773 u80 80),Z5424,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1826,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1826,Z1826⟩,(R u113 Z2605 113),Z4163⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4945 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,(R (R Z5741 u62 62) u126 126),Z1200,Z1200⟩,Z2176,(R u124 Z3035 124)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z5103,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1419,(R Z6831 u40 40),Z1419,Z1419⟩,(R u124 Z2287 124),Z3495⟩,⟨⟨Z573,(R (R Z5266 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1590 93),(R Z7094 u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2490 49),Z3756⟩,⟨⟨(R Z930 u84 84),Z5464,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1855,(R (R Z7451 u16 16) u80 80),Z1855,Z1855⟩,(R u120 Z2666 120),(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,Z4982,Z161,Z161⟩,⟨Z1321,(R (R Z6110 u16 16) u80 80),Z1321,Z1321⟩,Z2209,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z486,(R (R Z5146 u62 62) u126 126),Z486,Z486⟩,⟨(R u124 Z1458 124),Z6872,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2317 109),Z3566⟩,⟨⟨Z606,(R Z5329 u84 84),Z606,Z606⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7196 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2516 113),Z3813⟩,⟨⟨Z992,(R (R Z5530 u62 62) u126 126),Z992,Z992⟩,⟨Z1943,(R (R Z7477 u16 16) u80 80),Z1943,Z1943⟩,(R u120 Z2772 120),Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4507 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z5540 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1956,(R Z7521 u128 128),Z1956,Z1956⟩,(R u39 Z2806 39)⟩,⟨⟨(R Z189 u72 72),Z4992,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1329,(R (R Z6306 u16 16) u80 80),Z1329,Z1329⟩,Z2217,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z496,Z5173,Z496,Z496⟩,⟨(R u29 Z1471 29),Z6892,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R u109 Z2328 109) u125 125),Z3579⟩,⟨⟨(R Z616 u80 80),(R Z5343 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7294 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2525 49),Z3845⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4687 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),(R (R Z5623 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7741 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z282,(R (R Z5049 u62 62) u126 126),Z282,Z282⟩,⟨Z1360,Z6718,Z1360,Z1360⟩,Z2243,Z3359⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨(R u93 Z1494 93),(R Z6963 u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨(R Z721 u80 80),(R Z5383 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1789,Z7386,Z1789,Z1789⟩,Z2574,Z4084⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4924,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),(R (R Z5696 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2151,(R u124 Z2987 124)⟩,⟨⟨Z340,(R Z5079 u84 84),Z340,Z340⟩,⟨Z1403,(R (R Z6780 u16 16) u80 80),Z1403,Z1403⟩,Z2275,Z3456⟩,⟨⟨Z557,(R (R Z5245 u62 62) u126 126),Z557,Z557⟩,⟨Z1553,(R (R Z7073 u16 16) u80 80),Z1553,Z1553⟩,(R (R Z2459 u16 16) u40 40),Z3716⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R Z7421 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2617 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4954,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5777 u62 62) u126 126),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,Z2183,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5113 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,Z6842,Z1430,Z1430⟩,(R u45 Z2299 45),Z3527⟩,⟨⟨Z581,(R (R Z5283 u62 62) u126 126),Z581,Z581⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7130,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2497 49),Z3762⟩,⟨⟨Z936,(R (R Z5492 u62 62) u126 126),Z936,Z936⟩,⟨Z1864,(R (R Z7459 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2720 113),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4547 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),(R (R Z5557 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1963,(R Z7580 u40 40),Z1963,Z1963⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5003,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1345,(R (R Z6341 u16 16) u80 80),Z1345,Z1345⟩,Z2224,Z3318⟩,⟨⟨Z501,(R Z5193 u84 84),Z501,Z501⟩,⟨(R u29 Z1476 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2333 45),Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5352 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,(R (R Z7300 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2529 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4704 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R (R Z5645 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u120 Z2073 120),(R Z7769 u40 40),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u113 Z2933 113)⟩,⟨⟨Z293,Z5061,Z293,Z293⟩,⟨Z1374,Z6727,Z1374,Z1374⟩,Z2249,Z3397⟩,⟨⟨Z536,(R (R Z5220 u62 62) u126 126),Z536,Z536⟩,⟨(R u29 Z1502 29),(R Z7010 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3649⟩,⟨⟨(R Z746 u16 16),(R Z5398 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1814 u103 103),(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2578 49),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4931,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1177 88),Z5719,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2159,Z2999⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5088,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1410,Z1410⟩,(R u124 Z2280 124),Z3464⟩,⟨⟨Z562,Z5251,Z562,Z562⟩,⟨(R u29 Z1564 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2472,Z3722⟩,⟨⟨Z883,Z5445,Z883,Z883⟩,⟨Z1846,(R (R Z7438 u16 16) u80 80),Z1846,Z1846⟩,(R Z2651 u56 56),Z4212⟩⟩,⟨⟨⟨Z141,Z4970,Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2187,(R u124 Z3094 124)⟩,⟨⟨Z455,Z5127,Z455,Z455⟩,⟨(R u124 Z1443 124),Z6853,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2306 45),Z3536⟩,⟨⟨(R Z591 u16 16),(R (R Z5305 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1629 u16 16),Z7156,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2507 113),Z3773⟩,⟨⟨Z960,Z5516,Z960,Z960⟩,⟨Z1868,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1868,Z1868⟩,Z2753,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4583 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5589,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,Z7599,Z1973,Z1973⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5010 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,Z6367,Z1350,Z1350⟩,Z2235,Z3333⟩,⟨⟨Z505,(R Z5198 u84 84),Z505,Z505⟩,⟨(R u93 Z1484 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),Z3615⟩,⟨⟨Z671,(R Z5363 u84 84),Z671,Z671⟩,⟨Z1755,(R (R Z7305 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2550 113),Z3887⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4907,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),Z5658,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2110 109),Z7779,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2956⟩,⟨⟨(R Z297 u72 72),Z5066,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1383,(R Z6756 u40 40),Z1383,Z1383⟩,Z2257,Z3432⟩,⟨⟨Z544,Z5225,Z544,Z544⟩,⟨(R u29 Z1508 29),Z7059,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3680⟩,⟨⟨Z768,(R (R (R Z5410 u62 62) u84 84) u126 126),Z768,Z768⟩,⟨Z1820,(R (R Z7412 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2591 49),Z4136⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4939 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),Z5733,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2171,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5095,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1415,Z6797,Z1415,Z1415⟩,(R u124 Z2284 124),Z3489⟩,⟨⟨Z567,Z5259,Z567,Z567⟩,⟨(R u93 Z1581 93),Z7084,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2485 u80 80) u128 128),Z3735⟩,⟨⟨Z908,(R (R Z5452 u62 62) u126 126),Z908,Z908⟩,⟨Z1851,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1851,Z1851⟩,(R u124 (R u120 Z2659 120) 124),Z4231⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4977 u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1293 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2198,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z475,Z5139,Z475,Z475⟩,⟨Z1451,(R Z6861 u40 40),Z1451,Z1451⟩,(R u109 Z2313 109),Z3542⟩,⟨⟨Z599,(R Z5321 u84 84),Z599,Z599⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7193 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨(R Z986 u84 84),Z5523,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z7470 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2763 120),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4615 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),(R Z7722 u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R u8 Z262 8),(R (R Z5027 u62 62) u126 126),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1356,Z6579,Z1356,Z1356⟩,Z2239,Z3341⟩,⟨⟨Z509,(R (R (R Z5206 u62 62) u84 84) u126 126),Z509,Z509⟩,⟨(R u93 Z1489 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2362 109),Z3619⟩,⟨⟨Z696,(R Z5368 u84 84),Z696,Z696⟩,⟨Z1762,(R Z7362 u40 40),Z1762,Z1762⟩,(R u113 Z2555 113),Z4068⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4919 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5674,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z7821,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5074 u84 84),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1391,Z6770,Z1391,Z1391⟩,Z2270,Z3451⟩,⟨⟨Z548,Z5235,Z548,Z548⟩,⟨(R u93 Z1531 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2447,Z3688⟩,⟨⟨(R Z774 u80 80),Z5425,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1827,(R (R Z7416 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2613 113),Z4167⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4946 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1229 88),(R (R Z5745 u62 62) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2177,(R u127 Z3038 127)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z5104,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1421,(R Z6838 u128 128),Z1421,Z1421⟩,(R u124 Z2288 124),Z3496⟩,⟨⟨Z574,Z5271,Z574,Z574⟩,⟨(R u93 Z1591 93),(R Z7106 u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2491 49),Z3758⟩,⟨⟨(R Z931 u84 84),(R (R Z5471 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1857,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1857,Z1857⟩,(R u124 Z2668 124),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨Z165,Z4985,Z165,Z165⟩,⟨Z1322,(R (R Z6174 u16 16) u80 80),Z1322,Z1322⟩,Z2210,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z488,(R (R Z5155 u62 62) u126 126),Z488,Z488⟩,⟨(R Z1460 u84 84),(R Z6873 u128 128),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u109 Z2318 109),Z3572⟩,⟨⟨Z607,(R Z5333 u84 84),Z607,Z607⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7200 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2518 113),Z3818⟩,⟨⟨Z993,Z5532,Z993,Z993⟩,⟨(R Z1945 u40 40),(R (R Z7481 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u120 Z2773 120),(R (R Z4463 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21970 ok21970)
