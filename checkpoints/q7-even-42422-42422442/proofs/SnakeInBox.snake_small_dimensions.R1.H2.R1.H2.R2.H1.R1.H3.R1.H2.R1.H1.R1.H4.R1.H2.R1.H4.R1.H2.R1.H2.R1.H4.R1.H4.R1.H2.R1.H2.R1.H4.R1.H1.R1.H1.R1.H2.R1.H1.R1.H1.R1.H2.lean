import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s22896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548892) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 117660629778496) (lf 11745468587) (lf 11745468587)) (node (lf 44535388905489) (lf 78070694592526) (lf 44535388905489) (lf 44535388905489)) (lf 66528306159669)) (node (node (lf 9740205152083120300036) (lf 1080971123556745246) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638579221) (lf 9298239969427482083368) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622493385) (lf 127550328717350) (lf 123709622493385) (lf 123709622493385)) (lf 17249050865)) (node (node (lf 5435957261) (lf 1135039055815114819) (lf 5435957261) (lf 5435957261)) (node (lf 1564861) (lf 140747891376140) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1153051261475323992) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 10671546511) (lf 10603823134) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115943859833552900) (lf 140753864188020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930605) (lf 3195235))) (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 16912449612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 828743700665794580) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513849524)) (node (node (lf 9597722763) (lf 1135001675037114412) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1008901982096457774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1044936275599605816) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 46731190509587) (lf 131951059927056) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074909) (lf 1044925283906158628) (lf 4094074909) (lf 4094074909)) (lf 15906676901) (lf 3408193)) (node (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 828737101985267720) (lf 48933166964805) (lf 48933166964805)) (lf 1957999) (lf 3342709))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 756691601501437980) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 140748494520356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528440295513)) (node (node (lf 95117487743109) (lf 100060658950198) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968418967) (lf 698134917183275016) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 1071964470836330564) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 30238650327047) (lf 9297969740255699828752) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309039) (lf 1071957876786708536) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3424585)) (node (node (lf 8412526037914533249156) (lf 98967723868206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 1044909887320539144) (lf 48933703852041) (lf 48933703852041)) (lf 16040911023) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 107214061027356) (lf 1543626759) (lf 1543626759)) (node (lf 7583670289) (lf 9297915704756752678942) (lf 7583670289) (lf 7583670289)) (node (lf 1108004270019068054) (lf 1062939679261327396) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050675216444)) (node (node (lf 96216999387271) (lf 123156241842252) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524816023593) (lf 140747891343368) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 140751984590918) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693)) (node (node (lf 963870386419851410) (lf 12885426204) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559295) (lf 17181139014) (lf 17248559295) (lf 17248559295)) (lf 1080992019110461640) (lf 3178841)) (node (node (lf 2751766537) (lf 123157382692916) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 1153022669072302092) (lf 59928820162629) (lf 59928820162629)) (lf 141303419347177) (lf 900799095143686160)))) (node (node (node (node (lf 90119) (lf 13087604776) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 1153029266276384782) (lf 62128917192777) (lf 62128917192777)) (lf 66528305913909)) (node (node (lf 92918464454789) (lf 107213658619944) (lf 92918464454789) (lf 92918464454789)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866687688) (lf 130849266335782) (lf 123159866687688) (lf 123159866687688)) (lf 17248952513)) (node (node (lf 9731956873) (lf 86871082516496) (lf 9731956873) (lf 9731956873)) (node (lf 1564851) (lf 1062934733740933134) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 3244337)) (node (node (lf 15101075615) (lf 131951999451166) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182341) (lf 630578719991365640) (lf 125908377182341) (lf 125908377182341)) (lf 139104396091627) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 13422362691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 14228062292) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1153055654958497812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440377399)) (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 954862085102796852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 140749837041720) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 900799095143366672) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 140748495478820) (lf 8389107741) (lf 8389107741)) (lf 1892455) (lf 3547567)) (node (node (lf 29140078370853) (lf 95669054717996) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 1098953083654029320) (lf 57729796874311) (lf 57729796874311)) (lf 16175194347) (lf 3539321))) (node (node (node (lf 10000375941) (lf 16107462768) (lf 10000375941) (lf 10000375941)) (node (lf 7583686701) (lf 1080956277062172700) (lf 7583686701) (lf 7583686701)) (node (lf 9003002018649834291348) (lf 8560118002699601379364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528306077753)) (node (node (lf 94567463469188) (lf 954868679756505152) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107986675685277846) (lf 738675560167014408) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12986944728738600517712) (lf 8560262135479863541828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535)) (node (node (lf 10256777031044682629126) (lf 8855337954478412857360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 1044942876092203076) (lf 12953575599) (lf 12953575599)) (lf 66527500509225) (lf 3457357)) (node (node (lf 88859811084653856798556166) (lf 11677564974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 140746615734280) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946257) (lf 107212047613968))) (node (node (node (lf 4764917767) (lf 131954482479132) (lf 4764917767) (lf 4764917767)) (node (lf 7583834129) (lf 774711499985092648) (lf 7583834129) (lf 7583834129)) (node (lf 53332287348821) (lf 140748494864420) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719037)) (node (node (lf 11745239183) (lf 13087211596) (lf 11745239183) (lf 11745239183)) (node (lf 106115288719541) (lf 738675560435449868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 140753058463814) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 253979) (lf 14362001436) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 129752774836304) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1080992018976014504) (lf 3391835)) (node (node (lf 7046766601) (lf 105565330604086) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947140) (lf 1153029266142167052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140753663541480) (lf 954870333050617872)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 131954818023496) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 972855590743834638) (lf 5839167571) (lf 5839167571)) (lf 139104664576181)) (node (node (lf 756683911430455428) (lf 864785697394393132) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93091568025198314593337364) (lf 1080958476085723180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778315) (lf 1099009158747635750) (lf 778315) (lf 778315)) (lf 141304224555201)) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 85222083837972) (lf 1466523) (lf 1466523)) (lf 7852564517) (lf 3359031)) (node (node (lf 15033958558) (lf 95668786282536) (lf 15033958558) (lf 15033958558)) (node (lf 8412670170696942895236) (lf 675614713446580232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091565) (lf 3244397))) (node (node (node (lf 2483101701) (lf 622659) (lf 2483101701) (lf 2483101701)) (node (lf 3154436111) (lf 14362280022) (lf 3154436111) (lf 3154436111)) (node (lf 134705007239381) (lf 140747555340310) (lf 134705007239381) (lf 134705007239381)) (lf 135805995245751)) (node (node (lf 42333143932939) (lf 95668451344430) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 1080973869248512072) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 972885277557702724) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 116558232961156) (lf 756683907336044560) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058221) (lf 127553751547942) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3260741)) (node (node (lf 99517413531813) (lf 109962706092076) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 8560117987306438590472) (lf 57729259986953) (lf 57729259986953)) (lf 1974511) (lf 3391869))) (node (node (node (lf 13221666949) (lf 983107) (lf 13221666949) (lf 13221666949)) (node (lf 4362461201) (lf 963865983540641820) (lf 4362461201) (lf 4362461201)) (node (lf 65426780905495) (lf 882795692287361060) (lf 65426780905495) (lf 65426780905495)) (lf 13872496543863466164280)) (node (node (lf 25840603750411) (lf 109956263641123) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558581) (lf 85221278531592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457315920) (lf 1153051260133146692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277077)) (node (node (lf 118208171532435) (lf 8855401004873196158992) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 140750642962500) (lf 12819292319) (lf 12819292319)) (lf 108807751488355205487591464) (lf 3211601)) (node (node (lf 2751782949) (lf 131953073193006) (lf 2751782949) (lf 2751782949)) (node (lf 118760746287240) (lf 639588118269378572) (lf 118760746287240) (lf 118760746287240)) (lf 62129722695761) (lf 878296495001272336))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 7895990182247599030312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769429) (lf 101160438923302) (lf 66526963769429) (lf 66526963769429)) (lf 1153060608667254972)) (node (node (lf 6420178585566483398790) (lf 1080980466318344259) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105565532897460) (lf 85221546967052) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 1098997064119550032) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 10478164980977407000588) (lf 16912449564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 1062968269717995608) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3318163)) (node (node (lf 128105521160329) (lf 117659958689846) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040681615) (lf 972854491232206860) (lf 16040681615) (lf 16040681615)) (lf 16577896691) (lf 1080943082922860560)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 14362001484) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 1153040261392826382) (lf 16309215443) (lf 16309215443)) (lf 139104664330421)) (node (node (lf 900812294115631238) (lf 963864884029186092) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 103916265447573) (lf 963865983540887598) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 7969876246530466807864) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 12013723795) (lf 9664299024) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 90170355662884) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 3391803)) (node (node (lf 303139) (lf 109962437656616) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 738665110377365512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080994218402152620) (lf 3285391))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 138553498501216) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 972867685371396132) (lf 134704738771093) (lf 134704738771093)) (lf 135805189939383)) (node (node (lf 42333143932933) (lf 954870335466537012) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669491) (lf 131949449314380) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305045) (lf 140750642266180) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 116560313360516) (lf 8855211853688846254096) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564735) (lf 17181138982) (lf 1564735) (lf 1564735)) (lf 7986798631) (lf 3211591)) (node (node (lf 99517413499013) (lf 123156845821996) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 8560172030501967134728) (lf 57730333745221) (lf 57730333745221)) (lf 16040943791) (lf 3506557))) (node (node (node (lf 1006706695) (lf 16912449603) (lf 1006706695) (lf 1006706695)) (node (lf 3020234769) (lf 138546787221532) (lf 3020234769) (lf 3020234769)) (node (lf 119311441748119) (lf 1044925280483328036) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 9961448981879765196806) (lf 1135017065582231619) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 66524816023607) (lf 1062934733338279944) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821465) (lf 129749620490310) (lf 17248821465) (lf 17248821465)) (lf 3326231)) (node (node (lf 118209782210711) (lf 11543085084) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564831) (lf 129752774836294) (lf 1564831) (lf 1564831)) (lf 128108608430249) (lf 3539285)) (node (node (lf 31338833174537) (lf 105565196386356) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181279307) (lf 738667310071709708) (lf 7181279307) (lf 7181279307)) (lf 13577312605488510992464) (lf 819744752043212816))) (node (node (node (lf 9740205138888510980100) (lf 954870333990141982) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 8855337967672552390696) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495457864) (lf 972885277557686310) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 140753999085758)) (node (node (lf 1140973577) (lf 117655797940291) (lf 1140973577) (lf 1140973577)) (node (lf 1007677) (lf 1062934733606715404) (lf 1007677) (lf 1007677)) (node (lf 1990851) (lf 1071984262045827152) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 98966650126366) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 1099005862830047336) (lf 1613893) (lf 1613893)) (lf 1071986469458493610) (lf 3473761)) (node (node (lf 127555698237576) (lf 138550679928886) (lf 127555698237576) (lf 127555698237576)) (node (lf 1949838) (lf 1153040261258608652) (lf 1949838) (lf 1949838)) (lf 16309182643) (lf 1134996725959720976))))) (node (node (node (node (node (lf 90117) (lf 10940039198) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 123158187999296) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 140747018125326) (lf 62128917192781) (lf 62128917192781)) (lf 68727597867093)) (node (node (lf 92918464454791) (lf 1135014319085289502) (lf 92918464454791) (lf 92918464454791)) (node (lf 64325255864371) (lf 783720898263105580) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008925627905638600) (lf 17180442662) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17249050849)) (node (node (lf 5435957257) (lf 1135039060579942512) (lf 5435957257) (lf 5435957257)) (node (lf 1548467) (lf 85221680922638) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 1153055660864077932) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 140753998405750) (lf 125908377215173) (lf 125908377215173)) (lf 62129722466349) (lf 3342691))) (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 117661971955796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 972858889278717972) (lf 64327403610133) (lf 64327403610133)) (lf 1103514964915290292)) (node (node (lf 13624254603) (lf 1135014320024813612) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 900818886621462580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120960373571738) (lf 140749836959800) (lf 120960373571738) (lf 120960373571738)) (lf 3326211)) (node (node (lf 29139004465157) (lf 9664659472) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 1062939682415673380) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3440961)) (node (node (lf 1400995) (lf 131952670539816) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 74771488620552) (lf 57729259987013) (lf 57729259987013)) (lf 62129856929839) (lf 3252619))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (node (lf 130854635823246) (lf 810734797835190300) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002018649834406036) (lf 7231952429390097743908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528440295481)) (node (node (lf 774698310208405636) (lf 1080963973643788342) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505322647) (lf 698136016694919176) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 1098986069003206724) (lf 6510338079) (lf 6510338079)) (lf 3244301)) (node (node (lf 47830836371463) (lf 7379517363785671557136) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 107762541969476) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3457353)) (node (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1062924286098456584) (lf 57729796874249) (lf 57729796874249)) (lf 1958063) (lf 9664225296))) (node (node (node (lf 2617368583) (lf 109964249595932) (lf 2617368583) (lf 2617368583)) (node (lf 4362412049) (lf 774706002426953758) (lf 4362412049) (lf 4362412049)) (node (lf 135254427492502) (lf 1071946878650286116) (lf 135254427492502) (lf 135254427492502)) (lf 14020088513050138345532)) (node (node (lf 9731956871) (lf 123158389325900) (lf 9731956871) (lf 9731956871)) (node (lf 11511056563710617616424) (lf 698136016963354636) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1892581) (lf 1062977062656868422) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 963870385950048390) (lf 13422362652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559225) (lf 17180876870) (lf 12953559225) (lf 12953559225)) (lf 1080992019110461608) (lf 3277145)) (node (node (lf 7046766629) (lf 131953475846196) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 882782498147827724) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731837160) (lf 900827137522073616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 13422395464) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 972855590743752718) (lf 53331750363153) (lf 53331750363153)) (lf 68727329169461)) (node (node (lf 110510650499205) (lf 783720904101576748) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864341) (lf 900814488574951468) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866671304) (lf 17180524582) (lf 123159866671304) (lf 123159866671304)) (lf 17248821441)) (node (node (lf 9731940489) (lf 92368640737296) (lf 9731940489) (lf 9731940489)) (node (lf 1564843) (lf 1071941932995690510) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 3309875)) (node (node (lf 15101075601) (lf 10604183582) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276696404162) (lf 639585918575034376) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507057873069) (lf 3342697))) (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (node (lf 134704738771155) (lf 738672807629848598) (lf 134704738771155) (lf 134704738771155)) (lf 66528440148023)) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8855401024664405458996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 1153051259327840312) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 117110136283283) (lf 1080943082922541072) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 107762541953062) (lf 12953559221) (lf 12953559221)) (lf 7449944167) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 140746615472136) (lf 44535120453641) (lf 44535120453641)) (lf 16175194347) (lf 3187075))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (node (lf 4362461225) (lf 1134999473395925020) (lf 4362461225) (lf 4362461225)) (node (lf 1761367) (lf 9002839860469435924516) (lf 1761367) (lf 1761367)) (lf 66528305946681)) (node (node (lf 94567664820356) (lf 963875879145463872) (lf 94567664820356) (lf 94567664820356)) (node (lf 1107989974287310998) (lf 85221278269448) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12986944728738600517712) (lf 8707836088069808390212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303)) (node (node (lf 10256777044238822162438) (lf 900799098364952592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575583) (lf 1062957274601717828) (lf 12953575583) (lf 12953575583)) (lf 108807751488355205487820840) (lf 3490125)) (node (node (lf 88859811120682653817520134) (lf 116559910174766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 972852292208951304) (lf 128106595131529) (lf 128106595131529)) (lf 7584211053) (lf 878288798419763216))) (node (node (node (lf 4765048839) (lf 138549404860444) (lf 4765048839) (lf 4765048839)) (node (lf 11216124825265393434640) (lf 6641611585233067819048) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 66526426882133) (lf 8560262117887677497380) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609204256988)) (node (node (lf 10671480971) (lf 138546787221571) (lf 10671480971) (lf 10671480971)) (node (lf 101717107974313) (lf 85221546704908) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876131) (lf 1044953867785797712) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 1302683) (lf 15033171996) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 134150821412944) (lf 565315) (lf 565315)) (lf 1925227) (lf 3440987)) (node (node (lf 101716168319113) (lf 109963377180726) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 972854491232124940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140753663525096) (lf 963877532305375248)))) (node (node (node (node (lf 1335429) (lf 11677491246) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 13422755912) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 1044913185855504398) (lf 14430150867) (lf 14430150867)) (lf 134706483601589)) (node (node (lf 900799099506311300) (lf 94568939356204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 680011) (lf 140753461166118) (lf 680011) (lf 680011)) (lf 141303419248833)) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 1400987) (lf 1044920335634071572) (lf 1400987) (lf 1400987)) (lf 6778560549) (lf 3424567)) (node (node (lf 123158188507280) (lf 98967321215016) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026937276495052932) (lf 675614715594063880) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 4630585349) (lf 1597516) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1153040261929697302) (lf 121510599237781) (lf 121510599237781)) (lf 16577781975)) (node (node (lf 24740957921293) (lf 1135002774548742190) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 1008922871206674508) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 1044942872669372484) (lf 8389369933) (lf 8389369933)) (lf 3178761)) (node (node (lf 116560313360530) (lf 6420241635954756255760) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980091061) (lf 129752774836262) (lf 16980091061) (lf 16980091061)) (lf 7449927751) (lf 3293509)) (node (node (lf 95119098552453) (lf 11543347244) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 882780298453483528) (lf 48933703852101) (lf 48933703852101)) (lf 16175194287) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1597560) (lf 13221798021) (lf 13221798021)) (node (lf 7583834159) (lf 1008901980485435420) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151174) (lf 7969876235535350530084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466033208)) (node (node (lf 25840603750407) (lf 109964249628744) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772813353) (lf 85221278613512) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401323098192) (lf 1153055658179723332) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293461)) (node (node (lf 118209782145171) (lf 9298239956233342550032) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564855) (lf 10402529350) (lf 1564855) (lf 1564855)) (lf 108807751488355205353373736) (lf 3244369)) (node (node (lf 3825541159) (lf 11677925422) (lf 3825541159) (lf 3825541159)) (node (lf 127556839309448) (lf 1152999579327774732) (lf 127556839309448) (lf 127556839309448)) (lf 7584194665) (lf 783715955024183312))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 9297942731852075089960) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 1044936275599491110) (lf 66526426865737) (lf 66526426865737)) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 116559172272212) (lf 1187857) (lf 1187857)) (node (lf 101717040857256) (lf 85221547048972) (lf 101717040857256) (lf 101717040857256)) (node (lf 1990891) (lf 1108004263508508752) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 92369580261406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 1071975468972752984) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3375457)) (node (node (lf 101166412497032) (lf 123157516910646) (lf 101166412497032) (lf 101166412497032)) (node (lf 1949898) (lf 1062926485121794060) (lf 1949898) (lf 1949898)) (lf 16443662515) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 15033172044) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1153052356020912142) (lf 14430134419) (lf 14430134419)) (lf 134705544077493)) (node (node (lf 900812294115631236) (lf 1080958479508570156) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101716973625493) (lf 8265096203806836424750) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1153029269094957112) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 882795697320525860) (lf 4362575917) (lf 4362575917)) (lf 15638241445) (lf 3522875)) (node (node (lf 319523) (lf 11274911784) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 738665111048454152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1135039063399415980) (lf 3342703))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (node (lf 104465350082702) (lf 16107110512) (lf 104465350082702) (lf 104465350082702)) (node (lf 134705007206549) (lf 1044925280483065892) (lf 134705007206549) (lf 134705007206549)) (lf 1112522164304265398)) (node (node (lf 42334217805837) (lf 1008913530995081268) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091735) (lf 1135039055815114828) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 972885277557784644) (lf 16980386013) (lf 16980386013)) (lf 3293449)) (node (node (lf 1237015) (lf 9297942718657935556624) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 882806692436803640) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 3227975)) (node (node (lf 125906229502117) (lf 131952938975276) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1153029265873731592) (lf 48933166948361) (lf 48933166948361)) (lf 16040943791) (lf 3539325))) (node (node (node (lf 1543577607) (lf 107212987154460) (lf 1543577607) (lf 1543577607)) (node (lf 7583670313) (lf 1008922871206674460) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415255) (lf 140748494782500) (lf 135804250415255) (lf 135804250415255)) (lf 1007723)) (node (node (lf 87420906365067) (lf 116553870311491) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279136297) (lf 1071941932593037320) (lf 66524279136297) (lf 66524279136297)) (node (lf 140752589652184) (lf 130849266335814) (lf 140752589652184) (lf 140752589652184)) (lf 3375389)) (node (node (lf 118209782145159) (lf 11677319196) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 130852286480454) (lf 1581121) (lf 1581121)) (lf 132506789388457) (lf 3359063)) (node (node (lf 57728185999399) (lf 109963242962996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 8707601870102859120652) (lf 1925323) (lf 1925323)) (lf 132507192107241) (lf 864780748316999696))) (node (node (node (lf 79791760605864921497911300) (lf 963877533244899358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 9298059825442386935848) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509781) (lf 140750642249766) (lf 123709622509781) (lf 123709622509781)) (lf 17181884606)) (node (node (lf 5435957263) (lf 123158389522528) (lf 5435957263) (lf 5435957263)) (node (lf 516123) (lf 1071941932861472780) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 140753058463824) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 100066161770526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926090784102505085681668) (lf 1099008061853302892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 3490145)) (node (node (lf 1044936279962452104) (lf 109964048269376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15973564558) (lf 738668406764765198) (lf 15973564558) (lf 15973564558)) (lf 1108019665060905138) (lf 1134986279256612880))))) (node (node (node (node (node (lf 286725) (lf 10603749406) (lf 286725) (lf 286725)) (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 828740402130911246) (lf 53331750395921) (lf 53331750395921)) (lf 68727597867061)) (node (node (lf 110510650499207) (lf 774711505823563816) (lf 110510650499207) (lf 110510650499207)) (node (lf 29140480991253) (lf 810742496027377708) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866687700) (lf 118753162035238) (lf 123159866687700) (lf 123159866687700)) (lf 17249050817)) (node (node (lf 79724190736521) (lf 138546787582019) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 85221681184782) (lf 1548459) (lf 1548459)) (lf 7852597349) (lf 3326247)) (node (node (lf 12953313425) (lf 117658348077086) (lf 12953313425) (lf 12953313425)) (node (lf 117111478853765) (lf 5239505895649074839560) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005) (lf 3178857))) (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 140747421122580) (lf 64327135043605) (lf 64327135043605)) (lf 1135041811574325428)) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 1080962874132234292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 972878680488017976) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 46732801187861) (lf 138548129792016) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 1071946881670430756) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3506497)) (node (node (lf 1466531) (lf 11275272232) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 74772159709192) (lf 40136939708425) (lf 40136939708425)) (lf 13503521126143666995246) (lf 3424633))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (node (lf 4362461229) (lf 1080950779503951900) (lf 4362461229) (lf 4362461229)) (node (lf 9002984002601856041108) (lf 828752496758816804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440164409)) (node (node (lf 79174300680324) (lf 900825483422752832) (lf 79174300680324) (lf 79174300680324)) (node (lf 855785096552530070) (lf 698139315229851656) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6376054815) (lf 1107993268392165444) (lf 6376054815) (lf 6376054815)) (lf 3293453)) (node (node (lf 47832447049751) (lf 7379562399781945344016) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 107762542051396) (lf 4228243487) (lf 4228243487)) (lf 66528037642313) (lf 3391821)) (node (node (lf 30239724216359) (lf 105564793733166) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 1071931485487415304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1974385) (lf 13087408144))) (node (node (node (lf 4764852231) (lf 10939367452) (lf 4764852231) (lf 4764852231)) (node (lf 7583834153) (lf 8855211861385427648542) (lf 7583834153) (lf 7583834153)) (node (lf 135254360342678) (lf 1098968476817162276) (lf 135254360342678) (lf 135254360342678)) (lf 114852565098911132447113276)) (node (node (lf 96217938927759) (lf 131948912148547) (lf 96217938927759) (lf 96217938927759)) (node (lf 11511308765289750364200) (lf 698139315498287116) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925349) (lf 1071984262045827142) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 963870386419851398) (lf 622620) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17248559293) (lf 118757658394704) (lf 17248559293) (lf 17248559293)) (lf 1049465172316979368) (lf 3342681)) (node (node (lf 3825541129) (lf 12080578612) (lf 3825541129) (lf 3825541129)) (node (lf 59928820162573) (lf 7969876222341210996748) (lf 59928820162573) (lf 59928820162573)) (lf 132507124990184) (lf 79169938022416)))) (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 116561655005256) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 1044913185855422478) (lf 62128917192721) (lf 62128917192721)) (lf 112434528969722038816768052)) (node (node (lf 110512261111941) (lf 810742501865848876) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987297813) (lf 954857684640301100) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1044953867785797670) (lf 778333) (lf 778333)) (lf 141304224686305)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564827) (lf 738675560972320788) (lf 1564827) (lf 1564827)) (lf 7315693605) (lf 3391797)) (node (node (lf 12886196368) (lf 138549069316126) (lf 12886196368) (lf 12886196368)) (node (lf 954873085387358340) (lf 639585919246123016) (lf 954873085387358340) (lf 954873085387358340)) (lf 139104127639725) (lf 3359083))) (node (node (node (lf 872488965) (lf 622627) (lf 872488965) (lf 872488965)) (node (lf 3154468879) (lf 123159664394326) (lf 3154468879) (lf 3154468879)) (node (lf 119311307530389) (lf 82468070014998) (lf 119311307530389) (lf 119311307530389)) (lf 16577880279)) (node (node (lf 15944059559947) (lf 95662612439086) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857885867424645268) (lf 9298239976024551850036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 1153055657374416952) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 117110136283269) (lf 6346436645261274316816) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 10402447398) (lf 12953559213) (lf 12953559213)) (lf 7986815079) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 828737102924939272) (lf 57730333745223) (lf 57730333745223)) (lf 16175194343) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (node (lf 3154452497) (lf 94563100622876) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254343) (lf 1153022670682914852) (lf 65426915254343) (lf 65426915254343)) (lf 66527500640313)) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 828747552714588168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348696) (lf 8781623064364780814404) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326223)) (node (node (lf 10256777044239291965446) (lf 1080943082922934288) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581247) (lf 1098986071620747332) (lf 1581247) (lf 1581247)) (lf 108807456308923179341512744) (lf 3539277)) (node (node (lf 88859811120685952352403462) (lf 117659421818926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 1044909887320621064) (lf 128107668906121) (lf 128107668906121)) (lf 7584211049) (lf 878294295977984016))) (node (node (node (lf 9597689991) (lf 138546787147804) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 7379481348182792060968) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1153051257985663012) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609204256956)) (node (node (lf 10671480967) (lf 963886874261880899) (lf 10671480967) (lf 10671480967)) (node (lf 106115288719529) (lf 828747552983023628) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 1062968266563715152) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 1269907) (lf 16107044892) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 17181139024) (lf 581699) (lf 581699)) (lf 7449976939) (lf 3490139)) (node (node (lf 128105521160357) (lf 12214435894) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 1044912086343794700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1990771) (lf 1008913528579162128)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 138551887888456) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 1071934784022380558) (lf 16309199059) (lf 16309199059)) (lf 139104664461525)) (node (node (lf 7379454313395251101828) (lf 94563100811308) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608356753915930) (lf 882806686732550200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157563658807279808)) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 855787295240175770) (lf 85222218055702) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906709733) (lf 3178809)) (node (node (lf 15033958544) (lf 100066832859176) (lf 15033958544) (lf 15033958544)) (node (lf 56630687899719) (lf 738665108229881864) (lf 56630687899719) (lf 56630687899719)) (lf 1135039063399416036) (lf 3162479))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 131956428636256) (lf 7449468943) (lf 7449468943)) (node (lf 134704738771141) (lf 828752495148056612) (lf 134704738771141) (lf 134704738771141)) (lf 16577781943)) (node (node (lf 42333143965709) (lf 1135014320159031342) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1080980466318344268) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 1062957271447289924) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 7379472327789397770256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 130852286480422) (lf 16980091053) (lf 16980091053)) (lf 7449927719) (lf 3342661)) (node (node (lf 125905692598437) (lf 116559775957036) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 882780299124572168) (lf 57729796874309) (lf 57729796874309)) (lf 16175194287) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 16912449571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583686673) (lf 109956263641116) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 90165322760228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543862660726840)) (node (node (lf 81604190059559036492267526) (lf 1080973869248479299) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 66524279136309) (lf 972862740790706184) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305049) (lf 118753162035270) (lf 15101305049) (lf 15101305049)) (lf 3162391)) (node (node (lf 100615985488007) (lf 10603446300) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 118757658394694) (lf 12819226783) (lf 12819226783)) (lf 132506789404873) (lf 3391829)) (node (node (lf 2751782921) (lf 138550143057966) (lf 2751782921) (lf 2751782921)) (node (lf 127557845983368) (lf 8707529812508821061644) (lf 127557845983368) (lf 127557845983368)) (lf 7584194641) (lf 878297594512916496))) (node (node (node (lf 40134926016521) (lf 86866519416862) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170899) (lf 7379517376979811090472) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 107756837699622) (lf 66526963769417) (lf 66526963769417)) (lf 17249001711)) (node (node (lf 1140973581) (lf 116556286296131) (lf 1140973581) (lf 1140973581)) (node (lf 105565532897448) (lf 972862741059141644) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925315) (lf 140751984590928) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 10478164998020038606860) (lf 94568603549726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 1062977065811017832) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3408225)) (node (node (lf 127555698237604) (lf 131953610063926) (lf 127555698237604) (lf 127555698237604)) (node (lf 1654926) (lf 140746884251660) (lf 1654926) (lf 1654926)) (lf 16577880275) (lf 89619862323216)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 16107044940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 6789140490831622602772) (lf 1744981) (lf 1744981)) (lf 1135041812513980628)) (node (node (lf 1138699) (lf 1080971124496269356) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 8855401021365870575662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 101160439038008) (lf 1728715) (lf 1728715)) (lf 3260675)) (node (node (lf 1220629) (lf 117657408552976) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 90170355925028) (lf 4362575901) (lf 4362575901)) (lf 16443613413) (lf 3350935)) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9002749773083725561864) (lf 1646665) (lf 1646665)) (lf 1135037413930598572) (lf 3457393))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (node (lf 130854635823274) (lf 138554572243056) (lf 130854635823274) (lf 130854635823274)) (node (lf 134704470204565) (lf 1071946878649942052) (lf 134704470204565) (lf 134704470204565)) (lf 66528440393833)) (node (node (lf 81000834017446539126980612) (lf 1080971125033140276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 8855401042256591503444) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980353237) (lf 1044942872669454404) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 30238650327059) (lf 7379508356586416799760) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592303) (lf 101165472202808) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 3293511)) (node (node (lf 125905692565637) (lf 11543707692) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 74772159971336) (lf 57729259970569) (lf 57729259970569)) (lf 1958119) (lf 3383707))) (node (node (node (lf 2617319431) (lf 94568939094044) (lf 2617319431) (lf 2617319431)) (node (lf 4362444817) (lf 1080981565829988380) (lf 4362444817) (lf 4362444817)) (node (lf 135254427492562) (lf 972867685371740196) (lf 135254427492562) (lf 135254427492562)) (lf 2072701)) (node (node (lf 9731956875) (lf 116561319460940) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 1098963530357309448) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 17180524614) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 819742003734659206) (lf 12080021532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702584) (lf 134150821412934) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108474212521) (lf 3408215)) (node (node (lf 57727112241161) (lf 12080218164) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 1153011673955860492) (lf 1663115) (lf 1663115)) (lf 141303419363565) (lf 864770297789153296))) (node (node (node (lf 9740205152082650513412) (lf 1008893184392585246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 1080956277062467624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441764553) (lf 5369282598) (lf 119311441764553) (lf 119311441764553)) (lf 17181819070)) (node (node (lf 1140957193) (lf 131949449314371) (lf 1140957193) (lf 1140957193)) (node (lf 1007679) (lf 1098963530625744908) (lf 1007679) (lf 1007679)) (node (lf 1597603) (lf 1071986461069115472) (lf 1597603) (lf 1597603)) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 105563719991326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1108015261108060268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722712141) (lf 3514795)) (node (node (lf 1400875) (lf 12885524544) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 6789140487533087719438) (lf 53331750395977) (lf 53331750395977)) (lf 2007157) (lf 1135014318145765392))))) (node (node (node (node (node (lf 548869) (lf 11275624488) (lf 548869) (lf 548869)) (node (lf 15772016811) (lf 12885884992) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418129) (lf 882783596988366862) (lf 62127843418129) (lf 62127843418129)) (lf 66528306044981)) (node (node (lf 110512261111943) (lf 878296496611885096) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638464533) (lf 8855247897879028072492) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374647496) (lf 127550328799270) (lf 119311374647496) (lf 119311374647496)) (lf 17248952545)) (node (node (lf 9731956877) (lf 9663905808) (lf 9731956877) (lf 9731956877)) (node (lf 1548443) (lf 85221681266702) (lf 1548443) (lf 1548443)) (lf 7047258181) (lf 3178801)) (node (node (lf 15100797073) (lf 123155906297886) (lf 15100797073) (lf 15100797073)) (node (lf 125907571875973) (lf 630578719320277000) (lf 125907571875973) (lf 125907571875973)) (lf 110016382146554406048989228) (lf 3211625))) (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 131955623329876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632900) (lf 1153040261795479572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 1135006070465986612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 1044936275599687736) (lf 6510321749) (lf 6510321749)) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 756683904920027152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107757) (lf 1098968479434702884) (lf 8389107757) (lf 8389107757)) (lf 15369543845) (lf 3522881)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1044909887320277000) (lf 48933703852103) (lf 48933703852103)) (lf 1648379043718676526) (lf 3449251))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (node (lf 3154485265) (lf 900812289282998300) (lf 3154485265) (lf 3154485265)) (node (lf 9003002017000365523092) (lf 7969822192339821985828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306077785)) (node (node (lf 94567664820362) (lf 105558217089088) (lf 94567664820362) (lf 94567664820362)) (node (lf 1107989974287311026) (lf 698140414741495816) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 140750642348100) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 10256632915856606773254) (lf 900799095412162576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 972885282054144068) (lf 12953575607) (lf 12953575607)) (lf 66528037642281) (lf 3440973)) (node (node (lf 88859811120685952419553314) (lf 109962840309806) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906181) (lf 1107960283043250184) (lf 128107668906181) (lf 128107668906181)) (lf 62129856946281) (lf 79169333723152))) (node (node (node (lf 2617434119) (lf 131948912074780) (lf 2617434119) (lf 2617434119)) (node (lf 7583637521) (lf 6420241649148895789096) (lf 7583637521) (lf 7583637521)) (node (lf 1777753) (lf 1107975676206120996) (lf 1777753) (lf 1777753)) (lf 141304224719085)) (node (node (lf 10671497359) (lf 131954482479180) (lf 10671497359) (lf 10671497359)) (node (lf 11511308769138242404392) (lf 698140415009931276) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990885) (lf 1108013059601662022) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 237595) (lf 14227767324) (lf 237595) (lf 237595)) (node (lf 17248559289) (lf 127553751547984) (lf 17248559289) (lf 17248559289)) (lf 1080992019110232232) (lf 3359067)) (node (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 8707745985290935238668) (lf 59928551661581) (lf 59928551661581)) (lf 140753663541484) (lf 107212048007184)))) (node (node (node (node (lf 1138821) (lf 13087637548) (lf 1138821) (lf 1138821)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (node (lf 12396716465226405969936) (lf 140747018387470) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 139104664576213)) (node (node (lf 110512261177481) (lf 810742495423397932) (lf 110512261177481) (lf 110512261177481)) (node (lf 93091568025198314593337380) (lf 1008900880974053420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778323) (lf 140751984590886) (lf 778323) (lf 778323)) (lf 141304224686273)) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 882790749048438804) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 3424565)) (node (node (lf 15033680016) (lf 94569274638376) (lf 15033680016) (lf 15033680016)) (node (lf 1026930679425286276) (lf 1152999579059339272) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057823917) (lf 3178861))) (node (node (node (lf 1409359877) (lf 1335372) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 131955757547606) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 972859988790345750) (lf 121510599237829) (lf 121510599237829)) (lf 16577880247)) (node (node (lf 24740957888523) (lf 107214061273134) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 107757508804676) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 98966046916740) (lf 7379454313390888255504) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123837) (lf 10402529318) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 105564659515436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 828737103596027912) (lf 48933166964745) (lf 48933166964745)) (lf 16175194343) (lf 3375485))) (node (node (node (lf 11074183301) (lf 1335416) (lf 11074183301) (lf 11074183301)) (node (lf 7583686697) (lf 1135001672419213340) (lf 7583686697) (lf 7583686697)) (node (lf 48934106488855) (lf 882795691616272420) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 25840603766799) (lf 1080969471201927232) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 882790748243132424) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348688) (lf 1153040265016705092) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195157)) (node (node (lf 100615985488019) (lf 9298113855443775946768) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 1107993270875504708) (lf 12819292335) (lf 12819292335)) (lf 108807751456828358694338600) (lf 3178833)) (node (node (lf 1384489) (lf 123156980039726) (lf 1384489) (lf 1384489)) (node (lf 127557845983428) (lf 140746615816200) (lf 127557845983428) (lf 127557845983428)) (lf 7584211025) (lf 774708755769425936))) (node (node (node (lf 10134560903) (lf 878297595452440606) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 7822203205952626606120) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1153055656032239652) (lf 53332287332425) (lf 53332287332425)) (lf 1153060609204125884)) (node (node (lf 11745353871) (lf 1008922877850550356) (lf 11745353871) (lf 11745353871)) (node (lf 106115288703145) (lf 882790748511567884) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 1071975465952673872) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 1269899) (lf 983068) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1044953871208480856) (lf 614467) (lf 614467)) (lf 109412288176133265261412394) (lf 3539291)) (node (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 140746884169740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986913395) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 12080144436) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 14227767372) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 140747018469390) (lf 14295916691) (lf 14295916691)) (lf 139104664461493)) (node (node (lf 900812293645844612) (lf 107213927055404) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916265447589) (lf 8855256906177794457646) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 882806687403638840) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1071941933532561430) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3359035)) (node (node (lf 1335331) (lf 105564391079976) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 6789140484234552836104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9298240007368016167084) (lf 3244399))) (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 15033368672) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 90165322498084) (lf 119311307415701) (lf 119311307415701)) (lf 16577650871)) (node (node (lf 42334217707533) (lf 954862087988478004) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 1135023662652096588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1071964470836248644) (lf 8389369885) (lf 8389369885)) (lf 3227913)) (node (node (lf 954862087049461892) (lf 774698305845559312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898681516) (lf 134150821412902) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7986798663) (lf 3162439)) (node (node (lf 125905424130181) (lf 117659287601196) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120437257) (lf 7969876220142187741192) (lf 44535120437257) (lf 44535120437257)) (lf 1958123) (lf 3473789))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (node (lf 4362444841) (lf 116553870311452) (lf 4362444841) (lf 4362444841)) (node (lf 135804250415315) (lf 972867685371658276) (lf 135804250415315) (lf 135804250415315)) (lf 13872496542763149099064)) (node (node (lf 9961448974183116652550) (lf 1080973874818842696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558569) (lf 1044920334828765192) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248821469) (lf 127550328799302) (lf 17248821469) (lf 17248821469)) (lf 3277079)) (node (node (lf 118208171532423) (lf 11274616860) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564847) (lf 127553751547974) (lf 1564847) (lf 1564847)) (lf 132506789404841) (lf 3424597)) (node (node (lf 7046766631) (lf 100067638165556) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 6789140486433576091660) (lf 1663051) (lf 1663051)) (lf 7584161873) (lf 810737552788455440))) (node (node (node (lf 9740061023700435124228) (lf 107212987531294) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308936883) (lf 900812289551695912) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449987498068) (lf 107757508788262) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 17181884654)) (node (node (lf 44531361898509) (lf 1080981571400237142) (lf 44531361898509) (lf 44531361898509)) (node (lf 499739) (lf 1044920335097200652) (lf 499739) (lf 499739)) (node (lf 1925283) (lf 1062977062656868432) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1071984265065775208) (lf 1728707) (lf 1728707)) (lf 16040943787) (lf 3440993)) (node (node (lf 127554691563656) (lf 12214796342) (lf 127554691563656) (lf 127554691563656)) (node (lf 15973564558) (lf 8707836057283482812428) (lf 15973564558) (lf 15973564558)) (lf 16577880243) (lf 107212048367632)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 983116) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 738671708118220820) (lf 64327403610181) (lf 64327403610181)) (lf 1135041812513980596)) (node (node (lf 1006739467) (lf 94568939716652) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 8855446057362144362542) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 972878680487936056) (lf 1728667) (lf 1728667)) (lf 3293443)) (node (node (lf 29139004465171) (lf 123154966773776) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 90170356006948) (lf 8389140541) (lf 8389140541)) (lf 15906676933) (lf 3375425)) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 1153011673687425032) (lf 44535120453701) (lf 44535120453701)) (lf 1135039063399366828) (lf 3482023))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (node (lf 130853629149326) (lf 16912449656) (lf 130853629149326) (lf 130853629149326)) (node (lf 9003002018649834406084) (lf 1098968476816818212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393785)) (node (node (lf 95117487743115) (lf 98966986227764) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669463) (lf 1080981566367072342) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295956) (lf 1062957271447371844) (lf 138553499295956) (lf 138553499295956)) (lf 3178765)) (node (node (lf 47830836371475) (lf 7822230214356251344912) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 101165472284728) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 972852292208869384) (lf 57730333810761) (lf 57730333810761)) (lf 16040911023) (lf 1335363))) (node (node (node (lf 4764803079) (lf 95668450738204) (lf 4764803079) (lf 4764803079)) (node (lf 7583834157) (lf 8855193846986918133790) (lf 7583834157) (lf 7583834157)) (node (lf 118761685926038) (lf 1044925280483409956) (lf 118761685926038) (lf 118761685926038)) (lf 14020088513050675347548)) (node (node (lf 87420906365063) (lf 117653516156995) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119913) (lf 1107970729612066824) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 1044953867785797702) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 963857191810515078) (lf 12214255644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 135250333057094) (lf 12953575609) (lf 12953575609)) (lf 132506789159081) (lf 3424599)) (node (node (lf 3825541157) (lf 117659824472116) (lf 3825541157) (lf 3825541157)) (node (lf 59928551710733) (lf 8707691942095406694412) (lf 59928551710733) (lf 59928551710733)) (lf 141303419363561) (lf 900809545336029200))) (node (node (node (lf 9740205152083120300038) (lf 1080950779504255006) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1482805) (lf 8855401018067335692328) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 118753161953318) (lf 123709622509769) (lf 123709622509769)) (lf 16510730430)) (node (node (lf 44531361882121) (lf 131954482544752) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558540946620442) (lf 1107970729880502284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8929278100447367282850) (lf 140753863868496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 10551960982613777399822) (lf 109961766567966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1108016360619688046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3539297)) (node (node (lf 7181033515) (lf 116561118134336) (lf 7181033515) (lf 7181033515)) (node (lf 62127843418185) (lf 738668409583337486) (lf 62127843418185) (lf 62127843418185)) (lf 68727597867123) (lf 1335324))))))
set_option maxRecDepth 524288 in
private def p22896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38543824e5980ba384e7098db69caf10946324dd386e614641e38dd29be737cc60f4e558a6636d26f9c0491be5394e1b98dd29bf337e43824e519c6e3182727c50f18c9393602f85369c9713746d34e1b9b72386a724c6b500f1391e28c85649c8b36c403c4e43887a0a7c3114db983aa30da040c05f1c2e01e203fc5391b71000603f80010101390671c8c689c7f061417a4e3d88960abc0b14e3b84161662028c37300a135ae22d8d6a9c7317c4333861c9c6f17846344e358dba1ba26d8cdb10e5938b60198dfe9c4f1214244841d078e38b2028c0511c4d38ce0cd853b039538c66fa8c629c5f107421b8e2d86fe3142715c253147538a60158033005e307c628843706e61464713c3c70721253e0cd82b1129e01fa712c18117fd388e2ef8c689c4308c40e44e1f86da066c29d81cb07320abc225863a9c3b1cf470481c89c37315461b805f1c3301fc70bc6bd1c2b1c7439f8db69ba701341c7453786da14dc226839885cb0ac4324828b05ca374a709c7370f561acc03e4e11886e04c2703ce0709111be637c8c649c1f1c7439f4e0d801a006409ac439053e04d2705c63b0a8235ea704c7710e05381e26c8c688a070e8c1b5854d0b8e318c6348e050e0a1c7439f8de50a0538166f485038cea319a003c5030a9d00166da8d990f09000e61b8c550a7601c45ff80030002001400382311bba07240bb87050e3a1cfc1cc844b089a0584701c2bf18cd380611981c89bff0dac287841f06fd37f639b87ab0d6637ee03e807f005637cc6f34df98e3a1cfc6da4df7851604a26fac67518d137ce07980f91b822ffa230c41308c137c62f8852309fd37be210837e9bdb148c21a87b09bd701246e04de9856a374a6f3c031005a2f626f2c53708a20e62184c7710d750b2e037809685930b2418482ca9bc7104c2224de180c2027c0054dd38336374a6efc6670b2937760cd8231039203546edc6ff1bb31e8c3654dd7802200340ae4dd5928201f26e9c53100ce072a6a8c19b02220ac40e5862582961c043cc86d6855b07c41e6809a85530ab418182a88c4316c433b459f86ae35420b2c3530cf505860b2801902c1166e08b812e89cf1894273862089cb167c272859a814f0fe41f980a701e13746297854e857b17c430f42b9857a0ae418a4dcf92fa25e4168897a9b9b0d3c1624dcb822e057a6e4c71d0f15371e3d58dc58e6e36d2109c52f0a6231f20d6c199006e084c0d640a1814203c238dc2ff0e521c6a389c7a70e25370e10f8227040603126e0c0a1018936fe0b780c49b7b10542fd4dbb8346080c0144da780be369a6dcc2b3039536de29d8db586da0e5a6d9c2730629253e0e589418e4e1aca49fc94f1282180c49f494f8c0a18244a746f180f61bc46d8c7ad0d691c263d187089b5f15346d6c1c91b571c9c3c24da98f561c1a6d3c36d072e01ec6d2c7370f561aca6d1c2010475368621387b50eaf1e9c3ab4d9f8b8603c41fa47b186e60f2402383908f4b0f1c2b046a78a7a158a32fc4b70cbe1ec435387750999197e25b865e8d531aa43d24d9d8956197a6cdc36b06f936663d587369b2f06640d64d958a8a245a6c9c06f0125197e32c865e9b230dac28383b506f9363e36186f29b1b141c1dc854e85cb0b9437d87ab0e29362e10080a501e1362630c866e9b0f045c09840cb86b219f2063c0c7001e032a6c2c6370cf5360e30a860f09fd360619385850cc535fe3bd877d0e4935f61a6868b0cf6150419784bb0ce215c409c4d7b8d1635e61a6867c8ebf11543af86ea9aef0f6c2db867d061615e209cc66f0ce217c428e84fe826704cc00881388137026c0068098871b01441c6469b80161a6c34c4d7586ae19fa6b9c5cd0a561542369c50903591a8635086d29ae309ec18a4d6f84e60b1a6b6c18101e2007c0af4d6b822e058a6b4c3730342014c0144d67840208723cac7ab0f292c2e58584a29acb149c029838e9ac71dc43994d618302057400f80f09ab31eb437846f98be218ea150c04f054204d2352c6a50df102a60b780a89a9f353c1bf47638f321d8a554c28b15511b9e6ac86e68d631b9c3588773099d357e08c815c9abb045c0ae4d5b81de09026acc7bd0ee5355e18a85f70c75355607782010481354e6a284ce9aa3170c33e46c38f461b0a368c6d10251353e09487311a9b1e6436847918f461e426a5c7ad0e5935263b9875b8f7a1d6a6a3c6dd0ee9351668687748ebf1aa43af4d438e661dc437b4d33865a34ca6a0c70f0f4e1b7a69fc72d0f5a1e1a69ec6050646198269dc70f0f4e1ed22b4c2010479159e29f856089c7159c27185689a73087418a81a704da0a3a69bc4d30f711e76055857b1a651aae355879c9a470c946914d31864234c269ac1a3034a0c52699c2010445345e32c8d169a63196425b86050cc134be68d835c9a5b1c8436ec7b30db934ae0d8833104391c363d9870c9a530dd41bb84a28fbf1f8c3ef80289a4f11ac20884289a4b104422a4d23896e16043314d2184e6347e1008331062934760b384b702e5346e68687209a3318ac13782b69a2f12dc3304d158a2e1582689c6ef0e4f1eac37d46af8d5e1c9a688c1170051343e20984429a1b1ecc3d84d0b8e3e34263de86e68dc702ac11146ad8662087a269c6ad0dc513460b384ad063a05ca246c4d3091a1342683c5790626128a682c3db07e5) (q (ReplayFast.packedGroup 6 0x7546f24db980ae31545cd8c371c5214ec1b68db907321cdc3d586b303aa01f26dcc05718aa1b245cd8c37185636e40ea844b0a7e38a41b6899900fa0f1c35a86bd0d7631443d6871d0ee21cb439f87031c3e38cc2f882af028a319417a89730a1e06247134db99c52073c7094d5d8a32145c72b8c508d9331546ae8c370a7631140378c2b06da015c6dc8c5d089e1b226dcc06d00de0f3461b8c4518560ac45ff89eb046239dc4e34d5d98aa015c6228b9b186e003400b8db901e635740628de69b7331145cd8c3703b2015c70c4d5d83b2384a554c5150ae2176c2cc4a7581f201e2322cc650516109409445b989ba36d215dc5170be2188c30e863b04e60ccc1514207856238ca0a5c0430125026615d80f31b722e6c62f8c55029607c404885b91b722e6c62f82bb029607c40798099079631441568a74829731540798c45029630ac10380910b73191461b4207988a052c615836d01e6073c61b819b00d614ec3228093079a0f2c2ae85590abe081c2dc83990e7a1dc43818e3303920abc1188e251ab916e62258c3700d6045c70a8162840f30dc0e7853b00d6066c1b680f3040e0e6439e87710e0638cc0e482af045208c46b08bfe840f31746228c370db2319c2258ddd1552214c51d884f0be213fc12a863b13a60b0c10385b90479377636c8c6700d6192c63285f11c2a18ea322c53b00d6066c079800f002201045ec80f517fe0604078815d1b6e08a41578ddd0e79052e1b680f300d2378c04c80910c8a0f341e5804318ba314460f844f0295378e034836d01e6073c61b853b056238cc37e87050f5a1c7439686cf0e7e0e64225844f18ba0f342438093083a00ac02380430082314460f8bd906f6044405a8126955331746288c1f0842311463282a9088a2aa2322c2b1186d052e0a58e1b0a02142c3228c60927b066c085810917b22ffc04f823100c607346ed80d68893010c0484445888a125c22446d980d6398a364c2b11279052e0888421029611e436c871d0ec915d660f8c4518ca0aa414589da8577317c6dc8b9b0aea07c462a82bb079a0f2c62e8c510d9229d404880110086010460f8bd90842246c6ec891d1bc6104c28b845d123214fc1f38e510ac53766225844d1c06058a53acc5d18be36e45cd81f118aa0db46158069089e30dc0cd853b07321ce43d6872d0d321b3c048802b0086010460f8bd902221084005812701620dea364cc5f1b722e6c62a857505760f2c62883cd18ba07c40858bd9007229d461b853b00d6066c1b6810917fe027c11886c905ea06140ae8161021e112c00583991c1e1a8a53acc5f1b722e6c62a857505760f2c628810b17b200e41e68c5d06da30ac034844f186e14ec1cc873d0e761dc43d187030d9614ec0cd806902122ffc34f809f0462035409e81cc8d9314ec0cd82af057e073463387051c1e14da15dc1f1013207c461b84e30d9230ac04b804117b204245ff8231138e29b415d823b048608042ed89b104223182536ce3f1bad1b260f88c3702162f6404b802b0086307c088810917fe1a7e29d806b03360db404f82311bc21a8c34f86990e3a1dc43d6873f0e061b241cc81cd028a03524a5c373072124be719807f055e396c63348098a7601ac1b686fd0e0a1eb438e872d0e7e0e6422584871c5e10dc01c8c508aeb311462a88090a0215d449783cd07963174628850b18c230dc32281d31349250e06b8dd90e7519163228c6918ce17844a5492f94ea31122bac501188a30dc4978559079a0f2c0478c5d18a21f143e089230a16143c3228c6118ca319c2f884ff0ae215d46318233121e0d5c11e492f9c0e30ac61b8e6d128520266228c5506da399c4978c2b14da29d41e683cb18ba314461b880917b1377670481cc929714fc2b1480983a6269440488070c9619146348c6518ce145c2f8853f1296158c27f87330b8a17842b5877118c21e4c10883e70b0d372e24e845c94eb30dc0e9899894db2f64622836d039e30dc03589430ab20f341e5855d011e317462889230c9619146328c6918ce17c44a587330e561dc43d587030e6e387a4a5c03906fa0dfc1f3841d1c7231824a1cbd9122e073c4a1894582122ffa4a1c53b00d6066c1b68231013e07246ee86fd0e0a05dc3d6871d0d321cfc1cc844b1b96057c60f810f006a002a497cc4518aa0db409d80691c0e30dc29d82b1125e0f3462e844f127b0e6439e87710e06074c719492f988a29b404a892f1296250c02182df05c224f44a2827306560a8a536cc37188a04245ff81d3046229d45368e779b9a0d3c187823a9c0f01a4622836d039e30dc0cd853b0562072c382871d0e7e0e64225844f18ba0f347034e6798aa399c0e78e6f8082042c0484e679cde399a6d4cda90df539be61b853b00d6066c6228e6d079a023c62e89230c8a319c6348e6f1ceb0724739c2331ce319d46314e6f8a7601ac6fc4e6d8216245a735c0411cd3042c0494e239c46318a723c3cb1c8d399e085890a9c3700f4210811106fe052c39586d58f561b526dccdb91c35399615881ca9c9f10dc21c8e4f18a10a66177818c852b0a6414a83149cc714dc72e807f833601fa6f9c56d0b0d36e66dc8df29cc30a7c0994e5f8a32158a6f2c36d056a37947198e5d9c121cf270ac2af1c2a38ca72cc05f00f937ce62a8c3701fa2f6472c802f1be5396e22d81629c2b) (ReplayFast.packedGroup 6 0x52c1c08c51010637b40288c65183e044414581470bde0b8a0a5c01101aa2e6c61b806f1856311462a853b00ae0db40e982070e0a1c7439f814b05750e06001839d18be138c2b2851518c20b9c711414b8022015c62a80d5173601bc6158c3703a6081c382871d0f3601b45ff82310a76317c0a5851518c238c4173c56d0b9616920a5c01101aa2e6c02b8c5500de30ac61b81d3040e1c1438e879b0dfa1eb43c0806d17fe08c429d819b003600741b68003073a317c2b0814b0bda17c4632850f09c231a42ef85e11bc5052e2e284ff0ad6169471140d58022003400e8c5500060e7462f83a518a214641c7409985ce0732008cc5500060e7462f8099002231741d783a1173631440f88047012d02b63d586c680230db4001839d18be00440f882ad0296025c60f802b008e01046288bd9015a14a429e853f186e318c633823301aa30ac0798a6d055e24f206ac19b06da01a408882b5039a1bf43d686991bc22512056c003073a317c27185c50aca140428a8c6104220f9c1c087330ee21e4c2c3856d1c4500465cd8c5f00060e946288051183e02b461b853f18ce07542268c2b0a52017c0cd853d18c608cc0e486ff0f461b2c28c839d091201345ec80fd002205dc0c08bff013e0352008c003073a2e6c1d28c5118be14640568c370a7a318c0288c1f0a7e319c0ea844d18561224008852900be066c11981c90e0a1c7439f85f4889b017c088844c815b02b45cd45ef86b605dc0c6448986e60e3a23bcda904d502b662f8003074a314405680fd1ba62f62226c2b508a2189471940ad80be000c1d28c5118be0e7428c85650ac230dc29d819b039e38a403b86bb0ee21c0c0e482331c45026662a8099188a30dc62e8c5f03a614ec035836d015a14fc633844d00fe0b9e382871d0e7e0e6a056cc45186e317400183af17360e846288c5f0a320e7402381d30a7601ac0cd8561015a2ffc11881c90df61eac38386450b8a000c1ce8c5f04d638dc63082111cd22f62056c003073a31741d08c51075e02b45cd414d83a6107429d806b0562113c1038d510e0a1bec3808c1f0e3a1eac3cc843d0eca1c5436b8c65029a192c0bb847705ce131c161c35b0321026604c8c548297010c04b41278b4a0276382871d0f35014628c8050813330dc29d806b033631141b68003073a317c0e986c91736026416184e909d6146428a8c5118c2052c5ff82310c8a072437e86ff0f5a1e8c39686cb024e0e0460f8117008600a404e80d68703146462885011aba00f41c0412787ce049a0a5cc5f05861454630851918a213ac27486c91736026461b8c4503a6000c1ce8489022e010c0a586cf005203cc08286fd013a2f643d6803904220f9c36080bc8913317c161851718ca14642808099186e31140e9806b00060e7460f8d5d05161224633807f0bde18fc382860d0e3a1e82244c45b090e122425c8447082e24be0c0815e85871b245cd8c37188a074c29d806b0336000c1ce82c317fe08c40e486ff0f461b2c32280d7013e049a161c6c91736000c1ce82c30212052a367c06b125d0b0e3648b9b013230dc62281d300d6000c1ce8c5f015a0b0c633807f0e0a1c7439f8109012600440c0853b00d617d61b6815f08960e6a161c53f08b61584243848909720b0c2f885f5088d0b0e31d82c30d0e19f408485b31ad902b60238109012502663648b9b186e31140e9853b00d6000c1ce8c5f18560ac410386fd0f5a1b3c0568099183e052c079893c8133145c632851918a2357401e8098815b30dc0358c4503a630ac10387050e3a1cfc29d836d015a0aee6338451073502b661b806b188a074c61582070df61eac38386c91736000c1ce8c5f0a7e15840568bff04620aec322c0f5024d0aee2e28003073a317c71b826b18c20844093ce6b17b102b6001839d0d922e6c08480ad18a2011c04940ad985631143648b9b00060e7462f8c3700d6074c10386fb0f561c1c29f85610212052c60f87010f321b5c1588111028e05dc29d8d510896171437e87ad0d9e1a640cd836d057600f4007804100162f64243841d01e2049c11480af015a09aa15dcc5f0a7e30dc0358c4503a630ac10386fd0f5a1b3c34c853b03360db460f8d51007a0444225800b013a2c7c15d8644963f30ac0888c45163e1074094828b18ca17c4218863b06a60b140d282791a5200a2364c003073a317c03983a503e6314428c85650a7e1b246334051886e0142364c6c9101331a426c848a8e2f1ef438b82fe8d93311421b8435183e0aa4632828b0d3f18fc4f24099822237da001c09918be31543648003186e01b45ff823100ae01bc615853b033607c41b6800d002e1a7c62e844f07321ce439e87ad0ee21cb43678703039a0abc15a82f318ce09fc29f8e4718a2202460f829f18ca37fc01c8bd902160312404c111084200f4094469f986e01b45ff823100ae01bc615853b033607c41e682ad01e6042c5ec869f183e38346328db91012073415782f506ce31a26dcc5010a1e29d672787b118a11a7e08880350d3d000e62f80991b7201c45ff8c55186e14ec5cd86c900ae29d462e807117fe015c0ea80f9000637546ee4a7598aa38a470b8a749bc7318c2b68c609bbb066c0ea8e209b7330ac62a8c370a760db402b8db918ba113c1cc87370f561acc5cd81d51bf536e66158c55186e2e6c02b8db918ce))) (q (ReplayFast.packedGroup 6 0xdfe1b9838a86fb0d4c6c242e586e6359215dc30f06160b1a001cc55000601ac61b422788261172056c0ad0e5503661dc80d884430884182822683b700f4322413583ae0df2087c51f1ca5001e1a78d20800b04241fc400398aa000c003800518ba0eb43208c6718d20f2461b4005800a3154001810f073a0e8c62884371011043e002837f000e315461b810f188a04d46158c69000614bc0eb837d18c611bc70241cb8e3a1c1209ac0d50086000c0378117026a319431e8c67057e35aa087c37f000614bc324864303b631946338c69087210b4630810f185617bc382871d0f1615342e38e70821f0dfc06a80030a5e01bc08b81cb0cea1eac63187850d31001e0018c55021e31741d680d5000a14bc1b68543186e284c1e7838f000e000c1d680d50a5e0db403781171bb20b92003c003075a14bc1b68c4503b61b6463382bb00060eb42978dd10722001c2808c6518c210f472041cb83360db437d8737039638f41cc410f81aa001462a810f073a000c1d18c51086e1ec428f848b18c2000c2a185d3147613642f5410f986e000c297836d01aa043c3b8873d072d0dfe06a80030a02141c53a40058006315461b8005075a0dfc3208c6718d20f26001867518c6066c29781d70b9a08cc1be81c909be049a1bfcc55000a0dfc61b438f9856113c172c2e507310dfe1bf8c6700060eb42978e3103ae066c6b982331b590dfe06a8003075a14bc29b82e58e7a1dc4087c7890e06284c0cd81d7134a15440e4808f04aa248a002cc3718aa000c62e80050746314408785490a8a000c06a8ded18ca31a431e8c67000614bc17287050e3a1e6c73980030a5e19d42d38c6285cb066c73a410f800630dc281800301aa317462a8005074631446f68c650a0a011c1b9839d186e066c29781cf05ca0354023806d021e024a172cbff04620724382871d0f16152c2e98c610a3e0e3a087c10901a900160028c5d186e000c62a852f05ca043c615837f18ca141431e8c6718d2075c1be8e7086ff000c0eb8de518ce000c29780d51bda31442838e3106fb066c2ba410f81aa317460f836d000601bc1be83c918a2141c01e852918ca18f42128c6706fe0afc22d873105e6058c3cc827f021e1b42294cc1f01aa31741be83c918a200f4001819b0a5e0db42c383990e721cf43d687710f021cb438187890bda075c06a83c918a2267c22d8c670c5214a22f6c00303ae38ca2c3c0d518ba0df41e48c51007a000c283806f06da112c2c382af0c560bcc17a816318ce09fc08785f11c16121420e8d4e8b0f000c0eb819b000614bc23781ca86fb066c001852f039e0df463285050c7a319c6fa8c630aeb08cc2e68dae86fb03540e78c5d0336000c297836d1bda3144283803d0aea0e6439c873d0f5a1dc43c0872d0f120dfc2a6841d0ba631a4630837d0a3a199c2f6861c8aeb073c0cd80030a5e11bc71981c90c5608cc7188c668a530df463442e5986e31541728c5c8793011c1e482ca85cb0b94001850383ae2692237c0030a5e37e2172c0d5000614bc1b681cf14260f2462885070b0d001662a800518ba311460f80030a5e30dc0ed82e51856113c6a842e598ba0354001852f183e0eb4622864d186e076c06c8c51008e0dcc36c8c6705ca1eac3b087850a9e0e44003850118ca3184237844b08f210741c9446f8be20dcc001852f06da11bc06a806f000614bc0b08163030200945ff852918c611362a0857109fd0b96001852f1b89036601e8d8d1a7e1912002c005183e311406a800318aa0e8c6288ded18ca0a2c1548003188a035462a83a318a237b4632864913c90016622800318aa14bc1728c2b0a0631442838c3703b615d4633845b000a37442a68df9089a150406c457583b6190c03f8dab0a9d140e06a8ded079215d2172cc45183e315461b800303b6000c297836d01aa37942f782e518ce1bf43828c650f5a1c746f6872d0f163144283803d0a060dfc630841d085a31a235dc7b30ea91a662e3854c8c8b0dac2838dee87030db41c0456b87b616521bec00306d6141c1be84e10a9a15ac2e2857d18c2189628e8dde8c1b0dac1bf444d800611346fa82af18c630dc29585f58336072a2f7c19b0a623992237c2af08de38ca2c3c2bb1ba114a60cd8e55046e3872237c7050e3a1cfc1cb444d8006192437c442d8a3a38e21cdc52f1b690e4628286471ba10e06227839885cf066c70042e38146128a15dc7850f561cdc1cb42ad8be2148c72140d598aa2e6c02f8003076214bc1b680d5072d07362b88dde829b1af46e4854c8297372435e41478b8635d206cc5cd18c5035600183b103d237f204cc42d094500462378a288007004402b8c5506da317c06a8b9b00de01b46158c3717fe066c29d80030a7a14fc6318c67046e114415a8098800703545cd814718be000c62a81f11c8e31441d08c5d055a03cc1ce85650a2a3184271801100da2ffc61b806f1856015c71182310a76066c1b682e70f2e1e6c3d1871d0e761bfc366839b039a051406c414798aa004406a8b9b186e14ec0378c2b00ae0db462f8c4503a6081c382871d0e7e052c62e81470a7e0aea0a5c011186e01bc615800d003a3154001839d18be0e846288519029a0e420a3c01100ae315406a8b9b00de30ac61b8c450562074c10387010f321b5c37d87ab0e2a1c1438e879b00da2ffc118853b18be) (q (ReplayFast.packedGroup 6 0x3c404783d29b230cfc1ae489382da05bc4498897005136266c483e507c22bba6c4caf307ce2d126c0cd8103a207845654d81963207545644d7d9afa078c0eb8b189afb2c840e88b308f370c1c189822302da05bc599879b0052068459181d11afa2d2c5ac853b15f20684591820d110a217401b84eb1126122405a839d0f9e369c0478ad89afb0c1c189822303422c8c57c820d1afa224a3cdc3070626088c57c837316961e6c6c08b228f372ccc5ac853b06e62d2c01c84e9037e073c3cd8b7503de2b6407e83a51b4d1e6e0e78b3316b201ac29d837316960e8c283879b0a761e243cb8b689b0b14bc6d34d81841a225c6bec3e316d135ee1078ae89aeb12f41998d889ae702ec0ba41b78abe07dc0d08029036e13fa6b6c37708bd35ae2558d2f0cc5359607787289ac305440ab80289abb118c232841309153546209847d0881353e308861709fd353625680b31a8e13326a1c17f1a7f1b9c26640b3864a02cc0ba4d3d997a2f341d28cd6975b0e7c1db8bac9a47038c1fc42438b8608fe121830b047d34863438d178b660d5c33e4d1189561b0208dc41b023531a6197867098cf151c32b4c6587ba02a2631c521037d0a9e08e82a698c312cc3314c5f853e187a364c4b30d9131761ee80dd015131562c7858b09fd314e3dd8a7498a30c8c3058660987712ec19a868306a619c433d867d0b1a30ea5ecc33517b131260608c488483080407485c306ae0902627c1b10545312605f8028988b06c40f9494b8a3e252a34cc69907d11c4e2a386548dd71c4c3754bd989762f6261dc541027130de13c8417023530b635187588f531abc3d44bd98d1a2f620e0c21d0a420702615c329096e15ec3314c1f83620a925ffc41308bd0a9e2fe82a697b316443384b9b861e087a5c8c30b043d2c7e25786030cc129d6301838a8eaf1d5c213442b8856128a536c3eb0c521b8234cc6990f71253e3db862907d901a610e82050b29019e28e861f09e6165202dc05b00ce01ac0348b9080cf016c5d180671725016e02d805d00be30b203ec05d075e14ec03e8da50391251628987929287077c3c947318a2e1cc249ec049026d20260388d108f7b14ec0cd47b38f2603f4378476d806203f437887ac8e6314f43b64425884a1cc23d8c28703551e8e02787a28be70c542f9827c8f5b14243c945278a4e014c1c7414d8a5e0ec4018850902991eae2bb82088f17142429585cd0f161e4a3d3c0fd000105360a6807a8deb1bd40d747a5853604ba173c53505cd1e8e0f6851b053607023d0c2890a2206ba3cfc533005a03fc6d346f58dea04a23cdc6451b691e666d280788f2f175c1d4854c8d7f137c35f80bc8e33018c38c4793806e08346cb45f580ce0ac42fa4719813e03d438c478d8a3606fa3c5cd590f0e15323c1c41309451a9601f85130f060a1c39a86a5035d1e0e210860c8e6f175c39b854c8f03073c04847158a7a1c523bec5131b2e350c306477b848a24323a8c04501211bd66a686f483bb14c40ee819a8e1714ec03582330db110ce3858700813310cc04c438180d20e02056c09f07c602b23a7c34706d110e601c83e3087116e626685030ee910e620787510e9e352c6cc85b880cb019421c823512851dc613982a284f709ec6de476f8bba0fe23b6c5df0ac51dae25083f48ed308d42d247678bae1cdc3834765947611b4517476182ee1d5626381908ea714f428a85db0ac5154e2a9840e8e970d4c18a4749898e063a3a2c06f01211d0e36884da8e83147c1c7473d8a921b6a39dc46d12391cde3c280d79b320e42056c0d7015a0dea399c12b02351c0601c87008e63143c306472f86a2060a396c23103351ca62da83f88e3b09cc152471984621b9238ac5df0ac11b5e36b8c4903ae30d2388c4dd1b35154e2ba872e8aa3154c26e85508e1f2c7425145b98b72366a385cd3f0e0f141c2a64705872239741cb470187c6364237dc0650dd91b6636c83908df312741fa46ed872214ec11886d88dcb035c6ed819a8db31cfc0e5819a8daf079c0e98c3a8da71b4c62b839f18a51b4e1d983a7189d002e6a6800a8da312641fa41d983b2253a09ac53102691b3e0388d608d9b0dcc6f846cb80d63792103c06b040d06660cc86d28d9319646c046c79afa35ea332c5190f4905ce0b3817282f305a40bc417f82d205fa1ccc6590cc906ae0cc81aa835f06640d7417582ce05d20b8c16702e10dee1b5837a82fb05a40be417b82d205ea0e4c36d0731066e0cd81c8838f066c0e346c58cb2348a360c6591a79198632c86608cc7196433141db8772076a35ec7290dd91a8e39486e48a531df4294469d8efa1dea34cc77d0e9511be38e846e8d2f1c7435e46458ee21cf2321c7710d8918a63cf87488bdf1e7c3a145ed8f4e1d022e3c7a70e1d140e3d9850285ff1ecc17f45a78f661d122b7c7bd0add15263de85488b0f1ef438845758f461d4a26fc7ab09bd15be3c6856e89c31e0c27044958ede12522a5c76b092915263b384948a531db424a45038ed2125217fc71905fd09c6385827080171a7400544df8d2e002a237c6a3001510e60328e54879301bc737439780d638ca1c9c3af1c9906b628681ac872301ac6db438d86e60e3208dc16d023508260d18208838706840e141c1834207020dfc1a1037d0e3e1b9839284fb069413e418382d6060a1c5c3291a2d) (ReplayFast.packedGroup 6 0x14c03b81db95a60ea4568407780ee014a0e4c0d9077a224a06ccad3076a2b3a03bc3c307622d4a029c0d903d236ac0298af30bae076a029c0d91b5607a403b854302da05bc016829f1ad2014c1e985d716ca2d4c5a28b6d0a5e017c28384d900f61ad43598d4b1b3218340e4841d0896120a14fc0d91b560a7c0f484a10936127c387876d029b0174596414b9686053458d4053805a36ac0f4816d02de35a40298d851685014e016805316a614bc02f814a80a7014c38041db82da05bc57881db0a5e017c6b48aef0066052e0a58706853f00b41c941db95d22bc40a6c05f0299036614f8adb0b9a03645678ac103b62b4a09ac06b0269019604f80f500c90a7e0048ae10bba03645678ac10a862b4c2eb83e307a62ac20edc70107c604042a9413783c61eb206ccac100120c4c0b6830702de35a410e8ac903c61e2c56d857101b2177457040d98a3e166203bc009062605b4183816f01b201dc5608acf0a3e35a410e8ac903c61eb43c58d5915b61e1c2b881370c8e2b745708667039b17742cb413782de05b46b48ac903c6298a03bc1e9026e01dc57781cd0aa2175c5a241cd83d22c2a03bc1e900120c4c0b6830702de35a410e81cd03b61e24184807683b715442eb8af2839b147c0e6816f02da35a40f487a706121e242a885d7000507360f487ad0eda1e2c6ac805f0f0e15442e285990ae22d6a09bc1e908ce0024189816d060e05bc32686470c8204dc6b4821d039a2bf4593876d00ba2cda0e6c16f02da35a40f481cd1602143459441cd82de05b46b481e90cce13942e285dd039a01dc29584a10936127c18487890a9a142457480030f3e1c3a0e6c1e915f6143459241378936127c59d8b4d16a207345a740d988ce00241bc80d90c9a191c32081db03d204da0edc49b093e2b3456e8ae115be073628e842d0be2199c62f8440826f002406c864d0066073409b872b1a961c9c3c381db0e0e0a7c72c8b2c853f01740cd825500f5076e29781da839b00cc32086470a0e1ad46a5860d083a11ac0e6852f0e69073601985070d6a352c306841d0d66366439a81c980be072206cc0d903d20a7c35a83091a961e242a881cd1b190a7e06c81e90542141c09b8d4b0f0e36346e881db8a622cb209bc1e90066141c0ed860d1bfe107409b8aed0e022cfa09bc7a715ca398457e40d985422b0456680d903ae2b2a06cc0d90a622b2a06cc0390a0e05b42a780d90f0e2b146a58d590c1a37fc4a2841d15ba2b2414f804f026d0a86283816d03ce1e6c2a780d90f0e1e246a58d59061201dc5608ac5007225143068dff159210741508adc8f37079c3cd86b50f0e01dc531c5511363175c569479b8a5e079c6a581cd0aa21e241848ad100ef00043d38076839b14c4296852b0a0e17142eb8ad3006638b4306841d16d614743cd8b7f039a2e0a3cdc42d16711cd65af8b61085a2d720dbc10901e106ae26c83670321014e39a86970f4d002600481b703562b6402283070626088c0298b4b15f21e6c5b483e3136506ae00483070626088c0db805315f200ac0d5439383d236120d5cb4b136206ac1c949b183aa2cca1c9c3930d6636645ac839116650e4e07e807b00be2d620d5c3b716d1014e57c802b00a6011c3cd8b2315b2078407e81ab072600ac6d78b588727078435a8d591b2e14042888b7b13622dc41c98b58936310d41bf4393875e26c20d5c04715b203f40298b2303c200ac1c3838514c61ad43598d591b32365c0d587ad0a2209fc5ba8b7b078e2d645b883930c4617c45be4a63873a0002004c1b7060e0c4c111800915060c1c1898223036e00245478a629a87027c07a80bc951f08441838313044635ec5694a8d8bbe2b82541ca63008e08446d64a639582011c022879b1b5900260048af1001206dc015807715e60eac49bc937149b075457549379b4e14ec575407782062bca004c0771b6e01dc00481b7060e0c4c1118b53042201cc5268a8b126e0f4a526c3c316ad24de0298b1d16ae0784286c7ad0dee0c243d34077801203f41088073111206dc1838313044605ac03b8a4d14c624dc08680cd0a1a17541d58a91151617ac1e9838507aa13645468467151e12c42618d43068a16cc541450d80be01cc0b6816f16ce174c0f4814d0762000c5458d6907a501de02f80fd07ca36245b380530ba607a40a68002801303f40db802b1b5214340f087930dee0c246d781e10a1a1e4c37b83090de61b0c07e8211005601dc00480bd1b6f0f945a94daf80be01da6d4c88904220c1c189822302da05bc6d48d691b5b36244d94da984220c1c18982231b52000c2ea8a910bbe2ca26d5c10301fa2bca6d4c3e5000536962618d429af70f944d9414b829601ea585c14b0f4d224e1e18b44824f049c0cd41b7836e222625083f28f371e6c6bd8af88f3708341088b2289e313c411a8231166913c6250849b093e2c0c1198b0a836f1dac3cd83070626088c0db81cf09e22bac0e881d715d21e3457b44f182da05bc10888931b120f946b48b2f03a2000a0dbc16d02de06dc10888931b120f941b98d69165e2d4c01480030a7601ac27581ad09121bbc1ce8dc6836f05b40b7816b15e617544448ae9041e224c6c48373005213ec27584f109ee221444d84890b6a06dc04780f091132bc4579816d02de05ac0d08d6900522bbc6c4839f1112239c46985b50abe)))) (q (q (ReplayFast.packedGroup 6 0x2b2c568805300ae127c1358adb0bb6076c56a845f089e038c4a841db826e01dc1ce81da84d708cc23b82e683b72b4c09b804f03962b0c0388ac715962b44560805300ae1b2c3858adf15b614fc2ed866508722b3a09bc04f03962b0c5688acb0a7601c45638ac100a6006c56b81d7026e08cc56d8ad30bae0ea4365843315be2b3c2a081db0ae21b3456e85050e6d076e5688ad715a60ea42eb8acb03ae2b04189830702d6088c56c821107ca29a45458a9103f20f540d585ea826f2b0c5658ad703ae2b4429d807100ae006c0cd86fd0dfe1c9c6a587090f0a0a7c56c850d03f204dc070826b03b62b4c0eb853b0f2e1c2c380850515b62b3c56e85710a821b32135cac715962b441868311093e2b7c166846508a20ad454941378a1a2b2c0eb805715a214ec0cd86ff0e120a7c56c86fd1ab204dc5648521001a05ac135820b0532070a135cacb03ae015c568853b03361bfc384826a8a1b2b2c0eb805715a214ec0cd86ff0e120a7c56c800d00f209ae4d8826a8017002c09444898f1a3604533429f8422174c13541cb819a1daa03cc20b00f106de0b5818e80f308346318ac880a7014c03c8dab158101f6227807c812b05b401782a10f4a2b9203cc053020203f45694053809e01b40298ae302022c1a029c0f501f62bca027c04f06260c340b7816b0ed6014c11e81b680a71dac03c83070626025410e805302de05ac14f80f115e2072c2da8101127214342eb8b568397128424d849f15e20834387407989420fd40e583070626025410e8053009e002424488890a1a143c03c83a9073e2d2203ccd7d020201e42a78109128e24a405d89348a9f02340458927126202ec49640799afa04040b6816f00f200a2287cd7d020205b40b780470052143c03cc54f0aa2083403c808f0f9d1546080816f02d62c842eb810901e216d43f7454f82da05bc08487de8a1f0c1c188839d07520e9c4a58b2116de10d421b820d16f22c4c155828d1119143600483070626025410e8aa889132bac57481d102da05bc2868aef0a3e011c2448029073a13dc385859915f61774580450d8a760e7c3858afb15521d9c57b41cb8ed613d41838313012a087400484e90b32013c18681cb081f16d411e41cb82de05ac0db409589420fd4029816f02da35a40d0804f008a00a404a8009081e2bbc575839f021214ec035816f008a05ac07882291b6a1cfc0e587810335103e0b7816d034201140148d69094205ac080840f021203c41f985b50fe6175c5a481ef0ea5103e08083e302121f9a04ac04f15e22d0c08083e30fce04245968313061a08ec5828231115d014e5a98b2f15e6013c250816f02d601ac29d805301e603d458380f107e617042da8229012a000c0e8819b0dfa1c0c6ac86450f5a1e4c1c88b670a020e742b040958a7601ac0b6816f1ad201145a2878103361c0c3228391073a0e8c04a81ef16cd014e029829f809e0486250810907e901e60b6816f110a221c0144053965e013c0b6816f02d6014c078822900f206846b48045168a00a43c0853b00d6066c3e6870303de19145b383a3072101e629d806b15e6013c189816d060e05bc10e8003041a07443e787d1033600a437e80471ab225145a24053965e2bcc027831302da0c1c186816f04762c1c11887d50fa600a4022821d00060834499404f80f22b4c5a981211b5612841f9804f01022cba027c053009e0024057c39d00ed01e60048053009e1454250831302da0c1c0b780af00f236ac09083f30bb62aa410e8d69053e103c1f18b4301022caa207c93715e104860b6816f054235a41c94079815e014c027800909420c4c0b6830702de2b041f18acf1ad2087403c40af8012014c027851502da05bc0578ac115a204845648d69159e00e41cf88890ae2176c2ca8ae10cce2b742878d9b0e560dee6cc83911595048625083f3060e0c4c0d3821d0012014c554804e80ef145403b40af8012014c0278515015e0e741d5812116b601de2ed8076824312842d083f2815f36ac029804f015e2bc4526805f02da05bc0908ae91ad20e4c577807b0d6a352c7258d9a8243017c0048313060e069c018821d00f61adc2ba840f15522bea057c0af02420c1c18981a7043a26ca090c02d1b56128424d849f06f61c3c02f879902410dee0168dab0012014c027816d02de35a42868b430a9e073c0f68b2d167a017403d86b50d66352c3938d9b06f601fc287841d0e69153e4cd81d5165914360168dab00a6013c004805f0a1a1cfc34b807b0a57073c250875307e514366d5805f02de05b46b4802d0a1a0e446da87111655143602f8e44881f173c20741218942126c24f81210e1d02be0048053015e013a090c391163102be10584a100f32aa41f9404f82da05bc57b8ad716ce2d5c0168dab07560db402f852b00f2083459081a11ad20f4c5a48a5511a2234c0578029009e2c4c7248d4b0d3604841bd407995ee2b5c5b38b571b5614ac02f83ab005a05b40b7850d164206846b483d31692295454588d30052013c0dc8b131546049403c8db106f5143602f83ab005a1432295c05f075600b40b6816f07c62d246b48b210a1b078472587b289071784570442d80f62504173406595d62cd4596806516050e4e016803315dd02f66c780bc854300c40168ae8853f0e7414f83a500ee2d5a14fc39d169201de29e856080a7) (q (ReplayFast.packedGroup 6 0x1462418439012500be032800100a200bc0048079021e0364567850715a214bc0ed8ad30f2e0dec3c2402f805e000456b806580a212840e58e6b009d015e035807280a300040288acb005e2b4403c839d03b60f4c02686fb1b7e041c561405180a2076c0278085010e04da028c041021636fa017c009094200bc2ed83f2805f000403b83cd078e2b3c568839d001214540ed8acb005e15c429e876b00a2158c0f68ac901ae1bbc71d803080a314f4004857100020f341e38acf00f20e740ed816f00ae014410d804b00bb041c061405780f214542b181f3043612242cb4051959a2b2401f851302da0c1c18882a515ba1e8437b8d630c1a109420e893d158900c601f85131b2d00be5688ad315b62b3c565839f0e15000600484a10062000405783f2800301740ed8001009e014c02b801b003a0024018851515e200b403d86b30e4e2cb41738b5b0ae2176c29e8595026a13fa000c09500ba0e4c15085270062017404a802d005e2b941c9805115ea017c0ed805305421e8c57680010d66366429b8aff0d721d8c393804f083a10f457e864b08f2113c5738b0100e219d4032405d80ba01f204ac05d012a01f66df84a100f9025600480310a2a013c00e801b012a15c429e84ff01aa04d62b8830709360a6206ac0090062025428a85710bb6165204ac1db012901de00480771111019603284f10f79025602980811b4e14cc59a407d820e0fd202ec0090062222429e805c80e714ec36c405d8026005428a8307093615c42ed84ff05321652019c911024a241a018c073001201f4018839d021e0724018807d00120e740878b49076e2d9a018c1db01aa2cc45ab8031029614ec04a403181aa2cc402e807d00622d24019807303b600240a5813500f62c8435a8521037e086c0e18d4b03f20a6c14e8b13084a2de209ac0311692076c0b7814b026a0e420a5c10316cd00c60ed800902de147c026810f071e03246df820b04362c84598803101e601cc02e807b0d6a35646cb851116f210d41ea40d580fa01cc004888901aa00ac0198031005e05bc064821b16362c3428f810f071e10dc1ea40d582de03540a5814d81e603120a5c14b03562d4a0a5c0d503b6040c0d7810303b60024250849b093e05bc6ac80c90416086c0cc81ab0e1d035600485710296012c03981db0942126c24f820b029a35640cc870f0356040c06a414d829a1ad439c807b02060e6c5a9414b8096012402681db018e03cc0a581af8d6a01ec0a6c05f0299052e0ed80091ab20764587814b1636171428481af0b320a3428e8b4c83b335646a581db0012141c306841d03562c4458e8425035e2d7413f851d0002188c2cc83090be217143c48b5f0a5a1c1a0d5c1db1b0904d610580c8812b00ac6d3407d83b60254286807d15d62cb459a879f165d01f60ed804f0ed60254286838100e2015c029853100fa0e4c016802f15e22b9c2878afb15ca04d40ec850515da0ab457e407d809e015c02981db00f61acc39381dd0466013c02b81db0a62014c1868071162e01f40ec8b41035619f21c0c04f00ae014c57b8b3116ee00b4216409580a6143404a8b5715ee2cc414fc02d010102563b5850d009e01c402b800d00a6076c04a87030612191403d8393005a00bc5788ae715ca0a7c297838115e902560ed876b012a14340048571009e01c400d801d00a60c1c24d852b0a5e369c1c9802d0a3e143c2a0867502721652295c1db0ed6013c0388b2d162a37a45af867516c1143e57b8ae715d62bfc1d886ca812b00242ee804f0ed601c402b800d00a62d84287802d15ee2b9c57583b10a5e076404a8aec8a1f014c00485dd16c214ac287808116610a6614c830d0622127c2fd86670cf514ae29783b100a6076c6d3450d8a1a0ec4287c3ab16cd14365ab83c316a511de6a9866283b7002429581db0a5611dc0e7807915ae06fc0f18ac8837f012c0df44898cce2b820dfc521043606fa23bc47709070034020804e88ef10e40e780910216013a21cc4a1039701b41fa400980122da207fc511051a1bd202cc313060e05bc06280c70096087a004c05900122be407f8313060e087c08580c680b32b6421c8b5901fe2c8c0f081cb161201643768b32835705ac0d543918a2600fc3788d96839703fc0048af906260c1c10f8107018d03fe25083f500122be402581071b7d00260e58b3300122b640ea80fe8397002421c8ad881ff002456c805d005a03fc1c8807a8013072c58480ab00110e463598d9907222d6221cc3ab16b108de11b85350dc90026036800880fb2d6c58b8b3500fa2dca219c4b70652198a15acd0b06b90a7e0b68e1083b707540f48b30826f014c4854079809e003409b8307062601e4111805700a62b64560821103b62a345608ad904222b4c2ea83e51521076e5658313061a2b6c11e82330b9612240e7826a80f301e40ed8adb0b9e2b4a0edc13703b6073c3a941db8ae204dc29e80790b8a145402781cb158601c45638acb15a2006c00e8313060e126c0ed875303da08742cb8561073a1b2c56f82998cea04e20edc071158e2b2c5688acd056202bc3824079826e013c0e58ac315a22b2c0388ac7158200341868311093e14ac14c820d00f22b240f68acd058a0ac414f85db03b62b5422f844f155d0a7e5658313061a2b6c11e823309062a5a14cc137009e072c5618071158e) (ReplayFast.packedGroup 6 0x8e619486ea814b08e405241239a6228da08fc11f024611ba3cdca3705aa27ca3ccc68901b116ce34485b28f2f146c11047918d461eec698478d864212c409281728f170cec1ae4787865212dc36e8d0d0f0d1e2639b8d3707250e6e1a1839a8f0f021c3ce86628dd71b746868d1d05160e2a15bc145098a0adc375817c8f030d241b4477d9a820a42308c4b706521844043404b8042004c062404980960124151476d8d0216ca3b1c6850b3d19061998619097a19ca2a9c553140513b627984ed0c750b1e33a82c68b770f6c3c1443d8b7610f22dac155029e00a202cc0590e72190202cc0590b6a0164079818f0e7f03bc11f473984c228d2052c0a50f551cb62af85e88e57106c251470991c2238c01443c784e60f1a382c3690696063a0aec07102b91ae668d838a80b30164332c9cf048e26e2320c059137115be1a6860c872315bc1c846118d461cb22d7c34d0d1218322acc53d0e111046696835c829718ac20884c5029515562db8762891305540a7848880b30164359454f8242032c2a0864080b3153c198805905de06c42aa834904020da4695821f0cce0aa4017823a8aab153c198805905de06c42aa8a3504aa273a2aac68f0b222e441b4405980b203cc0c783490ab101664d080590e710a4e3a286b9012101d619882930e55016602c854f066203cc34785910ebe19b43328611053a068c10282211b86010400a84ff0b5e1a3c39f855500ea1c12332c3310cca19b202cc54f06621db41a4868506d1014e00080530af60162098c015004e04c23b6c9a10a9e0cc436c834b06d21a3c39c47678cfa19ec2db84388ec716f46a7475f8662185c2c9866c8e7f1a3c2c885e282e302d40b84739849a099c54f4737865201ca0f4c1e503d2075463946f3865234722a7c6f30a9e0d2c36c452f98aa14bc27f473587462ef22a7c54f0b8615a2376c2730589156610086ec8a9f153c2ac8a02890701bc241452b865214aa397c40707d91c165d581d1173d15662ac82ef0e0901ee19484b700f51cb63dd83988e57085418a471180820242387c0ed03051b66079818e8b9f177c1fc4559947203cc382818f0b9e156452945cf83620cc419485cf06120a8c2fe811d071634dc68e45cf896e0ca418780d51a5615ec2e745598e0a06c40f986d903ea156424180f30126157c37ac255146915660b581b103e61b640fa833101e601bc0c080930aba157c2ac8d350e1e0c2415185511b0e184c37a470f81aa15ae2b583f48e1703e45d747098a7e19fa383cd8b0142088a382c9cf049a268236cc1b10662010c02086d88cf3158c353853f0cf11c0e08e82a28e030ca468e86a318a51bee00780f08deb187427f843b1a511bce2a78a028de3010410e46ed81de08ea372c0711b1502be0dd80ae8a9f0d6c372854e8cb7080432d46e581e61b3410081930cb70d5432d46d99a560c3c15146cd84a2273a35cc06d03051a5e1a986370d2d1ade25983e50cc51ad637c845e8d6703cc0ca452b9a3a0e2c08e852a80eb01d4507411784ea045c151469b8c6e19fa34bc5b10cfd199614e821e8cb716d46ad464d83620882323c51108bd19161ed85b70af1190669481388c5f02ac0ba460d8b6219f22fdc31d00e5175e2d883f28bab03341fc45b38b66032a2e7c0ab00f514c62e185308aa3081418a40ed81da15422e0c1b103e916fe25b86628b570d140bf459982da09d468f4575896e0ca42b78172884b033c1a284248adf34dc1c54553946e0b644f9423d861e08f22a8c0eb0051153e1348a348a6f0c3c18282a484ef09dc2fd453186ae3552297c3db0af114b613a802880f30c9c25b8079072114ae2fe82aa887318d421c4511893a0fca287c1b103ed143613b83148a0f296c0398ab2844b089415545058f221bca278c3151a6a081427f44a186ea0fca23cc33108f1127e0dd8220891334a46dd4163803e058a241c06d00a111e610f844f85260c52226c3590cfd10f62df84fe887318bc27f4437867634ba21ac6af06b910b61c5811d0bfa1112212c4c502fd0f1e1a8831487370514262817c872715fc6304391896e02ca1c7c6c5096e34dc0594225861e08921c0c5ab0b5e13fa0fdc1b103f50dee100821e846f018c11b4311863e35aa09bc4c1026d0c261988c1e807700ec3d842ad80e224ba153c03f0ef90a86031872c8537196c2b74271833e09c20ecc32503b1021e1948086853312bc628421b807a10920eec34d1af2113433d41db8952100c26741d9896a35ca0e5c4b506ba34b46b9410f85ca043c10e41c9865212dc36e8d0d02e60a9c1c54073896a01ca0e1c6891af106fe07383f8835f1a542cf41ab898212b4266419982b21cba0a5c75f02f9002e04f8035001504de2348d24826b0d3c11d412186b219ea06cc5b10195035618783030362087a057c33117360a9204ac31f163d021e25b817480fb1814147407b82ea01e635187bb0cc501de358817e80e702d40ba405186b2060a017c1071bd500063b5800100a201cc568802f15aa01c45638acb03b62b4c1d3870b0d962b6c56f867515c101ce017800100a22b5403c81db02d601cc050822915a62b2c56883a700ad01ce0008051020e01e2028c12100a101960328b5516a60ecc5a1406580ca2d1c1d38b4480cb0e841cf8b6480a3120c0288dbf009d0146028848303b6021c4858dbf00a5))) (q (ReplayFast.packedGroup 6 0x5ec1ba83f5080a100c27e8027002a008c3e280e70e722622216c6dd1a1a10b43794a5387c60f8403d43c186e60ddc25c83c10882107e2fe811d0ae90f061b9837714a50ebe20f84210ae90ace1b983c1075e32ba0e3c2b30466071a2a6c39d0a2a159a284c5090a99198e19385810956198a541c21104d529a60ef8ca694cf083c0ef8d9694c70ca4697843294b7101455c479588fa149a2e4c5c91be51c462e483e5042237ca082c1050e2116963ca85a484370e8c10d426b8b9609aa156c45b0559296604789fa94af042436742a18a7607441508d130061250e201857f08ed1bfe29e81f68c870c9c2c0847689bb0b643c54037806e08346a186c30c86137437b89428d870a846a186c30dfd295652a8a588ed30a1c1448c28813b08d40e98535033602743b44a5594aa0e9c52b4a59997233841d98a57998e0e8466e4a55999e0e7c67a428d851a3082529c4b9087d253608e8444893b127424c843e9293294c4a483fd1299294e2058405156129365268d02949f28744dd80bb12d9251e204840d128d2936680841f19a1292e197866c945312e423d8d0e844b0cc40d88224941f1bcc71a817c93631c6c3924999895a241a4a8c68506f9252e260846d09990c1e190817282e312d40b840f7862600042bd8307044502b607b80ac88ef12ac23b4411863a10424a0c1e303a2321a057c517015d004623a801091a704b44694411882205d249ec10707f10e3629f838c927334dc36446e38dba021c055833104460c3c0e445ab8392021c18786e2819f033c2d5493781f203d407d8b88926b040c0808b8492671b9c267452f89fe081429748d391a6111a498c49d0932110a48bc3dd07e91cce0e881e1174914460d08510882f1ccc48b4275882e09d202ac51f00a90f1e0b583c683970c940e54523863a05d2288c1a3043d0e36288846486ff0b941bf838d0a460aa2497c3670fa924b625684a9094e295a494c3331a9e19ca0f4c1e91252075c0f38ba0925307a45d381d31761249e1a28884822f0cc408b48e1834207ca469c2e505511cce23a892284eb09d4399473b895612b452540f1895612b42548a58801b003c00680f088631cec491442b886210aa278c33109e1234635d84268fbf16c43ef83f891271b740ec40099b1200223efc7df01ce131c344819091130c7418d831f149d1b9e373817c910b130c69f817c889f2214236847114450a5e14b844e8e9709cc3a54887933211d44d24885946211a451446ed80e21bb23efc6890fab131c0ca452d9a6a14b418a47d3931611c44c147d18496269a3dec095063e34ba3d9c24512ed1e9e1a28da48f4b12ac25484a7156d1ce62d8806d094200a238dc69d09191bee24c83f28deb094412e89a88dbf102c2028a0a8d6713042294163802e058a08bc1b1022d1a6e27c84ef0c751a3e4d789c5048e2452332c4bd1aee19ac3388d83060216f433e401f82d6007c0c1454f8cca153c51a81230d360d24347454f8a9e268234dc24f139d1a3e0748da28ccb28d42a789a104b626e22a7c59f0cca0d341678369065a153c51a46658cca27822dfc3290dba343404385bf01561e9a332c123030a0d3433d8d790b7a16dc2cf86650d1e0cbc4b589f304de21044228a37027212f41488a248d1f28e451a868f065a153a347ca35139e261c4b5862713e61a3c13782b7108221145168a370c5a1e4438d84ff0f4a07f40da87388d1f09244dc4665869a28d41768601065e0cb451c8841108a28dc4dc86650ecd0a4630482908ccb18142c08cad0a3a32aa2a7c9b90492273a091c123123d0b0630289e0854f0e8c153415d80da1bec049401f803e0c5200cc01902b9046628a81f4803f0b0408c4019803e00640784119823217dc13e42b786860ada091ca3504ce048a283c31f0cc511be29081f485230c8434d878c83bb16342c9843883870d640b58d350a9e19c2091c6b30db2199429880f3031e048c33289a112d601644f08685065a0d341b482cf0c021a3c25e805901e60c84283846f0dbe171c0e186f515422a5454d826f0521070e1908685065a0d341b482cf0c021a3c25e81210b22070c33682030bfa17c40ee8623034e156c110879d03ed1a3e196834d02d634d43428c690a9f16342a7412393421994347896b02461b623d3c57b04410776147826f13e5070e0e185a90d1204842d6832d069a05ac69a83150fa21e9c2c781dc8247016409189e08f37047422341238f7a048c51c41dd824217dc0ee4123939e0cb41a6816b0f36048c0fe871b8cb20c840b389f3068209bc38d87b282470c8451b8605024634ec69c47bd81561ef43d247d19a6a0c5410f87a70bee06d427f47cd89fe10e42de867e8f130ca43c447bd8d461ece3dd8123824628e22fcc5f9083609f23d8c2d10f151eb6137828e8f57305c07c8bce8f4f13e4013827c8f4b021c51c450786421e3428347a38f1a34dc14c4435847210d23cfc1a103e91df61a582f306d11a6e092877c8d1f199434d89cf065a180434786f48d3701644f0869b12d51e7602080c48d3728e41908a371a621ee4269869a8e7302ac10e4665937203cc0c786651aca1ce234dc0731435181e1a9869a8c030d1c176836889c3180430384e08523182414846eb8d020362237c12514490b1e342832f06d108fe09a823f061e0b1a11ec17b02760b246e686750479) (q (ReplayFast.packedGroup 6 0x14d404f85c50bc233642b68a670b4a1bba04fc373195e0ee466b809d873a017e27784e90ac101761b98caf0772335c2338a55073a13a438a403b801200dc1b9846714aa073c1ce84e9074e0e841d68cbd03e207bc64b800318ee01ac01d8715198100ee32e84f509d20dcc17386fd1ab201742198cbf0f72178426985970de6082c01d405d85ce1bf46ac801506e6008c10781ad04d605345f1403785660dcc43c40278776073c004839d0cba13bc274805f04720edc529839f076a173c01b8bc91782158438a85c50bc22f145e1850b004e2e6401f820f1b2e14146f940278a1615b41db83b5073e2f040e7802703da2e8c5d6853500722e2c02e878f0e4e17d40e38b93055a2f1a02ec01500461c442e48b870416017201cc063013900de1da839f039e0e7427a84e9003a1adc73580f3021200dc0f78c0d17da33a4640809f046e00e467280bd041608440e68ce2817b1b0c29c867519cd00de1cf83b5017a00dc641887b190102f662c887b18b500de1ce86b7021203cc00e8e6b076a0e7c0e7803f0a2600dc31e81f1181a2fb404f820d017a1e4a31ecca110f6328a01bc39d0d6e042400e8e6b039e0b3c0fa887b181e00dc5f745cf80be002411c83b5073e294c1db83bb039e0e7400e801506e62efc66f81f103de327c3698c7f01260f0e085810917d600dc605423980be08e442243bd877a1cd211cc48d0eea1fa4419405f8776073c004839d09de13a41b983c3195e331c11c86b7176a017c1d88cbd0ac21c542f08cc1197e173c24687750dba021c07e863c8b9f197427484f906e61fb43e588fb00b2181430f8cc284730dcc1e18cc7195e00241ce84ef09d2007411c8e6b020e2ed41d885cf197908e607983730786331c65783bb039e00241ce84ef09d22f8c11c8bb500be0ec465e85610e2a17846608cbf0c7b2a0c63b423986e60f0c66381090c7a1dbc1b983c317c60eec65f8211108a12343ba880f044219340f588190472325a31ec3c3108a18f442643c380120e741b98719117a32cc1e188dd176522f61b98719117a32e22e7c5cf0ac11c661dd81cf00120e7400e8373075623a45dd86b71cd604245f48c7b181214ec38c48e980120ea41d5839d06e622f45dc88dd8d6e04241ba83f4917b00241ce84e90e2a128245dc74301d2033443b87a7115d21ee274839d09de1584429c6b70212173a1ddc009073a007400a809700120eec429487990f22ecc1d38bb490f30ecc1d08bbc90a70e7427784e906e621e45da8bbd0746214a43cc39d09de13a443c839f076a15945e04879873a13bc274837317660ea42b28bb8877700241ce84ef09d20dcc42288790eea0acc24683b707560f0c2b28cb285670eec1594879906600241ce84ef09d20dcc21687e9195e0ec4429c5651a7920e61398331189d1fae49c81d88e73192c39b46b7803a0054049463d8e7220ca1d7c4b70d3210ca004c6b7108a00241d783c189b213545b68d28875f002441c87eb07820ebc31e4839878218f40048853075f0ebc41c485389ae33d23f5cb651a510f0641587eb09020f023f5c8450d6f20cc31e86b70eea1fa636e8d0d010e0f9c21946b7801220ac27784e906e6123423386e30d6e0f4447b83ce8dc70dd42eb46b7909a1e243e2464b816a29b231ec0090d6e12dc422863d010e1b8436e86290eea133c24883eb106518f631e88e90c7a00241b98cc70d6e211439c87df11fd18f60048373198e1adc422882b06ea20cc05a80bb0e7218f41c587b90d3a123423383d1079e0fd41f981090bbe1fca31ec0090d6e21144198739094200241b98cc7105613bc274863d08ce192c1e883cf192e177c0f885628c7b18140048373198e1adc422848d0eea1b8c33a85df198a18f465e46e39a1a10cc2bd865d0d2a227445e83670dc51ce619484b712860e4c2bf84910d311ade1b98cc7168a13f20bdc8fb096e197427484f906e61fb43e580590f461b0430f88ef0f721114269811d0de50026415817b106610b439c883900121adc24088448e870dd443d473980121adc39c865d09d213e420e861d10a61dd400483730c06334c26c87428e7311fc42246b78012119c25b865d09d20dd427c8833080610142168775099a1ce4261847d0c3a1adc3f588790fd221ee07383f48fd70dcc3018cd30fbe21323a1c00908ce12dc42287398fd613320bdca53106500260bd837307a21ce400481090e850026004868702f51ce627c865d09d20f0430e837310f61ce43fb87e70c06294c6698b4d09f91ce61e0887b002a008c06283290e7223a458f87b909a60404043473986e61ce243dc015004603141b987e911ba1ce605a8a5315de1ce20bdc17b108900260bd88450cba13d42748595109a0ca400486a30f760e4c4194009810e02ac4198a5300111f2e3f68059117500261b980090e720f9427e8cd08e730dcc5f484fd89ae34a20bdc4fd02f61dd4216883289fb0dcc1e887cb09fa009c00a837500461ce41fa47cb8fd6130c1b983cf07a213bc274887b0f9623de04785628f9735b41ba87cb03020fd243dc40d10991fae26084c306ea21ec1f983f50b62039c47b840d0fd505ee0bd84b7099a20fe429846d107d1ade1ba88e90806175c47f417b896e13340bd883908e2214a216c3290dba343435b808682f70dcc21686e906e60f44419837506ee117c1fa813b019a) (ReplayFast.packedGroup 6 0x1042277c659095e140a274c1390cf5135e26083c0899718cc31681e2894302ac695443d8986033a21cc68b069a19ea214c683066619ba1fbc4bb0cf604e433e42078962049410343e18b7a16dc0f14219842a086418a43c38a7e17dc0f141398a8219c42b881388783129c26643bf82fe002e379800b010d0eee26186e709950ee61ed85b707ed0ede3a5863a8013002440443b3801213c21d6c0090a5d0eae00489288753002429643a7801219920eec00903b90e8e00485b4874300243e6439f801210f21cbc0090aa90e06004838086f70024387437780121d9a076c00901d90dd6004843886e7002462a432580123582182c0091a9d0c0e0048c48858f002461d42b3801236ea135c0091b0508e600486c68273002409c41e3801213fa014c0090051077e084818102b905be0b781df150a15fc54341df8b0a1604552416f954e2a242c18aac809300241a7820104e6001c2cc816f01ee012401486ed0475071e1878305054505360a681c717e20f845f241c787ca0f9c65d414d99da2fdc1f18cca81930c7426e409f869a0b1a03fc6851af1017e36b81df03c60744639405d81d20fe2004c009094100fe3998002807703240274027986a07545cb40098dc60022011c32b038d00761078bdc801300fc0048027108a007403f837507ea041c0278d2908ce017402f4015820e013a004c0090e86170c00a88450012213401384670b4213bc274837507ea0334011856102120acc43188ab10e612b43d34023908a008c233848d06ea0fd401d8109074500ee3bc86ab0ee6342406684ef09d20dcc2a185630bb200ec43b82390d0a041c0a6403b869a130c0bf834506860e8445382ed058d008e1ba83f5019a2114233848d0ee634241cb84c302fe0cfc1cf40158012009c00e837500760fd2004c027078206543e2884d0b86027c0048015004609ac45a8685018a22bc05a8bf484d70954426409f90c209543e4403f804e00fc26a826a807f0dd41fa801d06f600ee08384d5009e34a2018c325042205d2013c03f074e1d0c0188373004e0f4446b87e304aa22aa013c03b108a0ddc01f837507ea060422f883f0e86007400a8373012602441e781cf03e2065401f837507ea06043a1803b108a00c418186750d0a0ea404f8009004d0ea66798cd5190a1b2c617403f807613bc2748373007e0f441e78563011e063a1d3c37501de0fd2181c37506ee0dec1a6812107ea0da40c0830308be0b1434d407f80fe1fcc20288e687470dcc1e943a1915e15fc45a407f880601fa1cfc34511510e5e440886f04a621c21bdc01d06ea008c6cf83f2813f027c43442e79292100c4a342b386e60acc69e83a3056f0ec45da42b386e632bc1de8cd6855b35fc1ae42a98fbe1832150c8930ee909ae0b58d28847f078c534423990b600244414229866a164433642078f1a30b421441ef8b220dea0e6cd1b1b21071e174874e835b16c42f3419b84de0b5431582b682f730fc0ea8b9c829b331c1f38bf4826309cc1748127868e0b1203fc40d0fcd017e25288e311761b4202ec4030dc6213201dc6e3024e017427a84e9003a005427c83730046017c1e8807f09b612ec25c8595018a024409881f103de1874110803b12061ff413088a280770aa401d405f80be0172093c05d09de13a41b985610ac6023c1e8409d89761a0c26d407f80ba13bc27483730d1613f42b0856302d60f44047818c80d7101c5f9405d86e60f3c01fc031105500ee01d8373149a31b46558769117100ee01d88e70b0a227201dc57f0b02225a01cc1e303a2323201bc3491b4500c601f8031073a13bc27480390ac200fc1ce8037007600c44298038807f00c401b839d003a00541d083b300ba025a01dc37314a900e61b9803919660efc6574039875a0e9c65e403186e6071c0e781cd006231e401d8a550b8a05342ef85e1024e00e4665403b839a0dcc04e814c80630dcc0e681c7006e05340f8807f03de05ec0e7839d09de0e7c01f8c8500d600c4676819b0a9a3454679803b19e1066e0e6839f006233b41b981ad029900c60e68037038e0dcc0a6839f190a14ec03581f100fe07bc0bd81cf006208e43778c110e4e066c1cb820704520abc52b8c2e80ff32641cf8ca4807315b401c4031841e00c201dc03b00fd08e610782a0807314cc01c41cd98fe0dcc658823918ae071c0e7803719aa0ed466f81f1193e073408583c307c62faa11cc3731962071c01b81ef19be0ed466a423786a608fa0e6c015073a00740498036838f00dc1ce801d002a025a0d6c5e114a905ee1b986d3000505360a68cbb074633aa0a6c3a9073e3322093ccef073e333205ec71b0f7100de01b8373017a2edc5df839f179502f61b980bd07560edc65840bd86e632ec1d28cd4813f10343a187c880cb130c1a18932804f240c20687fc80130024013809f06ea0ddc03283c109b213541cf8b61094501961b9806506e613f452a409f86ea0dcc1bb809f14aa135c03284a2813f0dcc26c84d516a234a201dcd130f4100e60358233024d009e004839d09de13a41b983bb004e00ec02e83b3077e32cc2b083730776009c01d800900ba0ecc01b83bf196631d40f88c9508ce29542e285df0bc232dc65a856d0072301c084817b08ea102c3fb405d806e0dcc2338a55195e0ee466b81f103de32740018c7d007e144c02e8cdb0466))))) (q (q (q (ReplayFast.packedGroup 6 0x82c00940d98fbe0362186c30d0cf90d3e1ad87d486931034321433786621d2a18dc279023503fe08880fe862f1b44367845e862712e42b2856309021a1c26d42bd82da0c0c07b423f847e000a156c34f1b450a9616e803681cb0d0c07242a3876a0ef2013c4b9004d0a1e3408498834b06941e1428380861d12131c32d0f0108ee28b82bc845b0c4c24441ef87020eb20e5c3530741070e28a846e815f145405741a3866a070a0d0c35306ed065e265867a80770cbc1a6803a82bf102c2068a788187104c025c47d08bd00ee34284e900fd00de15684cc80371a0c1fb40139016004c19685110af6000400d40258076306c1188c928037068c0d2834d0629004e009880b03460684012851104421ab418b83351046205405587ff018600dc128833d0096006c42b81670156068432c80870db61a8c3dd838b05060a2438b822b045a041c5fd404b8ffe1fe425b841105ba1fd201bc7ff116612dc04386a30f761b0445840258026202c41180251022094c42440259022164442b833d0ffe0c740b3857b034219642198a630f5e1ee416784d302be1bcc40a8281050e1c5c115822f1882177461e4021846608d46004013804a202c0d181a10026208c1968021006d004e012880b1046004c0d181a1065a00dc6e0821c804b202c12081a1004a0cd40f7804a804b09041ad80c303290086083821c8037004c00d80250042104409f84ad0e1105ee055813f896a104209ac32100e5018e23f84628097012c0d181a1026a018c19a821c826b068c0d0832f043a0072097c31d096a05ca061c12f026a030c152413590ae04fc3ff84eb0026009427d81cb10ae04bc0af87fe825f04fc3ff84eb0026009427d81350c3e04bc514817b10ad04d63ff813f059e0c7409a88571006213c19f8d910f7a052c39088350bfa065a09ac1870f8209744058331026908462fe82108397187c0978a2902f5065e36e823a82bf0cc4151413f90ae1ffc09f81e1027e21240c382690f8104fe012801b02be0c740cb884f0f7e20ec401833f098a098c0e58d910f7a0ad413f871f0e4204fc0a18d090dba0efa131c84f059e0b64207881c839712dc18e81cb0f76098c33041cb863a1abc6c8880282f705ec0e58574854b202c12b8806854706940d082a5041f107c15141e18d0e03620ebc31f086e19820e6c31f05ba073436041d19a8a252a0a5c6b906b904d60b581d681cb05140a5403183c204d401887c1030e2102018c031026a05ac072833303ad0396061801d05e20744107884f098e04d406182cf003a0654072831b06920cdc0738198869312b442e824510bd0cde4a5883a86371dfc357835d067a2042018c13502d60074018833703ad00c609a801d098e065407281d101860b3c17584ff11120d743908d0d0062217443586c910c900c6405835d0e421b740188a6310ad00c6256803085a711c41e0413583a2030c167880b10060cfc09a425988f613f211dc6f30423047451440e583460d54072420f86320c6c446420d87a207c41e741e183a2097440541d786b234d20e8c01d1045072e28988348187030c470879f003a209c047855f00c506a60d4835c81870074411884f0186202a0d4c7a90ca9030e470801300360e7404981090186207419d82d9026b1ffc0e5882e8187068c09a82451021018e031850b0f9e097c3f740638fb623341308890809f130c1938942803b0d3400e403b846a08cc60140278902136a00ec0130346006c0d28021003a0cbc01d8314803b007401381a3003606941b1804e803b009c031801d0656228427584fb0c3e0d24195888d10ba06841b28575195a31bc08e8768803b009c00e80638346006c0d2804f862a030c027401d86ca009c03180c30342084400e40c38026008408580c2804f06a41b1832b11c2009c40341a98352018c27581a309f606940d0831506d2360440382ef0c3e06845948b81041e0d220d4c1a3034a0d9418a836703423604470880682f7083445b8603117d018e0008d3504b2018a093c1d102f50396072823a815b30e40eb8c6a80c70cac009801b034207840e7836306ca017c40a852d024e04240858097073a0f341e584f7004a004c09785050342000c5fe8c1d186a2f5c6218c470462018c01a84210159049e0e7801303421f3c3a281a9024e1f641698c4c8a5b0cac0f08027902a0d8c01344f785be213a013c1a10a0a009c0e981e517290836302860b11e5078627b8807065613ac27d83650c3e1ffc42b820d03c22102106c18b0f8107860d0852d0f9e0784308820d18dd14b60478185104e213c131880308ea130c32f44f7834214b44034259800234d412c880709ee0684296c36303e513de07980130036024427b83630f3d13de19581a109ee0404001820d101513de0f881cf0026008407980c309ee13ac00d80250342024c097839d0abe0f341e5859717ce2f6c5ef8bf70d4a2f520f0c7f50ff218143eb41d183c207445d44513902a04943ff450b84ba09a444d45058352202a27fc33b067a2292093c1a5024d13f625c84da881f06941a982c48693227c44686051141098e42788150c0a215a0a3c637028d096612c81a304c6093413388911116226c1a4840e8933162433e8301061619c424c857889f318cc33b44f5836607ca07ec937126a2e3407e8bd0829711ac0a542b5856a05f2278c4b5016a) (q (ReplayFast.packedGroup 6 0xeb426d43e58cb221621d6c3ad0cb2101a1d6c80102ce0dbc1b883ef095a130c29487b907ca0eb42fe838b080f0b0c42c43e587de130c161811d080e21621d6c8010586132c40083ef095a130c1b7837102ce119c49883ad0eea14a43dc82c307ca10cc47581db0bae24021f2c80107de12b4261836f06e2059c24a86a302ea0eb43ba84cf07ca20c2161c2c309b212f401d882489b313a40bb809509b113a61f78801095a0db426d8b6307d50b0e0bb80950585136e23583ee89b31a140c8447388e60fba265c32910b112e60c287f0896316dc0cb44af897a095c335435b90020d6c46f44079002059c1b8836f080d129e4008371040d126619786850cdd0ad618e8145098a0ad213bc41904ed0a4613782d505210a1e2d48286892f0f6c2c68d068913007402844818826119223dc305030511de33a813888e711b441e446f82762ffa235c83708e22142229c5af109510a621488f908e223b2214c46d08d223d204ec25304be02721f0c78308fa0f82200c2a911850fde33d867f0b621a521f7c09510850e66201839887d70dc41b78169098616e21e5c48d0bda1dda1dfc31f09b9037e090845b19c1036e06f80db00510bee260836b06e2129c16983bf05ee1dd431f88d085ef0dc41b784cd05f61dcc17c82f70a91074625581d10d810bee1b8836f006e0bec17e85b88783025443e84030b5e21fa1dfc37106da1acc6a484d6862f1a0c2cf40cf86d60dbc05a84b507d5025604a831710490256418818b012a0fbc1e0409583160fdc418809510020efc06783cb047223621e5c4b506d60dbc05a83eb0e8e1d342f686a3026a0f2c11c890487970dac1b68545078a0f2c34588591aea205a1fbc18b106202541fb87c3080216bc46a43c1812a0f04214856f0fe110a6200856f11a90f0611c83c10ade24043f8886706d60dbc39c44078de612dc39e43ef8d2210a442c40cf862e02543f287c7019e0fdc1df87fa87830f0443684b511d5084668686dd0de608441c543cb88e620da1e1c4dd04be0d7416782dd04a6216440f880d102e204c19a8048862f20c4203884b062e0e0634385b10df6136a18bc80108d60c5c5ec84d907960254243880d096a0dac1b780bb03b21b8431483ef0af60e0218bc4d90796119c04a837106da20a441e885910020f0c32c84b302ce1f0c0c38805098a0c5c1d681650eba189c2294317867e0c5a1e1c40107850c5e40f84c5028a0c5a235c40710950f2e203884b08f620dc2338851079621643438d1717b2204c122880c886f23f447883cb12010e661b5836f0731101e04a882907fe20041b683bf10b21a0c66e43f787fe101c3f043bf86d60dbc1fb43bd86ae006a04ec8ad0482225204ac09d100a061c04a4399863e12cc1cc4095812a1f0a1c2c3851aa102561df80950976136c34683bc812b025442c441182b218dc23043e186d60db41ee8bff19620e1418243bf812a119c240880110a202741b88859106e20141ac801b0666205c103c609040d025604a848108ce0f8441b83cb10a10ef61df83e0873315fc34c8392812b20043e1809508220ef412c409587c21f0c04e880510a205ac41b80950c061e8c3dd8391102e2034357825101920e62208c80107c210dc4288411079620da21bc7c30972136c1dec8310d0e0ef4425442388be191c35a84190836177c1e78373070e03b21f0c8250312027440243bd86d60dbc20383f6819f08e43ee409d819e0ef404e43c386d60dbc2fd84b50c950e664098007103d0d6e0ec8898862f05a41b8836f092a1af40be4147863e3642067c3e110b2033c1ad8147106e0f0c01341478cb205a41b8836f095e051c2a487af012a21420a3c33f098a20f442887bd05b2207c0a386971026094c42540cf877a10dc412818b0f86200406784c5107a1a2c26d859f06fa125c18b40cf865212bc32c816906e20dbc27785490dd21b6c3d780cf0de602cc04388130846203405583990af634ca21bc837004e2094214c6930316200442584218f861e244184411907a11ac41b440f88320e82205c57f08650f861de836d07c233821fbc57f075d0f8634583c287970dac1b88603095e368404a43c3904a1a1c42583c304be2034129824110250f0e13487c2878312dc40043bf84d2212a1dec16908ce11fc240883d10a220dc26280e5103e0ef442c84af077d0ef6262816906e20db41e084530eba0ef425888008783189c3418164877f0dac1b8836f0cb2180c3ab854a877b0dbc1b884ef10b212ec35d836b084e17f43048429102d02b61958db2807300e405643b584ea0d921d6c36f06e2140a1d5c32908ed0b4616c82d513b10afe4f282d1140d08ee28b85f1057e08ec31182f1074f12f401d43a386ae15a215ec9db12c60494506401380260af201dc0130075065e00981968743004c1f0439f8026132a09cc0130271006e009801a8093004c0244009802600220f7c01303dd0e5e00983aa8703004c1d341dd802607721bdc0130745072e00981ca86ef004c1cf437580260e5a1b9c01307010d96009837a8343004c0d040ed802603b21b1c01306e90c960098372860b004c192430380260c12163c013060509ae00982c684af004c1354239802608e20f1c01303c500a60098028806327a44d682451385007607381948027004c1b1801c8027208c0188257002500c6403803106c7) (ReplayFast.packedGroup 6 0x131c25c8453036e12f420984a308fa104c25383db03660104023804307ca088225cc48f04ce1f54497832d0232114c23e84a68233010408c44a79b2611ca08cc1b304420464034448f84ce123c24bc47d08a512564ad808713a9123e497843707f112260fc85590785003e0078dd708b313d423d426788e6099c17184c70faa24bc229826708b21a1427a80c488e70fe437c846b8cea1192133c453098e122c3ea80fd011a099c204428b85163292075c0eb031d114e1fc83f50cea372a21ec1c30ae21a142ca43c383f20f0c0f9443783f207cc28d871487cb189422342e387ea0f743ce41e583d60f9411041d5836a07da062c4bf018a36fc17140198032117a0e9c1d503ca074a1e7c0f5182d0a4e1e783d5008e0a4a14cc255053110a603681f88147060c0ab809308f6028c07e4427836607d21c3c04d070e01a2211c73b047910862108cf70b9a33f2210c5cb0ba633e2208c18f06c2060a204c18f06c211ea034c0690441101e0c1815703f207d40d98092853329bc539829914d5074e0e98ba488030fbc2b58222847b264411e897287df088c290821c87d717e418a43b9881a101453e43978196048431683a086eb0fe436883b90b7a0dd41cb827707310f960208dc285a7123c16943e188e2285a05eca7508e202f21e5c63708c50f0e28d85608783156c2f240eb88460c14075891684af0cd425e84130c5a18cc33a8399092e095c33943a5874a331a0b6c16d0e5500ce019891a856332141588ca483ab2ebc0ea8c7080ef130c03b43b7881a101450e42bf857e0eda192c40d14b50afe15f83c083df16c431084f90c5a0c940f7855b0bc50f064fb82dd13ad0ede15f89e886d7095450242bf85a20afa166c273059903d607d80f517e90ade139863907650a8e69e82a3056e32ba054c157060a0acc05442b984a209a44e8426388ce1ad2126c3190f6106561b581950e91085e1778704832b06541a5816b076e007419781210196150410b82010572098a10bc217076e065448e801d065e18041264217898e00741db81a3097a0bdc242891d032a0f0409080cb0a820d2c0b5832f0c7617c42fb8a4b062a085c38283c3157e2abc55e829115560bbc12643c384aa2a6405a8bf88783297412a8a50876f0654342801c86d716bc0ca42f7889e28b20caca01003a0dac0ca8bd905ed0eb651882dd13bd0bde17b891c86d724741b58a008733164c2c681e284cf080c632424d849a29c41338a9c849b09541268a7e86e30c840ba42a986ae0aa21b7c4ab099e3514364436d8dba16aa16fc54705be195a11ec4c30d6210f200eca33123a0b0c00e823c86d709a4517401d84a227341348d21145d002e00e800a86b70074270411f803a047a188c01d09bd08f611e82c31a42286448e8a2f0f1225a211ec23d14010bf62bf872e85730ae46ab410182022f4a17dc35305f31a1c30642c38586063c48e8a0104d228bc12889cd0cb60bde12e89b68587063c48e8a33047a25a42d98a2f071e14c44db42a18a1a0eda11ec91d139a16bc12a8a2e846f0c8c4a141a9846e033411e40df8a7e17a2067cb1f1a8a0b4a04ec68b0b3d00d600e8329096e1bcc0ba8393022200d435f40958542076a00ec01d10a211cc1618095003a119c208841307de214423a80cf1002209440f882910620b6419d845d09e218b43e180e707f219d41d6409587de11ac00ec85105860d641f782a907de027426080cf0352232c00e82c3012a0db434a80df091106a61f7809d098220f440083ef012a007406782c306b20fdc17b8637035212343bf86af019223041cc840083530fbc161835905520fbc0d483fd05ee0e6404a801d019e0b0c1ac83f70c5a1a5421b88d5075a032a0d4c095003a033c161835907ee18dc40083ef0c4e0bdc18e88c105b20cec15483110352174447242f7803a216204ec01d10020fbc256816706e20dbc1f285b8803b0b0c375884b07d60074134809d0fc9007617d801d10020fbc256836b06de100c24687750dba169c0ec83e90af620dc1f582f910020fbc25684bd0c8219cc19a835b111e130416e82f685f700741e0883707c220a200ec3eb07de200417d8831080612343bf86af0192007217cc80107de12b41b883cb099a0dbc0b385b905f21dfc35782fd0cba0b0c37584070786212a203c2c30dd617f440083ef095a0dc41b583cb099a1dd435d84270ee61d6c067836d1192233c30a860f07820e84462844d07c2189c35988ca879717f416180cf10020fbc256836b06e213041e588cb0dd6233c1e088c507c2232421386bb0eea123420188c687c30b0c0b584bd07c10f2e1e583ef0982101c00ec01d1079101e400831d0bfa0b0c1f784dd05b21c8c39286a90d3a194c24686270242113434083ef0b7a16dc12b88db080623c200ec81f0586033c04a801d03310f2e40083ef0bfa12b41b58371083a129c21387590d761abc3ba80c90796205c40f83750c0d0fae067882487970fbc4008429035620f21e0c3ef06d60db42a2840907960f121d6c36b06da0e841c18cb885870b0c40240cf819e2164161880108a620140c28420819f0eb416183ef10020f042468831100a06143ba87c30b4e033a1e0c2c307d60f0443a43eb87de0fac20284030dd612e21f5c3ef030a1e643f2840d11c90eb61d384da858720041f784ad05860eb41f283ea875b))) (q (ReplayFast.packedGroup 6 0xbe26380190faa0cb438284c700861f541af818f098e0b9c0f5800303e21f54177800d082e00640e7820b05c600bc037841d008e0102021c7d5065a0064021834d06d1010e263818f098e003417384170faa0bbc00c802f06be060c33d8397024e08ec22d8519093a0fd2017c48b026600ba00cc0190e9100ae172810f043d00663ea832d069600ac17681590032012a015c02b0faa0d2c0b5832d098e24bc0c080431b82012c0368093009a088c10e83ef1a560864342859509e615cc13e816d018612fa026c06d01260c3c15980c30836046c22f8133079a1702025c4c70faa00ac497818100960692021c4f5011a029a015c7d5098e00ac342834b03060d9c0cc816b065a0c54021840900de0f741fd843d01aa0fac06282e3092e1222021c1f3001d00ae3ea834b06ce0cb4342802a805f00cc611402b830605440ab82b30406046422c400d801a03d40778748802f1574026400d8faa005c6bc80f5002e1f54196802b005e01b408280910ea200340218221043a0c3c1be80fb0efa00fe28e82aa805f00ac02980f507e2005c3ea802f065a131c1a6837d0c1a19ec07d80a306d20bcc3af847d08ae12fc251402f8056005c3ea832d069a0df430680fb06d20bcc17384e30376000c01f8cfb179e33741d880568057014c07a80170faa131c017802b065a18041f8834d0cf603ec1b48a570186035c28f820d08ae128c2c984be81af0cb40f2405799f6322c66e821301ae015c3c282550a1100ae3ea80170ade00aa020ccc719f60a9c66e402b81ea005c3ea832d005e05741a5836903e201b404981b30082088402380430056073c10582e7000603ec280851d1b2e1bdc6b18c25198e33ec67f821b19b900be3ea832d002e131c38287d5002e00bc026855d01f501361ea83d30f2a07da017c0f50faa0cb400b8601039e131c0cb81ed009a176c2ad83730442106401786cf1aba117c36f8dc30be2122c001802b083a016e6128c3101fe33fa026c19703da14f43ea80f5065a005c30081cf0416112c26382e70ac2000c280804d0a2a00bc10f86cf061e046c0c7805b02ee03b40158d970dde1b546128c31022205220cbc7d5002e07dc0da80fa82e30cb423c836882bf0d340cb40fb869a12c207ac0f5002e0b8c07d412783aa0e5a081c32d03d6023410e830b00de063a080c3471ae103f62638d5d08ba04ec23383ba81f71eac08180fb171d03d600b80f502020f3a07cc9e312da27d41488a26815b0a24146407180e2357a00bc4c7031e14c400b40a9897a1e0a050c9571336268c3c489a68137255c4d38a75133901be0c1815108f60f74054404d8a2a1e5a00bc7d50d12131c3ea80170136013405683b706ce01bc03683670ea202841e6805e80df114c1e6823f0ea201bc23940ad8faa1a2400b83b9015902861b081b70142191c33a8462815b013407c806d0faa0d841b3809b002e1a1405685590ac6145428d8105044102b603684490faa0cb426381b70142041404887510186003410e8293038e268c23380ad091903e63ea8689002e026c1dc845308ce12343ba8d0d009a11f437c83f90faa0d9c19686850cea11941e487450506100402281c70532268a050c1810141013602687d506c20d9c04d80170d121a1405181d303d211f42ac85630a2e146c0938405081a2aec1928603156901363ea80170d120ee400b87d50d0a1cec026823c81470f541e885591cbd01363ea86850d1201341b083670136005c19681810186268c05183d107a6119c2ac8563091a02bc056c7751a1a0a62051c527070e1d046e1404d8faa0d9c00b832d0da20fe402680f90bbe1a9c3a98731015e146c33981d3024e1034202832515761814552404d81360fe41fa83dd0faa03f41b08367002e1a2434284530772119c23e848d08461dd423d8d0d134601341e986a7015e0a62050c00d065a1b3c3728071015a1c1c05081c081371f5400b809b0d0a005c3ea868909c6028c07c815e8147005c05187d506ce05c40e9842282e30d9c344818103a6131c443848d0eea1b740fc84e30916104c24086750df634141cf81fb0842147428f84470546047453b8171148d07ee5408a490e6e29f20fcc3cb185e0ac44ca40a3802e026c05140f986ce07a2051c7d50d120b9c00b84e30faa0d9c07c81f903ce1f5400b86850146108a0fcc70b180903e65e680f91825028e39d80fd0156138c3ea8361110e12343ba83f50b4e0f5c051804d054629e453d82fd14ed07ce0d986f0802f131c0c787d50d12005a00cc01906ca09e416240198366010410e830f0589005e00c84c70faa24bc00b8181014e02341b083650836117c23283cd0cea07d468281b5073d029e03680930366010411081c3084e159c6ae4019802e1f5449784c703e61a24209804b014e11f400c80eb8c6e1172025c4130302012c0c080eb1ab907ce26387d5125e07cc0c781b702b20d8427a836508360c6c23281330c6207ec05782b683e7131c0c787d5125e005c36781a589ea0d841b2841b03e611940d881b50cea04cc0fc811b1a0a0692053c0a700e210a421b838d0785029e21b80a684cf071c69540eb83f214fc1e140178faa131c2088267098e1f54497848f07b6005c23e806f1b2639ac0d9876f0441005e00b808d01d5005e1b083e50126005c20443e5836601040c782210bc2101a1edc48f04ce) (q (ReplayFast.packedGroup 6 0x17f41b3841308d60d3404181df0911020e1a6841308d61b441fa83dd010610f42448dd70216166c11082e5088d03ee1c586610646290a041c15b02a60b1c041802881130d341fc836702121222041c0890219001600780ad08260d3419582ef000a16dc23580fb01060424044876b07ea0f7401483a9022e082207dc34d05de1222002c34d05de001424440c5891a1dd436e80fb049225d2056c017001e02b427184c7091612343ba8d0d19d60d9c65281e7134626942e985450c92367453d40af99de08cc64240ad829a003c263848b002e12fc1a6815d16ca0d9c65280c50cea372c67984a308320e8405781b509ce04cc0018cf1015a1a7a057c1b1015e07d2062c67f018a18cc08483c2829b003c263848b002e13940a684e7026613946768cf118460d9c145816e829b122c177837f069a0bbc0a6810b0911057600b8159891a1dd4686808c82af271c23a89d281fb0d1407e41518a8a08d42ec40fb94ca076452240a9868a02a46d280cd0da1031667782351821015664482311829005e00784c70d0a0e9c00b848b0b5e00440498cf48023004450984711419005e00780c50b5e0544201840512421a1401d86d101f6037407186851af225441a6867b0a8218b40ab80a50076126c197809f0212041c02a801705e50156025829707520a5402a41578d0a0e643af809f14960bcc08485170a4a07da0a8c00f00761a14263818f02970e7407986d119ba04240838c8b179e0a7c5fa40c5801e1a141d381850b5e00340a580c508061014490414b8296272c23889d28297052c2388a3b049226f20a5ca27049226d2062c00f030a0034063848d0eea1b740368bf5149e09244ac80b51219003e00784c7018a06420a4c253139104e616889e8824f0d0c15a411b8b1e0f0207dc0fb1af1046623484d6821f00340ca405381e6014a04cc31d029501261988048801f003c04c805b1391035625689648127100c1fe8a10801f003c3aa404d944e04ec061400f818a003c201840507fa026449089d11422039c0cc89f5012628f40268721085a25b2049c0e703321b444e88a3b0132028c4b680d5023a024c0d1849701f100de256831d006d04162168720818b03b43ea40998132003c4fe8a09018a25842028915138a10b437480ed12fa130c1a285b10baa05fa054cda5110a033409d80a881eb0ccc181866e813302643aa4057910a015c6d240c593fa100c50240a987f21be409c846480df12b42548964809b094c51e83bf1475007e19885bf009a007a02bc0cd027611ca007c00f0ea9010633a875f073d003e02b800f0081015e007800d018a011e128877a801f031402b8047001d01360d882f4801f03b405480e713aa03b4028835903320134037895b1392270c4e8833b0afe298c16782d7001e2642023c047018a03b405ec2530145011e062810501ce0d64026806f00ae039c0288359098e0fdc22d80ed0d2a0e5c0238253147625b405e8475144e03d45084105818a015c076810384a628f207fc36f0d921614248894e81af305c1188c8a818b031402b80d681eb0e2404583d0808f011c60c40d7898e03b44fe8a0912c2281c06b80bd13fd03b62d881be81af039c50489610fd626bc1ac804d00de0ca402883f708b61a545028397072606f41c487b90442134c28e894d0de50106020890e814709144dd405780ae1f543758099014602a64d4825f13a1028e073819906b20134037895b13a6270c06487210e4a1b7434e84d1091a047423a8471138e272c368838480af1f5404c80a301ce01440a881990dd605ac02b84bd015216ec1ee8209060a035c122895881af12f420983590dd605ac18e80d501ae0474392869d091a119c2208443071218641cb86690be5015e4968057063a035c39086dd0a46094c52740d7867a09141ae89ad05b226f2051c0e70146066425e81a304ae0dd415f82f118e208c460240a381ce0d64026806f00a2066419e86eb00ae0c7406a811d01260afc178835d001e1c9434e848d08ce004415e808b0145015e4af896f12ce015c23889b081ab134436e82530e4227d402b8a3a818b010448a409981322712049c04d06b2039c03781b9012502663758a050132030612489ae81331bac50283590faa01340738051033201bc04c82f1001e029e1278996801f02240074099809a0d64073806f066a06e410e8221040a164c1cb839f0cce113413b83a081270cd410e8221061e164c1558667072d02464d4895b0fd62752046c95b13aa102c4e840758dea243a036c9a903b2256a02dc2531439015e0648042809b0d6406080bf020e11ea025c3330c2e19b2023c121019a014422d8231191d010e129896c8083010c00680408087003437a4041935e091c4e2403d8c6e0b22006c00d098e14c40c7401f9a1a007a006c7d50b5e003200cc075053a19b2006c00d0032243c1278920805f2504001401f98560db200cc00d1216131c3ea8019065a1c14020801f0c02073c006834d0cf619f42db818f036e1b3c1cf83f1036a00bc021841d01862ffc3c182e7013210ac2178003184a331c01e805a808704cc0198042805f0d3433e85b70cf60e7c3168633065a0e6406b866d0a2e049a00fc4c70faa00640178041065a007c382404389ce248c49f8c28803f0cb41a6867b0cfa16dc0af818f0aba007c09382030f3a040a020c32d042d) (ReplayFast.packedGroup 6 0x134c100807705b20afc4af805f132901de100831f0f761abc0a387b909a625bc0ba80ab057e34ac4d2405380a6035c50e4063803e2772029c063124209744dd807713ea0d4c51d8053131201f40b5800712da278c3c885fa80a709744dd84b3039a278c13980531a3e0ae203bc077147501f612889d080ef0cec16c84f112d9018e18f83930f72134c129807700c6243c2fd895a80ef0c7c1c987b909a601f403b890c80fb0c7c1c987b909a617ec12e895880c7018c13485311211018e18f83930f761abc129825f028e09a448682cf121e018c489804912460b7448840638f761abc26e89228007280c4fe8a0512c21e2448a80eb13fa102c3db86ab0f5e34242bf807b01561e2448a87eb135e09044e28345000601f41ff89fb049e265c047810d019a05fc0bc84c50276280431b806280fb281c1a2824f132e01f450084c5016205fa03eca070c0e16842ec85430a8a27ec23f80fa800727f43c489150afe102c3d787eb135e09044e283451a1201ec05589e907362804503800307fe27ec23f807d011e04341e883d5019a14640bc813b0c8e103c22f407d814e2712001c40b0f5e34244f48789122a0d143db86ab0f6a171c2bf807b01561fac4d783291042093c4cb800300fa02c6066815114b2043203ec07b016202e40bf8179092204f40a083af06221bbc4a2400393d2000c0d889d9027209bc03e40fb811e0f52079c187131903ae0c3897c81d3061c4c040e3830e262206ec24b1345035e134891881ab09a4492407f8c1e18540e5404b86660f1c342807f05d204842bb863506c60c0c02585210a6d025e13980890662025a009c0cb0b5a16a40908591045202a425785f10026188a052c33504e61544041405185420294104816300a1034e2a88362818b0cb404482e90ee1030e196808905d21c72059c685004502be1a681a90f0102b62fe84bd0931024e044809281531a0411482870242032c2a08302810709cc1a982eb0105025e68686dd0a55024e19883c704060d4c139816b0aa2024c15586130c360ecc1b185ad0899024e096812b06f6036c028408986620f1c101835304e605ac2a881bb03720d8c1bd82cc81070c2418186351add02062c986670b1a077413d81ca80bf12840ba405584be26ca002c05500be001203bc1d9120d01c61aa8da280bf170c39f4055898e01540c7405d940a28ec4fa80c912d9015e4ac89ad13560a444da4055802e0012026c9bf137a0efc4d64045937a07644b74041937607644b64035947a141c502402f8a2a167200bc5c300b9003e07487288013003c00440138a2e17aa007c34d0cf618cc316803b093635e40208399040a05c2004c34d0cf618cc316837d074e0cbc1cc836914960bcc31185250a2e088408581f6800b001406a8009001a001400789191366011450e8a1f12ca1034059838f0dba28843ba83a707c21232004c00513920024252800f007603c2004c00f030a00144c0800f030a011400284c3068a28741a68a1f0026119c23a84711416285c20983a701861174510813b0c6e18b4319817d1bae1ba46868d110cc6277400489b28027003c002801314420cbc34280a88027130c26687751a1a1b743d380d301a2249c0028045143a20b40798663006a2592004c01701ba038c038800900260ecc1c1861b0889005e209845d0c5a0fe436883a10706186c21f4005802e00142018405005e013402289530fd624aa017c005080a00bc026c0050806013402289d0809b01140028403002e003c51e81850806262420184c3068a024c51d896d085a0ca437480cf009a05f2002c01700ae017c00280b713aa12a407f400580be015c002801700aa24ea02fc057000a00344d44057802e00140228057048e015c00689bf12b21e244dd4057805e249402ac7eb120d00be006890c800b001402a802f001d001602a8045000a005c0078057030a119c25487d3082626244aa898d08160ca42bf87b70f72250c22e862909a6124437983e9023a0de46a886fb0cea052a02bc055000a005c0078185091a1dd468680571306262c4aa8a751319015e209847d08ba02bc33a8cf480ab015425484c3099e1dd46868045002e023202ac0550952130c26787731a120d1403b80cd02fa04ec131405589520d1403b80cd00ae035a022c5af001d00be0c28976800b003c2d78004805b163c24f4011931a1b244ba4005801e00140c284a9005a119c008837d08de0112016c00f000a35e41a6867b091a1dd468680f3002e131c0468cf516da122c22b8cdd01ae322c083810907e22fd45e784a3005a020421783a4800b12a4007800508ce004401784e3110e015402f813b030a011202fc4610cea020a02ac41301d500be0178004808b011423a897f00ca27aa022c98b00ca27da017c00f02ae00bc33a8467044e0042017c34d06ce1224084802180420152002c00f030a017c00280ad002e003c1b381590cea138c2098089005e074c02282cb08d50226209848d0eea343425480fd14c229042058a5e80bf005c002860709c612343ba8d0d0952022404b82f300bd025e4d289930d82269a044c15d015a003c1b3834d0cfe104c69180af08b6341437d83f304ea0e7c1ee861b11a600a2041c36700bf017c0f480451a46025a002c00f030a003c0568413091a1dd468680170952001404680890cea03f4062898d01f6)))) (q (q (ReplayFast.packedGroup 6 0xafc1788024801f0004009800f1aca0632009c0130d1e011c03a40138002000c0098187006a008c4d487eb12b5008e343865d004626bc50389610b0a02ec308860313fe09642d882f90c42179c2f4835309da00ba011c687067a09144ba89bd12b20bec01882d90f7a049c4da82590045004e00181870006004c000403593fa26cc12289c88027004c01a8a09137e09144ea4035850e12ec343803501ea16b406f8676806b27644d582451381004e34382fb002625f43d989748027004c01a8a07137a09144e94035806209fc0cd82910046096402b89cb048a27fa011ca01136e09144e6401392c22564122895a8007000c004c5af0001000e50d8001146e000c48f805913c2004c51c84b30d821ee426980088027004c000876d0002286c00181928027280c0008a1b00061b3448f40038006004c32d8190802726e4009804d1471004e001876d0321000e50189cf067a064400189b9002628e42598035146e280c4f9855300460b040eb4035946e280c18f896b00fa278404b833104e6024c0448721144a0d7438082cf0e05004e00189b903221a040094023946e280c18f89f309ba1c8400f896a8007280c12289ce8003000c0008122801304d44b54001806a06140018001006a261c51b8a35004600244dc40238d0a0152004c03b0d0a12f42a78023001228944f980e5145900d60018a35140600d4134891e806b000c51a80350322280c073825300e2273a01ac003140628d412f89b88007000411c8001000600d450289bb062e09144e84035862e00d406089c4807b061c4aa4035862e00d2003c4b50a45000e01e8007000628144d1824b13a1006e0c3898a800f00040018a1d147625b425a8a0509761a0c0d1818d066a12ec341866f0bfa09ac4fa82d90346262400d830b12da0124374839b145e096400380f880930c7436e870d0a4602ac695821d13c6069c3d64003807a000c0a489fc807b000419a83bc804f27144e982e11321009664d8be107c632a2001c0030001001e19a84bb0d0619c42c6801b061619bc1818d2b0362042c37f86770a7e143a001c4bb0d06068c0c683350cde006c19c830b077a09ac0018007004a094c0534007800e094c4f4897d12c2281c148819b13fe09645004025866a12ec34186710b1a006c185866f060634ac0d8810702161bfc012400784a62762001c5fd138a256c4e989c3063a032416c8721027e1c34055821d034e1eb44e08d2b04ca2642000c007143628e4029800712d6001c0248003147228d450d840b0f72134c379857f0f12247c3da85c700f602ac3d7832902ce19640c28367130e017402f89cf068a009c4e78a37023a286c51c8a350afe00041968659007a2784033860500c627cc03481fd042a1c5c1428281189501a61a6832d07de0c54080826d07421c5c117822b1921018e16a826f03860a3c0d3806880bf001c51c8a1b146a1e24120891e80bb0cb451a8d33044608844e781fd068a1c5c01382050c9a06d44f0826f13e60d8c15d40558492167c4e74049800e286c51c804900a726e4026c7eb12d501260038a3912d628d450d840b0f72134c379811d0afe01ec05580030b3e273c2a7803d004f093c4d040078006001c0138049143a26cc2c0818b123201e44b240498006009c003805f000e009c272818b0afe031c024807b00d6241a024c049016e02d44ac4049920e02ec48640278316009c3458919143a167c12a89c8804f062c0138007124225b439b86db0d4634243dd804903122622024c9210d16167c4e88425145e28ec53a8259144d009e04e80070316009c01fc95b04aa241a013c32d0f12102c48787b50f720d3421c868b0d52134c31386f312460da4167803f122200cc30280271b2a194201fc2ef049e242a003ca3d0316249404e825513a9000e0018a3d1412001c12f89be800f28f4504800704a6275201ec331036234ac3268069061e00fa003ca0904820352001c003000e28d412981af139d001e0018053000e287401e8a1f01d201544b284b7039a2774024814880170444005404986621e1c0248721059e051a01ec0e900aa259425b89ed063e287c26e81cd00c61c82003c00300a60134003803d030e25d43f58954807b090401e8a3b13a226244b6833d00ba278c03ec60505ba026202ec33d04e6025c390805c807b094c03b400780a6001c00b80350146274201ac25f04a626a2003c33f02d212cc18f8659000e00f44238a3b12da27440e689e304e6017438f87211a121b74686817302ea00d458f83df144e084451784c50a9205f40bf81150286002a02ec331063e0d7412582cf13460c240d8820e807b0cfc259831f07261ee43dd825304ca134c357895b13a626440b9835d039a047416788391381001e19f84b3007a28ec4b681cd13c6001c02480f7059e05ea01ec33f063e15fc1c980010f5e1eec0038d090d5e0d7416782ad019a05e40bf813b098a00f41d6404d8006014c02680e312da27d419d8a3b00ba0b6439081270f7a28bc1088a2680bf26ec3f5896c809b12cc18f83930f721eec26986af04a6013402f8077830e25da02fc18712f61e2c12f82d71b9e25d44b983310362359c3178954809b1eec35782530f72134c18f825f04ca051c167804d138626a44c8824d12b612544e08173015606c408e8266809b1eec357804d063e1eec35781470f72) (q (ReplayFast.packedGroup 6 0x943ba84c11a1a00443b98d09073600ec13f800f06560ba4057403b93da26b436489f8802300444c04039800a261450c8a2f136e013c519402589820014012403580321d54342827f0b3e003a018c0190e9100b60228a1e8043255c4cd81d9131d006613f800f01de09fc121800f804216bc007802100961304225802b001202cc01680f100320096266894b0eca076c50f4019868a13043b98d0902fa04ec098400f804216bc01e80210096112c0158009003203c40168345001e10740128145110a019423687650806287a016c4c1131226344c0894306522552012c81b13ee27e44af846d095600ea007c44b089e01543d288850eea003c0a28d0d006a27e200cc34d0896058419584c70d0a014c0128485089e30cc00781ab0ee63424018839b009a027c3af802d003219e401c89948063112c34289891302100c018405582321304225844f099a12ac51540538d0a35d2026c145135a09244fa404b804216bc0048021000a012c4c284c3009a28645178a3300a3100c2bf83ab12d1013619584c7069a027c34280251af20bbc00c875f1aea1a9c4cf82f7090a00e2025c02b000a01264db8249145d00f6004874880770ca42618da5110a13346a3800b80c2002c0b9402b80562702017c029021900ae01085af001200844bb84c313a200144e489cd03b61dcc3ba8d091a1a0e6c04680b3138500863aa8009804200240158185138900ae00489c100560364004890f13a2274c20680051392273401d84a9098213243ba8d0d00a20232015c00900422712004c02b030a002401089d8805700244888009004227642d7825513c50026010800906b206144b084ad140e03640158a05027601244d780051402130401e894b0ee61dd43ad85a71a1a27f4201840b1412012c22a8137092627fc320857b049e0fb44cb80ab005d012e313862b089a27a42db8083014d01260c280d9006f092450240098012012401b8907009a012c06280c3083e2492026c90701b224844cc810f0982003419584c7122610c426687751a1a013449283a70d0a121410b8c8f038a242a026c40b123100de004810f00920034195835902d600dc025827305d20cdc06280c3023a17f4026812d087608b41da404d8982113c3d284cd0eea1aec02681c9147e349c515404d92de349c4b3403781b2003401b83b7009a01463428030809b095451e403781b2043c260865d09560edc26787750eee1b7468686a9006e1cdc04386f3071610cc50e8a1f13da02ac08e85fd0af611b4315822501420b6c389400981b20024029892080130124028868501b200244df826114790026263800900aa00141db82c3098211b4026864300af250c4d9405180920cac06581210b6e015c174800500a1015e024832b06b20da202aca3b137a0e3c4b740518a820d640b5805080a70924486404180822872026c96d1a9a26ea024c02101b20dac48a403d88da281a01bc25512d900d64fb8a7513dd008601a89c1004200d401e4021806a257401b8035069e00144ef89dd08da06ac07386eb0b621dd44f3842d004100f612989e2806f279401ac035006e256c0b58005007627344e481ab0eea1ddc3bf86dd0d521abc03684d101920cc408e89c306b209cc04b80890aa227543b882ab010602a416785fd1322319c4e8403b88da273201bc9d3006b00ec01a80d9008500d606c835902d6012401b80bd014a00d201bc005007a00dc2608a1913e228bc20189b10191012605e8103007a012426081ab006e025c3ba4049800a011e1298a2e807b00141298764806f0cf401b825305b227d201dc0d91c5500d612980dc8063131c6ba8485089e33d2014c08b010a00a2017c61903620cd4695830f055604b409580db0566120c086402d866a0bbc1b4830b1a56042c622402589360094186402b81ce060a013c66f0ce214740d0402588ee19ea011c4bd0ce601fc1028644802b08041ab8335055a041c070801507de35c41bb83a2803f080c62e401b87b2168c2be81ff0535004e0ce819f0e2d003e4aa814512bd0026194832712b1001e191832912b9000e00180a31409000e12980c08003002400180011a42000c000800f000e27244b289fd067a2f645108a1f0d0e16c417c85e706a615ec01189ec800f000c000800f000e004c0f0897c802727140098a070d0e16c417c86210bce17a41a9858f0b1614fc18989e9073e27fc0728a0080270d14503868712c22f6450485b105f218840f7811b0e5a17a4180830b06a6280427683810aae00ac4f484c50336135424381e3028a276420a86130f36283a003c0030002001c0f0818c800f000c000800f0026009400d8bd9004a03cc01e807717b20cf403e8031003e02ac003813f0d460b8416c87bb12e62654049809a803f0cf403e8031005a007c17082d912e61a1c4ca8121019616a41b1401f866201f40b3831f0cb21ef45318099027e0d742bd85ff01721c8411186dd003e07f409782af0069009601289d304962692012cbd9004a00bc01380ab00f615ec34381ac804f12cc0e68047004e27040a3803b003e1c82023c4b3039a0c7c018803b003e1c8426e824b132900ee016833101ee09cc343816506a6034a01ac2ff022609c435081288063092c4c9402f92b6092c4ab40258fa22752011c2d914c5004e34385b1127a16c417c872d06020c2c1a98d2b0056) (ReplayFast.packedGroup 5 0xc261801500260114519802f00a228ba009c0130022277400a8a2103a2287a009c02f0022005400184c30026279c4f180071285004e00184c3005e006c00a801304820082009c003098600bc00a80590026006e11b801983a228ea009c003068a130c0178015007600943b98d0902fe03440be814302760e6c3bb86a90ef21aac2f787750dba21544b88a3f147a00644fc801306e20c1c23684030036007c515811d023e00d450a8029006100864b889bf012a28f200ac011004e001400a8a3113be25a400983a71445005600a8011004e01bc0178003004a1dcc684839b13ae257c4fb8013074e27ba00ac011005e000c2618005002a01145178a3113be25a400980951446008c4db4015805600bc013806f004a1ddc35487750dba1a141978601002a027c016804100420b3c23685470caa189c0b2402b805e009c03780250eea1b74342832f0c0200dc015802104b6093c4d4402b805e009c0378025006e1a1419786010056274c12789a4805701bc01280370eee1aa4008846d007200ac1278992807300e412789570046004c4ce403992b6264400982df015a272a01bc7750dba00444f1896d147601040098023144d00a661b8028805f16bc013c7610007009c002898509822604008897900062554017898903b608dc3ba898d0dba1e341d38982805f16bc0014027830a000a00bc005145e009c0224003898e064400b8002804f08dc519400381da013c0138003135e00dc4e24003804e00140248043004e130400189c913a202544d4402780de00441ac802713fa012c4e28a0512c2100c26084cf046e1dcc3ba8a090b0e1b743c68a0713fe039c0c1802302760afc4f483411a31009e03780050086009c02389cc804f1304013803900ba016c0178403049a041451e4027804a1dd43bf86dd0d5e1e3412680271386008c4e540438086256a01cc03900bb01644e44039899e0cf41298039147901664e8823713a9009e18c80271c5500be00f80e708060ff44fa802f1421015604889c880a727344ea81d113a500be1a8818302aa053c163802e809301244e6404f801e00244bc403986421dd421a877e806312b4236894b1b4a1dd406686dd00620432013c33d0071008e19a84bd004e020419a8022809b00144c2404b800a2802022c005143100ee0788000801f09fc007401f817e007a01cc4c108da0a9201ac1510a8a0f9c1e28451072a0d6c327403181560dc2009c78d0dba1dd423882d3040d002e3d787b91a12134c0be8d090cb205a40bf801300150046008803104fe09040074011802209fc154800e803328844df81d912e1004600c84c7032200d407880190072))) (q (ReplayFast.packedGroup 3 0x660058009000e0034009801c802f001c006801d001600242d7800f803228f2005c4c70db2003c003800b0006043a005c00300262442003c0070b5e002c00b89d112b626a41c78185121d005e0038185000e002400580170036256448687891365006e00380090016092400bc5af137625b400b81851241005e2d783910c0a28ea005c0070b5e28f44df8261030a2492003c5af0016001c02a400b8022262c4bc898d03a20132003c0f10022130c1a2801b000e005c4ae89ab13ca278c36280cf0015005e008801b000e130c00b80571375005e26182491476074400b401b898600845104013924a07444914003800a) (q (ReplayFast.packedGroup 2 0x1d242988006800b001400e85af0026003c0048261137d0026260834903a226f2003c003007a001c00a80090b5e00fc4b64009800e00541d386850b5e0024002810f0091002613f8133064212b4263844b089e12140128c270eea049401986dd00e6285a003c00b030a001c006800b002e0064004825500a5) (ReplayFast.packedGroup 1 0x400187d5000600240038763000a16bc005801113ce26ac4f1838f12b9002e0088911000b001c3b180050013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22896 : (runProg 6 (evenMask 217) (s22896,get4 s22896 0) p22896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2043,(R (R Z7099 u83 83) u104 104),Z2043,Z2043⟩,Z2950⟩,⟨⟨(R Z167 u12 12),Z4240,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1310,Z5413,Z1310,Z1310⟩,⟨Z2279,(R (R Z7599 u83 83) u99 99),Z2279,Z2279⟩,(R u127 Z3292 127)⟩,⟨⟨(R u24 Z369 24),Z4715,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1484 93),(R Z6098 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,(R Z7826 u64 64),Z2522,Z2522⟩,Z3503⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1737,(R Z6706 u64 64),Z1737,Z1737⟩,Z2749,Z3767⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4077 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5027 u12 12) u76 76) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,(R Z7240 u104 104),Z2151,Z2151⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4362,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z5578 u124 124),Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R Z7699 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326⟩,⟨⟨Z466,(R (R Z4747 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1506 29),Z6378,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2555 113),Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4947 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R Z6807 u83 83),Z1820,Z1820⟩,Z2787,Z3849⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4102 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),(R Z5057 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2184,(R (R Z7500 u64 64) u83 83),Z2184,Z2184⟩,Z3060⟩,⟨⟨Z285,(R Z4479 u102 102),Z285,Z285⟩,⟨Z1402,Z5954,Z1402,Z1402⟩,⟨(R u45 Z2383 45),(R Z7744 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3373⟩,⟨⟨Z529,Z4836,Z529,Z529⟩,⟨(R u29 Z1564 29),Z6518,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3654⟩,⟨⟨Z933,(R (R Z4966 u12 12) u76 76),Z933,Z933⟩,⟨Z1836,(R Z6850 u99 99),Z1836,Z1836⟩,(R u103 Z2832 103),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4136 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1217 24),Z5206,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2238 u111 111),(R Z7541 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z332,(R Z4602 u102 102),Z332,Z332⟩,⟨Z1431,(R Z6026 u64 64),Z1431,Z1431⟩,⟨(R u49 Z2505 49),(R (R Z7781 u64 64) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3455⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1642 80),(R (R Z6598 u64 64) u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R Z2675 u124 124),Z3725⟩,⟨⟨(R u24 Z1001 24),(R (R Z4986 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1936,(R Z6991 u64 64),Z1936,Z1936⟩,Z2877,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4060 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,(R (R Z5010 u12 12) u76 76),Z1091,Z1091⟩,⟨Z2047,(R Z7136 u64 64),Z2047,Z2047⟩,Z2962⟩,⟨⟨Z179,(R Z4280 u102 102),Z179,Z179⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7608 u83 83) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u80 Z384 80),(R (R Z4734 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1489 93),Z6150,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),Z3547⟩,⟨⟨(R u80 Z813 80),(R (R Z4933 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1758,(R Z6723 u104 104),Z1758,Z1758⟩,Z2762,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4083 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1148,Z1148⟩,⟨Z2159,(R Z7291 u64 64),Z2159,Z2159⟩,Z3003⟩,⟨⟨Z244,Z4380,Z244,Z244⟩,⟨Z1357,(R Z5635 u124 124),Z1357,Z1357⟩,⟨(R u45 Z2331 45),(R (R Z7711 u64 64) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨(R Z483 u12 12),(R Z4758 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),(R Z6398 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2575,Z3620⟩,⟨⟨Z894,(R (R Z4952 u12 12) u76 76),Z894,Z894⟩,⟨Z1824,(R Z6815 u83 83),Z1824,Z1824⟩,(R u127 Z2815 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4106 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1205 24),(R Z5084 u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2188,Z7516,Z2188,Z2188⟩,Z3067⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4527,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1410 u83 83),Z5974,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R Z2456 u64 64),Z7748,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3384⟩,⟨⟨(R Z534 u12 12),Z4864,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1581 93),Z6546,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2648,Z3675⟩,⟨⟨Z959,(R (R (R Z4970 u12 12) u76 76) u102 102),Z959,Z959⟩,⟨Z1859,(R (R Z6855 u64 64) u99 99),Z1859,Z1859⟩,Z2843,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4176 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1221 24),(R Z5318 u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2243,(R (R Z7545 u64 64) u104 104),Z2243,Z2243⟩,Z3197⟩,⟨⟨(R u103 Z336 103),(R (R Z4612 u102 102) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1440,Z6046,Z1440,Z1440⟩,⟨(R u113 Z2509 113),(R (R Z7786 u64 64) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1654 u88 88),(R Z6610 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2680 u124 124),Z3735⟩,⟨⟨(R u24 Z1008 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1945,(R Z7000 u64 64),Z1945,Z1945⟩,(R (R Z2891 u88 88) u104 104),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4066 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2084 45),(R Z7145 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2979⟩,⟨⟨(R Z188 u76 76),Z4326,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1330,(R Z5477 u102 102),Z1330,Z1330⟩,⟨(R u45 Z2303 45),(R Z7627 u83 83),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3306⟩,⟨⟨(R u1 Z408 1),(R (R Z4738 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),(R Z6198 u99 99),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2531 49),Z3572⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4938 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1762,(R Z6766 u83 83),Z1762,Z1762⟩,Z2775,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1154 24),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2174,(R (R Z7376 u64 64) u104 104),Z2174,Z2174⟩,Z3041⟩,⟨⟨Z256,(R Z4410 u124 124),Z256,Z256⟩,⟨Z1368,(R Z5757 u102 102),Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R Z7734 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3341⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4790 u102 102),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),(R Z6426 u83 83),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3637⟩,⟨⟨Z920,(R (R Z4956 u12 12) u76 76),Z920,Z920⟩,⟨Z1828,Z6833,Z1828,Z1828⟩,(R u127 (R u103 Z2821 103) 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1209 24),(R Z5109 u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2209,(R Z7523 u104 104),Z2209,Z2209⟩,(R Z3074 u64 64)⟩,⟨⟨Z314,(R Z4553 u102 102),Z314,Z314⟩,⟨Z1414,(R Z5994 u99 99),Z1414,Z1414⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7762 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3417⟩,⟨⟨Z551,Z4890,Z551,Z551⟩,⟨(R u93 Z1591 93),(R Z6566 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2653,Z3690⟩,⟨⟨(R u24 Z990 24),(R (R Z4975 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6893 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2852,Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4212,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1278,Z5334,Z1278,Z1278⟩,⟨Z2254,(R (R Z7580 u83 83) u104 104),Z2254,Z2254⟩,(R Z3208 u125 125)⟩,⟨⟨Z347,Z4659,Z347,Z347⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6066 u99 99),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2514 113),(R Z7800 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6634,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2708 113),Z3756⟩,⟨⟨Z1035,(R (R Z4996 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u103 Z2019 103),(R Z7009 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2921 113),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4072 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R Z7157 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2991⟩,⟨⟨(R Z192 u76 76),Z4347,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1345,(R Z5553 u102 102),Z1345,Z1345⟩,⟨(R u109 Z2315 109),Z7690,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z6350 u83 83),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2551 113),Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4942 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z6797 u99 99),Z1789,Z1789⟩,(R Z2783 u102 102),Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4096 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,(R (R Z5049 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2178,(R Z7494 u83 83),Z2178,Z2178⟩,Z3045⟩,⟨⟨Z265,Z4444,Z265,Z265⟩,⟨Z1390,(R (R Z5811 u102 102) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2356 109),(R (R Z7740 u64 64) u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3355⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4809,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1553,(R (R Z6446 u64 64) u83 83),Z1553,Z1553⟩,(R u49 Z2590 49),Z3644⟩,⟨⟨Z926,(R (R Z4961 u12 12) u76 76),Z926,Z926⟩,⟨Z1832,Z6842,Z1832,Z1832⟩,(R u127 Z2828 127),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4115 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1213 24),(R (R Z5163 u78 78) u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2219,(R Z7533 u99 99),Z2219,Z2219⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z325 u39 39),Z4583,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1420,Z6010,Z1420,Z1420⟩,⟨(R u80 Z2480 80),(R (R Z7771 u99 99) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3430⟩,⟨⟨Z557,(R (R (R Z4906 u12 12) u76 76) u78 78),Z557,Z557⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6582 u99 99),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2664,Z3715⟩,⟨⟨Z997,(R (R Z4980 u12 12) u76 76),Z997,Z997⟩,⟨(R u45 Z1879 45),(R Z6951 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2861 u64 64),Z4002⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4228,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1292 93),Z5378,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2266 u12 12),(R Z7590 u83 83),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u24 Z359 24),(R Z4683 u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1472 29),Z6082,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2518 113),(R Z7804 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩,⟨⟨(R Z745 u16 16),(R (R Z4924 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z6662,Z1712,Z1712⟩,(R Z2731 u125 125),Z3761⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z5000 u12 12) u76 76),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),(R Z7021 u64 64),(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111)⟩,(R u113 Z2939 113),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4054 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,(R (R Z7106 u64 64) u83 83),Z2044,Z2044⟩,Z2958⟩,⟨⟨Z173,Z4248,Z173,Z173⟩,⟨Z1311,(R Z5422 u102 102),Z1311,Z1311⟩,⟨(R Z2289 u124 124),(R (R (R Z7604 u64 64) u83 83) u99 99),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u24 Z372 24),Z4716,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1485 93),(R Z6118 u83 83),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),(R Z7847 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R Z776 u111 111),(R (R Z4930 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1752,(R Z6710 u64 64),Z1752,Z1752⟩,Z2750,Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4078 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),(R (R Z5036 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,(R Z7265 u104 104),Z2152,Z2152⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4364,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z5608 u102 102),Z1354,Z1354⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7704 u64 64) u99 99),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3327⟩,⟨⟨Z476,(R (R (R Z4748 u12 12) u76 76) u124 124),Z476,Z476⟩,⟨(R u29 Z1507 29),Z6382,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2556 113),Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4948 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R Z6809 u83 83) u99 99),Z1821,Z1821⟩,Z2791,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4103 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z5060 u78 78),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2185,Z7512,Z2185,Z2185⟩,Z3061⟩,⟨⟨(R Z294 u78 78),Z4499,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1405,Z5958,Z1405,Z1405⟩,⟨(R u45 Z2386 45),(R Z7745 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3375⟩,⟨⟨Z530,Z4839,Z530,Z530⟩,⟨(R u29 Z1565 29),(R Z6534 u99 99),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628,Z3656⟩,⟨⟨Z934,(R (R Z4967 u12 12) u76 76),Z934,Z934⟩,⟨Z1837,(R Z6851 u99 99),Z1837,Z1837⟩,(R u127 (R u103 Z2833 103) 127),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4152 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1218 24),(R Z5213 u102 102),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z7542 u104 104),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u103 Z333 103),(R Z4604 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1434 u12 12),Z6030,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u113 Z2506 113),(R Z7782 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1644 80),(R (R Z6599 u64 64) u99 99),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2676 u124 124),Z3729⟩,⟨⟨(R u24 Z1002 24),(R (R Z4987 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1937,(R Z6993 u104 104),Z1937,Z1937⟩,(R Z2888 u88 88),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4062 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1095,Z1095⟩,⟨Z2048,(R Z7138 u99 99),Z2048,Z2048⟩,Z2965⟩,⟨⟨Z180,Z4314,Z180,Z180⟩,⟨Z1323,(R Z5464 u102 102),Z1323,Z1323⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R (R Z7611 u64 64) u83 83) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u80 Z390 80),(R (R Z4735 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1490 93),Z6154,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2528 49),Z3560⟩,⟨⟨(R u80 Z823 80),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1759 u102 102),(R Z6739 u99 99),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2764,Z3800⟩⟩,⟨⟨⟨Z35,(R (R Z4084 u12 12) u76 76),Z35,Z35⟩,⟨(R u24 Z1149 24),(R (R Z5040 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2165,(R Z7312 u104 104),Z2165,Z2165⟩,Z3009⟩,⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1358,Z5639,Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R Z7726 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335⟩,⟨⟨Z495,(R Z4764 u78 78),Z495,Z495⟩,⟨(R u93 Z1527 93),(R Z6410 u83 83),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2576 49),Z3632⟩,⟨⟨Z904,(R (R Z4953 u12 12) u76 76),Z904,Z904⟩,⟨Z1825,(R (R Z6817 u64 64) u83 83),Z1825,Z1825⟩,(R u103 Z2816 103),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4107 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1206 24),(R Z5086 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2189,Z7519,Z2189,Z2189⟩,Z3068⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4531,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1411 u83 83),(R Z5978 u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2457 u16 16),Z7749,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩,⟨⟨(R Z536 u12 12),(R Z4865 u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1582 93),Z6550,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2650,Z3677⟩,⟨⟨Z960,(R (R Z4972 u12 12) u76 76),Z960,Z960⟩,⟨Z1860,(R Z6856 u104 104),Z1860,Z1860⟩,(R u24 Z2844 24),Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4182 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1224 24),Z5327,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2245,Z7546,Z2245,Z2245⟩,(R Z3205 u125 125)⟩,⟨⟨(R u103 Z341 103),(R Z4615 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1441,(R Z6050 u83 83),Z1441,Z1441⟩,⟨(R u113 Z2510 113),(R Z7797 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6618 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2681,Z3737⟩,⟨⟨Z1029,(R (R Z4992 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1946,(R Z7002 u99 99),Z1946,Z1946⟩,(R (R Z2892 u88 88) u104 104),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4067 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1114,Z1114⟩,⟨(R u109 Z2110 109),(R Z7146 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2982⟩,⟨⟨(R Z189 u76 76),(R Z4334 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨(R u45 Z2306 45),(R (R Z7629 u64 64) u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3310⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1496 93),Z6210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2532 49),Z3575⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4939 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R Z1763 u102 102),(R Z6770 u99 99),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2778,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1155 24),(R (R Z5045 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2175,(R Z7382 u64 64),Z2175,Z2175⟩,(R u127 Z3042 127)⟩,⟨⟨Z261,Z4414,Z261,Z261⟩,⟨Z1369,(R Z5797 u102 102),Z1369,Z1369⟩,⟨(R u45 Z2337 45),(R Z7735 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3351⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4799,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),(R Z6430 u83 83),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2587 49),Z3639⟩,⟨⟨Z921,(R (R (R Z4957 u12 12) u76 76) u102 102),Z921,Z921⟩,⟨Z1829,(R Z6839 u99 99),Z1829,Z1829⟩,(R u127 Z2822 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1210 24),(R Z5110 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2210,Z7524,Z2210,Z2210⟩,(R Z3075 u64 64)⟩,⟨⟨Z317,(R Z4556 u102 102),Z317,Z317⟩,⟨Z1415,(R Z5998 u104 104),Z1415,Z1415⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7767 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3418⟩,⟨⟨Z554,Z4899,Z554,Z554⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6570 u99 99) u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2654,Z3691⟩,⟨⟨(R u24 Z994 24),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6900 u64 64),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u24 Z2853 24),Z3994⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5338,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2256,(R Z7582 u83 83),Z2256,Z2256⟩,(R Z3209 u125 125)⟩,⟨⟨Z353,(R Z4662 u124 124),Z353,Z353⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6070 u104 104),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2515 113),(R Z7801 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩,⟨⟨(R Z694 u16 16),(R (R Z4921 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6638,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2713 113),Z3758⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z4997 u12 12) u76 76),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),(R Z7011 u104 104),(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111)⟩,(R u113 Z2928 113),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4073 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z7169 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2992⟩,⟨⟨(R Z193 u76 76),Z4354,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1347,Z5567,Z1347,Z1347⟩,⟨(R u109 Z2317 109),(R Z7696 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨Z455,(R (R Z4744 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1502 29),Z6362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2552 113),Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4943 u12 12) u76 76) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),(R Z6798 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2784 u102 102),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4098 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R (R Z5051 u12 12) u76 76) u124 124),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2181,(R Z7495 u83 83),Z2181,Z2181⟩,(R Z3049 u124 124)⟩,⟨⟨Z267,Z4452,Z267,Z267⟩,⟨Z1392,(R Z5812 u102 102),Z1392,Z1392⟩,⟨(R u109 Z2358 109),(R Z7741 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩,⟨⟨Z512,Z4824,Z512,Z512⟩,⟨(R u29 Z1554 29),Z6494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z3645⟩,⟨⟨Z927,(R (R Z4962 u12 12) u76 76),Z927,Z927⟩,⟨Z1833,(R Z6847 u64 64),Z1833,Z1833⟩,(R u103 Z2829 103),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4124 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1214 24),(R Z5173 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2225,(R (R Z7538 u64 64) u99 99),Z2225,Z2225⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z328,(R Z4595 u102 102),Z328,Z328⟩,⟨Z1422,Z6014,Z1422,Z1422⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z7772 u99 99) u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3451⟩,⟨⟨Z558,(R (R (R Z4907 u12 12) u76 76) u78 78),Z558,Z558⟩,⟨Z1606,(R Z6586 u99 99),Z1606,Z1606⟩,Z2667,Z3716⟩,⟨⟨Z998,(R (R Z4981 u12 12) u76 76),Z998,Z998⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6954,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2867,Z4006⟩⟩,⟨⟨⟨Z164,Z4232,Z164,Z164⟩,⟨(R u93 Z1293 93),Z5380,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2269,(R (R Z7596 u64 64) u83 83),Z2269,Z2269⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z363 24),(R Z4700 u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1475 29),Z6086,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨(R Z746 u16 16),(R (R Z4925 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1734,Z6678,Z1734,Z1734⟩,Z2734,Z3762⟩,⟨⟨(R Z1041 u88 88),(R (R Z5002 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),(R Z7082 u83 83),(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,(R Z2942 u125 125),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4055 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,(R Z7120 u104 104),Z2045,Z2045⟩,Z2959⟩,⟨⟨Z174,Z4254,Z174,Z174⟩,⟨Z1315,(R Z5434 u102 102),Z1315,Z1315⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7605 u83 83) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u127 Z3294 127)⟩,⟨⟨Z380,(R Z4723 u124 124),Z380,Z380⟩,⟨(R u93 Z1486 93),(R Z6134 u99 99),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2524 49),Z3506⟩,⟨⟨(R u80 Z811 80),(R (R Z4931 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1753,Z6713,Z1753,Z1753⟩,Z2754,Z3793⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4079 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R (R Z5037 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2156,(R (R Z7271 u64 64) u104 104),Z2156,Z2156⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z232 65),Z4374,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5621 u102 102),Z1355,Z1355⟩,⟨Z2329,(R Z7705 u104 104),Z2329,Z2329⟩,Z3328⟩,⟨⟨Z478,(R (R Z4749 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1508 29),Z6386,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4949 u12 12) u76 76) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z6810 u83 83) u104 104),Z1822,Z1822⟩,(R Z2810 u39 39),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4104 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1203 24),(R Z5069 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2186,(R Z7514 u104 104),Z2186,Z2186⟩,Z3062⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4515,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1407 u83 83),Z5962,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2395 45),(R Z7746 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3378⟩,⟨⟨Z531,Z4849,Z531,Z531⟩,⟨(R u29 Z1567 29),(R Z6538 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2645,Z3672⟩,⟨⟨Z941,(R (R Z4968 u12 12) u76 76),Z941,Z941⟩,⟨Z1839,(R Z6852 u99 99),Z1839,Z1839⟩,Z2840,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4154 u78 78) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1219 24),Z5218,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z7543 u104 104),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3183⟩,⟨⟨Z334,(R Z4607 u102 102),Z334,Z334⟩,⟨(R Z1437 u12 12),Z6034,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2507 113),(R Z7783 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1648 80),(R Z6602 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2678 u124 124),Z3732⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1940,Z6994,Z1940,Z1940⟩,(R (R Z2889 u88 88) u104 104),(R Z4015 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4063 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2050,(R Z7139 u99 99),Z2050,Z2050⟩,Z2970⟩,⟨⟨Z183,Z4318,Z183,Z183⟩,⟨Z1327,(R Z5474 u102 102),Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R Z7612 u83 83),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3304⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4736 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z6178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2529 49),Z3564⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4935 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1760 u102 102),(R Z6740 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2769,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1151 24),(R (R Z5042 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2166,(R (R Z7323 u83 83) u99 99),Z2166,Z2166⟩,(R u127 Z3037 127)⟩,⟨⟨Z249,(R Z4387 u102 102),Z249,Z249⟩,⟨Z1359,Z5648,Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R Z7731 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337⟩,⟨⟨Z505,Z4784,Z505,Z505⟩,⟨(R u93 Z1528 93),(R (R Z6414 u83 83) u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2577 49),Z3633⟩,⟨⟨Z906,(R (R Z4954 u12 12) u76 76),Z906,Z906⟩,⟨Z1826,(R Z6830 u99 99),Z1826,Z1826⟩,(R u127 Z2818 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4108 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1207 24),(R (R Z5093 u78 78) u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2197,(R Z7521 u64 64),Z2197,Z2197⟩,Z3072⟩,⟨⟨Z300,Z4538,Z300,Z300⟩,⟨(R Z1412 u83 83),Z5986,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7750,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3390⟩,⟨⟨(R Z537 u12 12),(R Z4872 u102 102),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6558,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2651,Z3679⟩,⟨⟨Z962,(R (R Z4973 u12 12) u76 76),Z962,Z962⟩,⟨Z1864,(R Z6857 u104 104),Z1864,Z1864⟩,(R u24 Z2847 24),Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4183 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5330,Z1254,Z1254⟩,⟨Z2248,(R Z7560 u64 64),Z2248,Z2248⟩,(R Z3206 u125 125)⟩,⟨⟨(R u103 Z344 103),Z4651,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1444,Z6058,Z1444,Z1444⟩,⟨(R u113 Z2511 113),(R Z7798 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6626 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2682 49),Z3739⟩,⟨⟨Z1030,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1030,Z1030⟩,⟨Z1948,(R Z7003 u99 99),Z1948,Z1948⟩,Z2893,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4070 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5019 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u109 Z2115 109),(R Z7148 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2989⟩,⟨⟨Z190,(R Z4335 u102 102),Z190,Z190⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,⟨(R u45 Z2312 45),(R Z7688 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z4740 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6258 u99 99),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2549 113),Z3581⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4940 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1773,(R Z6793 u83 83),Z1773,Z1773⟩,(R Z2781 u102 102),Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1158 24),(R (R Z5047 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2176,(R Z7490 u83 83),Z2176,Z2176⟩,(R u127 Z3043 127)⟩,⟨⟨Z262,Z4416,Z262,Z262⟩,⟨Z1380,(R Z5798 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R Z7736 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3352⟩,⟨⟨(R Z509 u76 76),Z4803,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R Z6434 u83 83),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2588 49),Z3641⟩,⟨⟨Z922,(R (R Z4959 u12 12) u76 76),Z922,Z922⟩,⟨Z1830,(R Z6840 u104 104),Z1830,Z1830⟩,(R u103 Z2823 103),Z3876⟩⟩,⟨⟨⟨Z87,(R (R Z4113 u12 12) u76 76),Z87,Z87⟩,⟨(R u24 Z1211 24),(R (R Z5148 u78 78) u102 102),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2212,(R (R Z7531 u99 99) u104 104),Z2212,Z2212⟩,(R Z3077 u64 64)⟩,⟨⟨Z321,Z4575,Z321,Z321⟩,⟨Z1417,Z6002,Z1417,Z1417⟩,⟨(R u80 Z2474 80),(R (R Z7769 u99 99) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3422⟩,⟨⟨Z555,(R (R (R Z4904 u12 12) u76 76) u78 78),Z555,Z555⟩,⟨(R u93 Z1593 93),(R Z6574 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2660,Z3708⟩,⟨⟨(R u24 Z995 24),(R (R Z4977 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1869 u99 99) u104 104),Z6912,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u24 Z2856 24),Z3996⟩⟩,⟨⟨⟨Z160,(R Z4219 u102 102),Z160,Z160⟩,⟨(R u93 Z1286 93),Z5353,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2259,(R (R Z7588 u83 83) u99 99),Z2259,Z2259⟩,(R u127 Z3242 127)⟩,⟨⟨(R u24 Z356 24),(R Z4663 u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6074,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2516 113),(R (R Z7802 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3493⟩,⟨⟨(R Z695 u16 16),(R (R Z4922 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2714 113),Z3759⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z4998 u12 12) u76 76),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),(R (R Z7015 u64 64) u104 104),(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111)⟩,(R u113 Z2933 113),(R Z4038 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4074 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5025 u12 12) u76 76) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,Z7204,Z2136,Z2136⟩,(R Z2993 u124 124)⟩,⟨⟨Z194,Z4356,Z194,Z194⟩,⟨Z1348,Z5573,Z1348,Z1348⟩,⟨(R u109 Z2322 109),(R (R Z7697 u99 99) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323⟩,⟨⟨Z459,(R (R Z4745 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1503 29),(R Z6366 u99 99),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2553 113),Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4945 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z6803,Z1818,Z1818⟩,(R Z2785 u102 102),Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4099 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5052 u12 12) u76 76),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2182,(R Z7497 u83 83),Z2182,Z2182⟩,Z3054⟩,⟨⟨Z270,Z4456,Z270,Z270⟩,⟨Z1393,Z5839,Z1393,Z1393⟩,⟨(R u109 Z2361 109),(R Z7742 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨Z524,Z4828,Z524,Z524⟩,⟨(R u29 Z1555 29),(R Z6498 u99 99),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z3649⟩,⟨⟨Z928,(R (R (R Z4963 u12 12) u76 76) u124 124),Z928,Z928⟩,⟨Z1834,(R (R Z6848 u99 99) u104 104),Z1834,Z1834⟩,(R u127 (R u103 Z2830 103) 127),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1215 24),(R Z5179 u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z7539 u104 104),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3158⟩,⟨⟨(R u103 Z330 103),(R Z4596 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1426,Z6018,Z1426,Z1426⟩,⟨(R u49 Z2490 49),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6590 u99 99),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2670,Z3718⟩,⟨⟨Z999,(R (R (R Z4982 u12 12) u76 76) u102 102),Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6958 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2868,Z4007⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4235,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1304,(R Z5386 u102 102),Z1304,Z1304⟩,⟨Z2270,(R (R (R Z7597 u83 83) u99 99) u104 104),Z2270,Z2270⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z365 24),(R Z4711 u124 124),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1476 29),Z6090,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2520 113),(R Z7808 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3500⟩,⟨⟨(R Z747 u16 16),(R (R Z4926 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z6682,Z1735,Z1735⟩,Z2737,Z3763⟩,⟨⟨Z1042,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1042,Z1042⟩,⟨Z2041,Z7084,Z2041,Z2041⟩,Z2946,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4058 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2046,(R Z7128 u99 99),Z2046,Z2046⟩,Z2961⟩,⟨⟨Z177,Z4256,Z177,Z177⟩,⟨Z1321,Z5439,Z1321,Z1321⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7606 u83 83) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1487 93),(R Z6138 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2525 49),Z3545⟩,⟨⟨(R u80 Z812 80),(R (R Z4932 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1754,(R Z6722 u99 99),Z1754,Z1754⟩,Z2757,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R Z5038 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2157,(R Z7277 u64 64),Z2157,Z2157⟩,Z2999⟩,⟨⟨(R u65 Z233 65),Z4376,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5623 u102 102),Z1356,Z1356⟩,⟨(R u45 Z2330 45),(R Z7706 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3331⟩,⟨⟨(R Z481 u12 12),(R Z4752 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1509 29),Z6390,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2558 113),Z3619⟩,⟨⟨Z883,(R (R Z4950 u12 12) u76 76),Z883,Z883⟩,⟨Z1823,(R Z6812 u83 83),Z1823,Z1823⟩,(R (R Z2812 u39 39) u63 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4105 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1204 24),(R Z5078 u78 78),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2187,Z7515,Z2187,Z2187⟩,Z3066⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4519 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1408 u83 83),Z5966,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2435,(R (R Z7747 u64 64) u104 104),Z2435,Z2435⟩,Z3382⟩,⟨⟨(R Z533 u12 12),(R Z4859 u102 102),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1580 93),Z6542,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2646,Z3674⟩,⟨⟨Z958,(R (R Z4969 u12 12) u76 76),Z958,Z958⟩,⟨Z1858,(R Z6854 u99 99),Z1858,Z1858⟩,Z2841,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4175 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1220 24),Z5313,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2242,(R Z7544 u104 104),Z2242,Z2242⟩,Z3195⟩,⟨⟨(R u103 Z335 103),(R Z4608 u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1438 u12 12),Z6038,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2508 113),(R Z7785 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1651 80),(R Z6606 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2679 u124 124),Z3733⟩,⟨⟨(R u24 Z1007 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1943,Z6996,Z1943,Z1943⟩,(R (R Z2890 u88 88) u104 104),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4064 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1108 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2053 u39 39),(R (R Z7144 u64 64) u99 99),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2978⟩,⟨⟨Z186,Z4319,Z186,Z186⟩,⟨Z1329,(R Z5476 u102 102),Z1329,Z1329⟩,⟨(R u45 Z2302 45),(R (R Z7617 u64 64) u83 83),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3305⟩,⟨⟨Z406,(R (R Z4737 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1493 93),Z6194,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3566⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4937 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R Z1761 u102 102),(R Z6747 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2773,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1152 24),(R (R Z5043 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2173,(R Z7370 u104 104),Z2173,Z2173⟩,(R u127 Z3038 127)⟩,⟨⟨Z255,(R Z4388 u102 102),Z255,Z255⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R (R Z7733 u99 99) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4789,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z6418 u83 83) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2578 49),Z3635⟩,⟨⟨Z907,(R (R Z4955 u12 12) u76 76),Z907,Z907⟩,⟨Z1827,(R Z6831 u104 104),Z1827,Z1827⟩,(R u103 Z2819 103),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1208 24),(R Z5100 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2198,(R Z7522 u99 99),Z2198,Z2198⟩,(R Z3073 u64 64)⟩,⟨⟨Z308,Z4539,Z308,Z308⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7753 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3413⟩,⟨⟨Z550,Z4887,Z550,Z550⟩,⟨(R u93 Z1590 93),Z6562,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2652,Z3689⟩,⟨⟨Z989,(R (R Z4974 u12 12) u76 76),Z989,Z989⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z6862 u64 64) u104 104),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u24 Z2850 24),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4200,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z5333,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,(R Z7565 u64 64),Z2253,Z2253⟩,(R Z3207 u125 125)⟩,⟨⟨(R u103 Z346 103),Z4656,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1450,Z6062,Z1450,Z1450⟩,⟨(R u113 Z2513 113),(R Z7799 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6630,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2705,Z3741⟩,⟨⟨Z1031,(R (R Z4995 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1949,(R (R Z7008 u64 64) u99 99),Z1949,Z1949⟩,(R u49 Z2895 49),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4071 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R (R Z5022 u12 12) u76 76) u102 102),Z1131,Z1131⟩,⟨(R u109 Z2116 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2990⟩,⟨⟨(R Z191 u76 76),(R Z4336 u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1344,Z5528,Z1344,Z1344⟩,⟨(R u109 Z2314 109),(R Z7689 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u65 Z434 65),(R (R Z4741 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6278,Z1500,Z1500⟩,(R u113 Z2550 113),Z3589⟩,⟨⟨Z830,(R (R Z4941 u12 12) u76 76),Z830,Z830⟩,⟨(R Z1788 u39 39),Z6795,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2782,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4095 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1167,Z1167⟩,⟨Z2177,(R (R Z7493 u83 83) u104 104),Z2177,Z2177⟩,(R u127 Z3044 127)⟩,⟨⟨Z263,Z4442,Z263,Z263⟩,⟨Z1383,(R Z5800 u102 102),Z1383,Z1383⟩,⟨(R u45 Z2339 45),(R Z7737 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3353⟩,⟨⟨(R Z510 u78 78),(R Z4804 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1552 u78 78),(R Z6438 u83 83),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2589 49),Z3642⟩,⟨⟨Z925,(R (R Z4960 u12 12) u76 76),Z925,Z925⟩,⟨Z1831,Z6841,Z1831,Z1831⟩,(R u127 (R u103 Z2827 103) 127),Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4114 u12 12) u76 76),Z88,Z88⟩,⟨(R u24 Z1212 24),(R (R Z5158 u78 78) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2218,(R Z7532 u99 99),Z2218,Z2218⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z323 u39 39),Z4576,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1418,Z6006,Z1418,Z1418⟩,⟨(R u80 Z2477 80),(R (R Z7770 u99 99) u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3427⟩,⟨⟨Z556,(R (R (R Z4905 u12 12) u76 76) u78 78),Z556,Z556⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6578 u99 99),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2661,Z3710⟩,⟨⟨(R u24 Z996 24),(R (R Z4979 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z6948,Z1871,Z1871⟩,(R u24 Z2859 24),Z3998⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4220 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1287 93),(R Z5373 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2265 u12 12),(R (R Z7589 u83 83) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z357,Z4680,Z357,Z357⟩,⟨(R u29 Z1471 29),Z6078,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2517 113),(R Z7803 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩,⟨⟨Z724,(R (R Z4923 u12 12) u76 76),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2720 113),Z3760⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R (R Z4999 u12 12) u76 76) u124 124),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z7017,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u113 Z2934 113),(R Z4040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4075 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,(R Z7207 u104 104),Z2150,Z2150⟩,(R Z2994 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z4358 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z5577,Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R Z7698 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩,⟨⟨Z465,(R (R Z4746 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1504 29),(R Z6370 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2554 113),Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4946 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,(R Z6805 u64 64),Z1819,Z1819⟩,(R Z2786 u102 102),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4100 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R (R Z5054 u12 12) u76 76) u124 124),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2183,(R Z7498 u83 83),Z2183,Z2183⟩,Z3056⟩,⟨⟨Z276,(R Z4458 u124 124),Z276,Z276⟩,⟨Z1396,(R Z5857 u124 124),Z1396,Z1396⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7743 u104 104),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3372⟩,⟨⟨Z525,Z4831,Z525,Z525⟩,⟨(R u29 Z1556 29),(R Z6502 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z3651⟩,⟨⟨Z932,(R (R Z4964 u12 12) u76 76),Z932,Z932⟩,⟨Z1835,(R Z6849 u99 99),Z1835,Z1835⟩,(R u127 Z2831 127),(R (R Z3899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4134 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),Z5204,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z7540 u104 104),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨Z331,(R Z4599 u102 102),Z331,Z331⟩,⟨Z1428,Z6022,Z1428,Z1428⟩,⟨(R u49 Z2491 49),(R Z7776 u99 99),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3454⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4909 u12 12) u76 76) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1638 80),(R Z6594 u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2673,Z3719⟩,⟨⟨(R u24 Z1000 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1934,Z6987,Z1934,Z1934⟩,Z2871,Z4010⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4239,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1307,Z5404,Z1307,Z1307⟩,⟨Z2273,(R (R Z7598 u83 83) u99 99),Z2273,Z2273⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z366,(R Z4712 u124 124),Z366,Z366⟩,⟨(R u29 Z1483 29),Z6094,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2521 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R Z748 u16 16),(R (R Z4927 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z6694,Z1736,Z1736⟩,Z2748,Z3764⟩,⟨⟨(R u29 Z1057 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2042,(R Z7087 u104 104),Z2042,Z2042⟩,Z2947,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22896 ok22896)
