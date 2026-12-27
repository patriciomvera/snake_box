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
private def s29030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 116559775957036) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 1044920334828765192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 882783598196326414) (lf 1908841) (lf 1908841))) (node (node (lf 9740061023700435124228) (lf 10939924496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433769) (lf 6420241643651337650206) (lf 1433769) (lf 1433769)) (node (lf 53331750395977) (lf 1130531060825522212) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 747687701855387684) (lf 1958125) (lf 1958125))) (node (node (lf 1224988445433233416) (lf 900812295390167080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 9371810772940340330536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 138005219033168) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862694456) (lf 108857020432440) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10551816850382935736334) (lf 7527055287578597376016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 9298077846437966217268) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 1044909887320621064) (lf 17248821471) (lf 17248821471)) (node (lf 3408145) (lf 1108013059601662032) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 105565196386356) (lf 15637749925) (lf 15637749925)) (node (lf 57730333810761) (lf 1130531059214909452) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 9002758786880050085908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 11543085091) (lf 13490266249) (lf 13490266249)) (node (lf 7717969971) (lf 7379562407478526738462) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 90165859713060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 864790088998453300) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 7084360466799689891884) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 140754334580840) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 17180590136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 9371765723749927010320) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 7822320312737077985344) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 738667308461096972) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1153056760107286632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 109964048269376) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 1130485979774369812) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 9003056024455457079316) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 9371954882630858309662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 138005219033144) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1103514964915290292) (lf 1044926379994841126) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 9298122878036193493036) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 6124958618387998687240) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 107758045757508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692598437) (lf 9298167898639304491024) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943860034904130) (lf 8265060189303468556360) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1107962482066391052) (lf 15906709733) (lf 15906709733)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 85222217941014) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 882787995705966614) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 7822230227550390878248) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 108862053744710) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365782) (lf 1107976775717814310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980123837) (lf 8265042160611307880494) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 1153012773199069192) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 1098987168514834502) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 95668786282536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 129752774959212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 9076842996352382992396) (lf 7449927751) (lf 7449927751)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 139649520484396) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 1130537656016338952) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 1044913185855504398) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152083120300038) (lf 819744752043212816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417385) (lf 9371720695450234617886) (lf 1417385) (lf 1417385)) (node (lf 1513262256791060552) (lf 137999849816102) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248919785) (lf 1153012775078117412) (lf 17248919785) (lf 17248919785))) (node (node (lf 79724190736521) (lf 963877533915988008) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 8265042157312772997160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 129752774836312) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 1107994367903711288) (lf 2072827) (lf 2072827))) (node (node (lf 10671546511) (lf 6715425569931664982032) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 9298167918430513791028) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1107960283043397640) (lf 827427) (lf 827427)) (node (lf 3178773) (lf 1062977062656868440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 1130538755796418572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 59930564993069) (lf 1044916484390191124) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 9371810767442782191646) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 138001997414456) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 1098968476817227812) (lf 7852433461) (lf 7852433461))) (node (node (lf 1243022085866012676) (lf 1135007172595253302) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 1099008059235991608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 9298023783451228373008) (lf 1368227) (lf 1368227)) (node (lf 2105537) (lf 7822338327135587500096) (lf 2105537) (lf 2105537)) (node (lf 1990819) (lf 1153011673955860492) (lf 1990819) (lf 1990819)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (node (lf 15772246155) (lf 137998641856532) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 747680006884605974) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891648401546) (lf 13691543628) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 138001863278660) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800679) (lf 882796792335859750) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044239291965458) (lf 98965710602256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1152999579059339272) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 1044942872669519940) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 9298122893429356281928) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 8560172032700990390284) (lf 16443613413) (lf 16443613413)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 138552693194836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 1062934734277804054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 891795195497594902) (lf 2089199) (lf 2089199))) (node (node (lf 10671480971) (lf 16912449603) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 7379517376979811090472) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1130533262130511942) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 1153049059096592422) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026205551422750854) (lf 6641584550441164013584) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1135012671898681516) (lf 7379517383576880857140) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827031) (lf 140746615619592) (lf 1827031) (lf 1827031)) (node (lf 3449251) (lf 1098987168514900038) (lf 3449251) (lf 3449251))) (node (node (lf 127005875314855) (lf 109962437656616) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 1130481580922486792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 738668407972724750) (lf 6912794663) (lf 6912794663)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440740) (lf 109962840309806) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241449) (lf 9076842997451894620174) (lf 15638241449) (lf 15638241449))) (node (node (lf 13490004103) (lf 918841536031588368) (lf 13490004103) (lf 13490004103)) (node (lf 1384593) (lf 9371729702649489375262) (lf 1384593) (lf 1384593)) (node (lf 1513262256791027728) (lf 137999850078246) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140753462198504) (lf 90165859516452) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1187983) (lf 783720904101576748) (lf 1187983) (lf 1187983)) (node (lf 35737953558569) (lf 8265060171711282511912) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 138005219033176) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 130849266335800) (lf 2072701) (lf 2072701))) (node (node (lf 1302673) (lf 8264952072126085890064) (lf 1302673) (lf 1302673)) (node (lf 17114325151) (lf 8265006136212335362102) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1153052355618258952) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 140753058463832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 105565330604086) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130511268139532302) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 882786896731209748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9298077834343338311710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 127553751547960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 1153051257985663012) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1243039680132456452) (lf 918844288233209928) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 94905178124558540946620442) (lf 8265042159511796252716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1130538762775740532) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 140753863868472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 9371846788543219826704) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1153012773467504652) (lf 7047258181) (lf 7047258181)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 116561655005256) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 891795194289520662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25839664226315) (lf 14228414548) (lf 25839664226315) (lf 25839664226315)) (node (lf 846776247694688404) (lf 6715398561528040243240) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254295) (lf 1130531062973005892) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 8560181054193896308774) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282159251) (lf 112159850332176) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 738665109437841416) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1107993268392230980) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412490009117514285188) (lf 109961766567966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 8265105227498765598796) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1107962482066587660) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (node (lf 14966907023) (lf 90170355810340) (lf 14966907023) (lf 14966907023)) (node (lf 140203773485231) (lf 1107967979624726550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 10402594896) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986913337) (lf 107757508788280) (lf 7986913337) (lf 7986913337))) (node (node (lf 1220745) (lf 7822176171160722800656) (lf 1220745) (lf 1220745)) (node (lf 4362592287) (lf 7822284277342989189172) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 8560172030501967134728) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 127550328864848) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707362447522) (lf 138549740404776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503794375) (lf 85221278416904) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 747675607227482126) (lf 15638257831) (lf 15638257831)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 123156980039726) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8560027921910960783380) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 10940039198) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 8264952079822667284510) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 140748494667812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187977) (lf 1135002774548742190) (lf 1187977) (lf 1187977)) (node (lf 4362543157) (lf 9298113868637915480104) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 127550328864824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843345) (lf 7379517363785671557136) (lf 1843345) (lf 1843345)) (node (lf 1441187619047702584) (lf 7822338321638029361206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 666609716033650700) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 140753998102616) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 1062934733740933134) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726061) (lf 1062930883168305172) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217707533) (lf 13087719478) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 9371900839435329765406) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 130852286480440) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 882796790993584166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295408773) (lf 1008916278633300040) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 9298077842039919706156) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 630578720528236552) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 8560181070686570725444) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274378863047984037892) (lf 7896161305839299887120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 76971719983116) (lf 7315693605) (lf 7315693605)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 139651399532616) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1130537656821645332) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 1098960780235571222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750411) (lf 14362632278) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 9371729708147047514152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 1130537660042870852) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 140748629082150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429708439) (lf 138548129792016) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 747672308692598792) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124213952) (lf 1153051260133146692) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 30239724216359) (lf 123155906297886) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 9371909876321398472788) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 1098955282677694476) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 6346436652957855711262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855441318030) (lf 1130512369127571492) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1098960780235833366) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 129752774836304) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 1071964470836232248) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302683) (lf 7527046280379342618640) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 7822320306140008218676) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 8560181037701221892104) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 135247849783376) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 85221278613512) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 78071231610894) (lf 16577781959) (lf 16577781959)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 117659287601196) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 1130531058946473992) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274537) (lf 8560172033800502018062) (lf 7047274537) (lf 7047274537))) (node (node (lf 9740205138888510980100) (lf 9664225296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581231) (lf 7379472335485979164702) (lf 1581231) (lf 1581231)) (node (lf 44535388905489) (lf 1062939682415673380) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936169) (lf 747687704002871332) (lf 17248936169) (lf 17248936169))) (node (node (lf 1225023080250851340) (lf 918826693899681832) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161174) (lf 7527172394363048755240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332425) (lf 17181925456) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693417238545760312) (lf 108857557303352) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10551960982613777399830) (lf 7822203192758487072784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 1107960283043332104) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 140753326932048) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 109963242962996) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 1062934733606715404) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 882786895388934164) (lf 1941613) (lf 1941613))) (node (node (lf 7379454313395251101828) (lf 11544059948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92487031301390908245950482) (lf 7527136360068471586846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 107762541953080) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1044925280483409956) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 954870335466537012) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 8264952087519248678956) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1071986464089030764) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131196) (lf 1099005860212703288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 352291) (lf 7379562399781945344016) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 7896107289032050409536) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 738667310608580620) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1153056760375722092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 112163071557696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 738675560972320788) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1153055654958497812) (lf 15906676941) (lf 15906676941))) (node (node (lf 774698310208405636) (lf 13422362659) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337380) (lf 9372080983420424912926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 17180327963) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041811574325428) (lf 1098969576328593446) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371475) (lf 92368640737296) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 9371909854331165917228) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 639585917635510280) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 1044942872669454404) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063557) (lf 9372080975723843518480) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 9298077857433082495048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 140746884055052) (lf 16443580645) (lf 16443580645)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 139651667968076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990904631520952460) (lf 137998776074262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958123) (lf 882787996242837526) (lf 1958123) (lf 1958123))) (node (node (lf 10671497359) (lf 15033172035) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 8264952085320225423400) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 138001997561926) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365750) (lf 140748629147686) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118208171532435) (lf 7822131135164449013776) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 74772159856648) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 1107994367903793222) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 98967321215016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 698134917183275016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1153049057351761932) (lf 7449927719) (lf 7449927719)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 98967723868206) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1130538755527983112) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 1107963581578215438) (lf 15638257865) (lf 15638257865))) (node (node (lf 9740205152083120300036) (lf 864780748316999696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1581229) (lf 6715398556030482104350) (lf 1581229) (lf 1581229)) (node (lf 12396644407632368042000) (lf 1130511269750145062) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941737) (lf 882795691481956388) (lf 1941737) (lf 1941737))) (node (node (lf 9731956877) (lf 1008898686447255592) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 9298059825442386935848) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 138004547862616) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 5906235448) (lf 2089211) (lf 2089211))) (node (node (lf 12819095695) (lf 7084360451406527102992) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 7379562420672666271798) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 140746615881736) (lf 843811) (lf 843811)) (node (lf 3195157) (lf 1071984262045827160) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 140754333827084) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429645) (lf 1098959680723943444) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624254603) (lf 13087653934) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 16844980280) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 140748494929956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039678052057092) (lf 1135012670153392192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516123) (lf 8265006130714777223212) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1108015261108060268) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 1108015258624950328) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7896125303430559924288) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 747674507715854348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 138551351017536) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 137998642053140) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 747680007421476886) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 7895981175048344272936) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 107762542116932) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1153029267886997542) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238822162438) (lf 100065222246416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 7379517380278345973806) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 6124994647185017716744) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002305) (lf 1062957271447437380) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229436549) (lf 98966650126366) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9298167929425630068808) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 891789697939456012) (lf 15906676933) (lf 15906676933)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 139652204838996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097415308) (lf 1130538756467507222) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 8560181045397803286550) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 16913031292) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 7527091329569755938856) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 1130534361642156102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 1153051258119880742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237141) (lf 6715371526736136437776) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 7305793433487435923464) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 1107994367903858758) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 112161460944936) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 738675560167014408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 738668410120208398) (lf 16040927463) (lf 16040927463)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 112161863598126) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 1130494775330652172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 1153049057485979662) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731907717) (lf 954842291477438480) (lf 9731907717) (lf 9731907717)) (node (lf 1581201) (lf 7084360459103108497438) (lf 1581201) (lf 1581201)) (node (lf 12396644407632368042000) (lf 1044926383417786406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986913395) (lf 1044925280483213348) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 1135001675037114412) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 9298077839840896450600) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 17180876888) (lf 761883) (lf 761883)) (node (lf 14020088513050675347516) (lf 134148203872312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1581215) (lf 9297969740255699828752) (lf 1581215) (lf 1581215)) (node (lf 9371810785588483047582) (lf 9298023804341949300790) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 1153056753664835592) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 1108015258624950360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 109963377180726) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325892) (lf 1130512367651176462) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429720636300764741676) (lf 891794095985967124) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7896161313535881281566) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 138004279394360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 1153052357497307172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925139) (lf 954873083104755784) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 9298059827641410191404) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 140754334679156) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 140753998102584) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528357437477) (lf 7822338300747308433424) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 882782497342423052) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3309935) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 117661166649416) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1062934734143586324) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 82468741251094) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 17043571204103) (lf 14227767363) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098981675319574692) (lf 7084333443002902364200) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 1062957274601717828) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 91265371340838) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 116557896908816) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 738665111585325064) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249050817) (lf 140750642413636) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526037914533249156) (lf 112160789856286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 9298167931624653324364) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 140746884251660) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 12819226767) (lf 138553498501216) (lf 12819226767) (lf 12819226767)) (node (lf 16040648847) (lf 137999715598372) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 140747555340310) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 783713201077731358) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 9371765736944066543656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553853078) (lf 16845045840) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986815065) (lf 107758045659192) (lf 7986815065) (lf 7986815065))) (node (node (lf 10067542152) (lf 9297915697060171284496) (lf 10067542152) (lf 10067542152)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1153029265873731592) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 129749620555856) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 139649252048936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512007) (lf 137997836550152) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 747675608838094862) (lf 16577847527) (lf 16577847527)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745221) (lf 1130512367516958732) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 747678907372978196) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (node (lf 3557187603) (lf 9297969747952281223198) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 1130534359494672422) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 882795692824231972) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 9371909852132142661672) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 1130534363923857512) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 130849266401336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843393) (lf 7527091316375616405520) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 9076464693983683182604) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 9076861061328427384936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 127556839309448) (lf 1130533258372415502) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127639757) (lf 1044916484390453268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 12885426211) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 138004682096696) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 891803990382542886) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295670933) (lf 963882483530252364) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 9076428662987640897544) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388927) (lf 9002902928456405270596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414891845003001860) (lf 8265096187314162008080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1044912086343680012) (lf 7852564549) (lf 7852564549)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 116561923440716) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1130538756333289492) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 1107967979624529942) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961376916589078724614) (lf 14362001475) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098981675319459988) (lf 6715425583125804515368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151126) (lf 1130538759554515012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 1044926379995103270) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159239) (lf 139647641436176) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 9298023799943902789678) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7305658325498614562824) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 1153055658179723332) (lf 3195139) (lf 3195139))) (node (node (lf 25841275035655) (lf 138549069316126) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670172896167502018) (lf 9298167936022699835476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 1107962482066653196) (lf 7047274567) (lf 7047274567)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 11745468585) (lf 6715371534432717832222) (lf 11745468585) (lf 11745468585)) (node (lf 130856783528078) (lf 90170356072484) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718383) (lf 1107967979624792086) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898509) (lf 774711505823563816) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 7896071247040891846696) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 138004547862608) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 1098986069003108408) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269907) (lf 7822194185559232315408) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 7896107282434980642868) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 9076689871766028861448) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 17180590160) (lf 3162383) (lf 3162383))) (node (node (lf 31338833174565) (lf 105564659515436) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 137997836746760) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1044913185855307790) (lf 16577781927) (lf 16577781927)) (lf 3260743))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 123156845821996) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 1062934733338279944) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258153) (lf 891790796914212878) (lf 7047258153) (lf 7047258153))) (node (node (lf 79791760605864921497911300) (lf 13087408144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433745) (lf 7822194193255813709854) (lf 1433745) (lf 1433745)) (node (lf 53331750395921) (lf 140754334023716) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958121) (lf 8560036937906308562980) (lf 1958121) (lf 1958121))) (node (node (lf 1225023080250851336) (lf 918841537642201128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107986125593821334) (lf 7822320299542938452008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 127553751547992) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 1044943972181000248) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399822) (lf 9297942718657935556624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 9371900851529957670964) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 140746615816200) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490065) (lf 140753863868496) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 15637749897) (lf 112162266251316) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874249) (lf 1130533258238197772) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 81369229623316) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 7822284265248361283614) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 138001863180344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 140748494864420) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 1108013059601662008) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 417827) (lf 7527136352371890192400) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 8265042170506912530496) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 8560027917512914272268) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1153056760912593012) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 116561118134336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 1130494775867523092) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 747680005273993238) (lf 15906676909) (lf 15906676909))) (node (node (lf 918813498284261508) (lf 13422362691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 6715389554328785485864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 17181925432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 140748628885542) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 94567664025616) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 8559928836122088685576) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 1098986069003206724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229469349) (lf 92369580261406) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 882782498147827724) (lf 15638241477) (lf 15638241477)) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 117661971955796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062962225558880396) (lf 137998776336406) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 9076680872263355498518) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 9297969753449839362088) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1130531063107223622) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 8781695105466144456742) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782145171) (lf 9297870661063897497616) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 9298167915131978907694) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 74772696727560) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 140750776565830) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952352403462) (lf 100066832859176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1153055654421626892) (lf 7986798663) (lf 7986798663)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 100067235512366) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 140754333794312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257833) (lf 1044913185855569934) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907719) (lf 900809545336029200) (lf 9731907719) (lf 9731907719)) (node (lf 1417361) (lf 7379481342685233922078) (lf 1417361) (lf 1417361)) (node (lf 1513254010118275088) (lf 1130512369261789222) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2105581) (lf 891802890870915108) (lf 2105581) (lf 2105581))) (node (node (lf 9731956877) (lf 1134999476013858856) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 7822338313941447966760) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 138004682096728) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 127550328799288) (lf 2056435) (lf 2056435))) (node (node (lf 14966841503) (lf 7527082309176361648144) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 7527136373262611120182) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 1099005860212703320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 138550545711156) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1130494775464869902) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 1107966880112902164) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476787339) (lf 12080021539) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7822338308443889827870) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 10402594872) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 9003056033251550101540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039680132456466) (lf 1144019866924638272) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007679) (lf 9371810775139363586092) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 140753327317100) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529086) (lf 140753326932024) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 747674509326467084) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 139650862661696) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921925) (lf 137998642118676) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 8560036930209727168534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 13691805772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 138001863344196) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 891803991053746214) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044239291965446) (lf 105562780467216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 1071964470836396100) (lf 17249067233) (lf 17249067233))) (node (node (lf 6641602578041397330052) (lf 100066161770526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 9298113888429124780108) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 76971720179724) (lf 15906676901) (lf 15906676901)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 11745452175) (lf 123159664394326) (lf 11745452175) (lf 11745452175)) (node (lf 13624729743) (lf 747687708499165220) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 82469278318614) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911367) (lf 17046986878) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 7822239234749645635624) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1130538759688732742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913385) (lf 1153052357631524902) (lf 7986913385) (lf 7986913385))) (node (node (lf 10134659209) (lf 7379454313390888255504) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 882780299124572168) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 140750776631366) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 747682759421771784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 8560027918612425900046) (lf 16577798375) (lf 16577798375)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 116559910174766) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852101) (lf 76969572261900) (lf 48933703852101) (lf 48933703852101)) (node (lf 1049465172316979368) (lf 675621313334919188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92918464454789) (lf 963877532305375248) (lf 92918464454789) (lf 92918464454789)) (node (lf 864786797510852752) (lf 7527082316872943042590) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1062939679261130788) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 900815593925050414) (lf 9731940489) (lf 9731940489)) (node (lf 3825655849) (lf 9371864816135868874792) (lf 3825655849) (lf 3825655849)) (node (lf 1007711) (lf 17181925464) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675216444) (lf 135247849717816) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843359) (lf 9371756716550672252944) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 6124958620587021942796) (lf 1876163) (lf 1876163)) (node (lf 3293463) (lf 1108019656671527000) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 112162400469046) (lf 15771984011) (lf 15771984011)) (node (lf 110514207752328) (lf 85221681266702) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484331) (lf 8560181044298291658772) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740152582155) (lf 12215148598) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 8265096195010743402526) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 129752774836280) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1153055656032239652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408787) (lf 954873077803057219) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 9371846803936382615596) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 140754334695542) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 891820483728162884) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29140078338053) (lf 9298077826646756917264) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 9371900858127027437632) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 891789696731381772) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 123158724870216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1130533258775068692) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 82469278122006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25839664226311) (lf 14228676692) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098981675319574676) (lf 7895990182247599030312) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1044926379995037734) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546503) (lf 117657408552976) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 8707908145663846449220) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113556504708) (lf 116558836432926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1044912086343942156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 139653010145376) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528134) (lf 882795697320525860) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 1044917583902081046) (lf 17114718439) (lf 17114718439))) (node (node (lf 6420178585566483398790) (lf 900809546275553310) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407757334) (lf 7379562412976084877352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 127553751547984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815033) (lf 1044942872669356088) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269787) (lf 9371702673355143708688) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9298023803242437673012) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 891787498379329544) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 130849266401360) (lf 3227913) (lf 3227913))) (node (node (lf 8486322021408760414342) (lf 95669054717996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 1130511267736879112) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 882783596854050830) (lf 16040911047) (lf 16040911047)) (lf 3162439)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 139649654702126) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 85221547048972) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 747678907909849108) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342585993) (lf 13087522846) (lf 11342585993) (lf 11342585993)) (node (lf 7717953587) (lf 7084369466302363254814) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 1130537658029604902) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 891802892078989348) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 9298167911833444024360) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 134148203937848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123158188507280) (lf 7822239221555506102288) (lf 123158188507280) (lf 123158188507280)) (node (lf 175926223028284) (lf 9371909859828724056118) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 675616915288408076) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 9076897090125446414440) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 138550679928886) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 140747891392526) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1098959680724205588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 12886237248) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 9371909846634584522782) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 138005084799032) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 91264834273318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283269) (lf 1008918477656555596) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1152998479547695112) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 9076689904751377694788) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 9298113855443775946768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 9372081002112122585152) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1062926485121597452) (lf 7852564517) (lf 7852564517)) (lf 3440941))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 117661435084876) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 738675561106538518) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648386740300103782) (lf 140747555143702) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9961448974183116652550) (lf 14362894422) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 7084360464600666636328) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 140754334285892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 1062940778773020710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642887) (lf 6641539514444890226704) (lf 14429642887) (lf 14429642887)) (node (lf 8389107757) (lf 9371810776238875213870) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 747672310840082440) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 108857557385286) (lf 3219847) (lf 3219847))) (node (node (lf 56628003282983) (lf 139648580960286) (lf 56628003282983) (lf 56628003282983)) (node (lf 7822338331541218279556) (lf 9372081013107238862932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 140746884317196) (lf 7047274535) (lf 7047274535)) (lf 3408193))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433773) (lf 7084306415907579953182) (lf 1433773) (lf 1433773)) (node (lf 130856783495310) (lf 137999715860516) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040960233) (lf 140747555405846) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898505) (lf 783718705078321192) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 8265006128515753967656) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 138004682096720) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 1107993268392067128) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269899) (lf 9371720687753653223440) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 9298059832039456702516) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 1153030365385375752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 1062977062656868432) (lf 3244303) (lf 3244303))) (node (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 85221278679048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1107963581578018830) (lf 15503777959) (lf 15503777959)) (lf 3293511))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 138550008840236) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1130534357481406472) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 78071231807502) (lf 7047028777) (lf 7047028777))) (node (node (lf 9740205152082650513412) (lf 878297594512916496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953428137) (lf 7895981169550786134046) (lf 12953428137) (lf 12953428137)) (node (lf 53331750363153) (lf 91269867438118) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105583) (lf 9002758795676143108132) (lf 2105583) (lf 2105583))) (node (node (lf 1225023080250834952) (lf 954870334661230632) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220062870) (lf 7896107275837910876200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 138004279394392) (lf 5973385289) (lf 5973385289)) (node (lf 1040507) (lf 1098987168514752568) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572064459407374) (lf 9371729694952907980816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1044909887320686600) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 140753998102608) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 116560312827956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 1130537656284774412) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478765) (lf 81369766494228) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 108862053597240) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1044925280483475492) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 900819985864613942) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1099008061853302892) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 140753058463800) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 7822284257551779889168) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 9371846814931498893376) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 9076536751577721241612) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 117660629778496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663115) (lf 85222083723284) (lf 1663115) (lf 1663115)) (node (lf 16980484301) (lf 7305658333195195957270) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 13423370312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 7084324435803647606824) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1130512371275055172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800691) (lf 882796791798988838) (lf 8523800691) (lf 8523800691))) (node (node (lf 10256777031044682629126) (lf 95667175669776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 9076437670186895654920) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 140750642348100) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 7896161336625625464904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 882782498684698636) (lf 15638241445) (lf 15638241445)) (lf 3277107))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 11142328842320922066958) (lf 123159530176596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1062970472097464460) (lf 1130531059885998102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958119) (lf 891795194960723990) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 16912769148) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 7084369471799921393704) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1062958374113345606) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 9003056034351061729318) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 9371657637358869921808) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 9371954891426951331886) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1044909887320424456) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 1044943972181147718) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 698136016694919176) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 675618014800035854) (lf 7986798631) (lf 7986798631)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 105564793733166) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333745223) (lf 698136016963354636) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 1107963581578280974) (lf 15638241481) (lf 15638241481))) (node (node (lf 11342520455) (lf 900827137522073616) (lf 11342520455) (lf 11342520455)) (node (lf 1581225) (lf 8264925058224903012382) (lf 1581225) (lf 1581225)) (node (lf 1513262256791060496) (lf 137999850012710) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2105577) (lf 90165322645540) (lf 2105577) (lf 2105577))) (node (node (lf 9731956873) (lf 1144006675268616232) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 7896125290236420390952) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 138005084799064) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 129749620490296) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140077751713934) (lf 7822230214356251344912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 7822284278442500816950) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 1108013059601662040) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 139650057355316) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 137998239203342) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930162339885) (lf 882786896194338836) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 16845045816) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1153049058962374692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 918844286085726280) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 140754334613612) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 1108019656671526968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 9298059812248247402512) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 9076545758776975998988) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218149) (lf 112163608428616) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710733) (lf 1044920335634071572) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 882787994900561942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9371720700947792756776) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1044942876092203076) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 891803991590617126) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 9371765740242601426990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 6125057697579801018376) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 1098986069003272260) (lf 17249067201) (lf 17249067201))) (node (node (lf 8412526040113757855906) (lf 105563719991326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 9371900864724097204300) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1044912086343876620) (lf 16443547845) (lf 16443547845)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 138552827412566) (lf 11745419407) (lf 11745419407)) (node (lf 16040845511) (lf 1130494776941264932) (lf 16040845511) (lf 16040845511)) (node (lf 17114718443) (lf 1044917583902015510) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 17046683715) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 7896026211044618059816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 140754334302278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913369) (lf 891820483057057848) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237129) (lf 7527028265980833103888) (lf 1237129) (lf 1237129)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 882780299661443080) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 9003056051943247773766) (lf 3383707) (lf 3383707))) (node (node (lf 6715398561535624495238) (lf 123156577386536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430052551) (lf 1130494775062216712) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 1153011674090078222) (lf 15638257863) (lf 15638257863)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 117659421818926) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 137998104985612) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 6125057704176870785044) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 1134986279256612880) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1098968476816965668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 918829992434565166) (lf 1187981) (lf 1187981)) (node (lf 35737953542185) (lf 7896161319033439420456) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 1062977065811017832) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 17180524600) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1581201) (lf 7084369458605781860368) (lf 1581201) (lf 1581201)) (node (lf 1441187619047702584) (lf 8265042165009354391606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 639588116658765836) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 140753863868504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 116560447045686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1130531059349127182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 81369766690836) (lf 15906726093) (lf 15906726093))) (node (node (lf 24740152582149) (lf 12214362166) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987412517) (lf 9298113863140357341214) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 138004547862584) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 1153056755543883812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12147925125) (lf 963880284506996808) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 630578718380752904) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953183) (lf 891820484265033796) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894341157) (lf 9371864802941729341456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 76971183112204) (lf 7315693637) (lf 7315693637)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1130534358286712852) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1044917583901818902) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098977826827436180) (lf 8264925063722461151272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1130534361507938372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 1062940778772955174) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282224791) (lf 123154966773776) (lf 12282224791) (lf 12282224791)) (node (lf 8389140541) (lf 7896071250339426730030) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1153011673687425032) (lf 6510338135) (lf 6510338135)) (node (lf 17248821441) (lf 9003056050843736145988) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9298122900026426048596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1062926485121859596) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 891802896575283236) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203773452463) (lf 1062931982679998486) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 900827138461597726) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 7527136365566029725736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 138004279394384) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 1062957271447273528) (lf 7986683961) (lf 7986683961))) (node (node (lf 253979) (lf 7379472327789397770256) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 891787498916200456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 134148203937872) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1130512367248523272) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 78070694739982) (lf 16040911015) (lf 16040911015)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 100067638165556) (lf 11342749833) (lf 11342749833)) (node (lf 57729259970569) (lf 137998105182220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 8560036929110215540756) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490069641) (lf 11275624488) (lf 13490069641) (lf 13490069641)) (node (lf 3691405331) (lf 8264961087021922041886) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 8560181053094384680996) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 864790095440904244) (lf 3422740499) (lf 3422740499)) (node (lf 516157) (lf 9371954888128416448552) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 135247849783352) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 7527172407557188288576) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 6125057699778824273932) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1153055660595642472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 139650191573046) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679563) (lf 140754333843470) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 140747421188116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 12885450816) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 135250333057080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513849524) (lf 91265371144230) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 963886881576763476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 6051171642093026263048) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 1153030369411907652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 9371900831738748370960) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 7822338331533634011208) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 1098955282677432332) (lf 6778560549) (lf 6778560549)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 123158993305676) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 7305793441184017317910) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731956875) (lf 15033172003) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 7379508369780556333096) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 138001997496390) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 1098969576328855590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429905047) (lf 7084261372214724771856) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 7527172397661583638574) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 1044943972181082182) (lf 3260675) (lf 3260675))) (node (node (lf 88858040197222780681601030) (lf 94569274638376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 9372081019704308629600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 9003056020057410568204) (lf 7986864231) (lf 7986864231)) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953444521) (lf 8264898036627138740254) (lf 12953444521) (lf 12953444521)) (node (lf 1071978770662473870) (lf 1044925283906158628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248936173) (lf 9003056025554968707094) (lf 17248936173) (lf 17248936173))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 9298023796645367906344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 138005084799056) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 140750642249784) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302559) (lf 7084333429808762830864) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8265060178308352278580) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401323098192) (lf 74772696924168) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375377) (lf 1099005860212703312) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 137997836812296) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 140747018272782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p29030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb42dd4ea58d1e3a92858c1a10bd2078a82ac1a105c241540444ea18ffa42bc0f045e5875a179426683ea9d1f21843b8808684a33a8437f8e8e84970944125834ea15f20943d950ad8a4e1182855c3e9215340fc42050a78b421aea2ddc3ab0b7612a41e243e7875a0f9a823c3ad0ff60f9a279c3b5085a411a278c4f10a4a13ca852c49909dd428e34b85cf0b55428625583c4a13342640a54fc187663f0284fc0550296000c043509d805a021a84dc2ed0f5d426684887faa12f20943bb43078bf201ac1fe4305860a0cf41835035833e40d284ac6bb05521afa3d7c1a121291df63d788570ef942562ee805f03c5424e0d0811d05c2078c0a587b1212321443c942db838604f416bc2db066a0b5a847c1770e0e15641bf872f1f5e060a846c56907de13aa7f7c0771fdd422e0ac856d09dd42262b786690e793fee1c78ffa96432c945ba835d16412c961ab835306aa2c92843c5210a360e2c3a05085834e01140e6508386e2156c81146c3887e11da35fc6c30b261afa840c7050a8a02e48138631048a21b643687bf90aa1efa83fc6a70d522eca83ec47d08ea02bc07a507b845209a283cc5d303a941de25b8536a0eb02a406150738d2e1af27dfc6970b9e1af26efc38705fd36fe8398fbf1bbe3dc20dcc1b91b7236ec37c8dbe9f7f41cc7864ddf8dfa3dfa6ecc2690e0e3efa423c7d9108d06e60dc8dd90df637520dcc6ff0dfa377a018c19f006208f40dc5073a0e63ddc37d8f0aa0e71bfc37c8f12a0e302a407a40c78152031a374c70b0e121d62372c6e50b361ba2837c1a903ef17ec0fb506d8766151c2a483e28f9f21743e7506b8be61cd437150698dc61b8417e84eca0cf02a4062506582fa0312831c49b0d4108b60d5822d0045418617181e2a0bf005c2d5505d8bd20fa61d683e89f2b3e5437d86f91e3d3e5679786ff1f29416e1d6806307d5416637886ef1e31415e0d485f70b5541560f190538f561dc2828c56508ed413e82789930d4a263a827c6a70d5226f23d2c0850f4a218c3b9504da07e200a825c7f510c21dc2439c87310ea2022824c42508162fda406c4b110d62174406504780820f82822c5ab0e1a1a6c29b4fe986621f6c43a87d0837b067c7f481bca0872d2c1cd486786de0e623b3c8670ece20a42bc485b90d61c043b4c76910b541061ab871287870eac1e1503f90c21fd281ec2e315d140ee0cf81b88e271c1438950378e1a40da81cc3ab0b62105c1e150378d3214da81ac2b90b6600d40dd50338d6e1c92818c1590ada063a066c57307221d0a064c0c900160332817c4850205408e8118578a05b15341e48462a0571c2c2b586dd0e8138361b78e0ca0531acc35685aaa04f0d743188716a04b15ec811c39d204320bc41887e2a03f14ec2818576a03b0e143a144db89b6204c3cd47278aa21c9a80dc4450e1e15bc3378743067e188280cc7090e4a1c9c34b85c90b551d7602583dc8eb7001c3ae875a9d9b15ec3988e539f5a209a724c38f0e8938162e283da9bfb16cc0dc4de787161cfa3c7cdfd01fe015402b805300a239246f38e111cde394c37f8e6c8ec71d8c3c74dfd81fe015c02c80531bfa3814766826f00a2384480c4f81896a12e429b4f158aea0672708c1a90be2086c0f94dfd9bfa03fc02b8ebd1da61bfc76a868f1db1383e15283009c1b0d5c1ce4dfd9bfa0bf407f80531c1a37dc70586f71c0d38362fe81a900a209bc0f9821b1c1338247858f0d0de63c52704ce091ee21bdc7c04e098dfe1bd47bc4dfd8bfa06a407f805300a23fe470481f49bf337e47088e0f0dfe37f26fcd01b1c1a1bd46fc501b8dee1bcc6fd47458e161d1280ccf5f1e021bfc7ae50178766069c0268022a02b0b24166834ea027153429b4e0984de381c7048df68f17218c3c550118ba601341ef47f1904a1fc2807c8630f49382610d86ff1c1102c60be80b0a01b03dc0ce412b90c61e2c095481b90a2206a6f3cde704de3922800c549087e118a3cbd0010f2d1dbe3cb876f104e15ea805c53f14ad402638581f70bee17ec3a250078bf607d2802c1a903ed400e0ca89cea00321d44134fff826a04e40114ffd8a9a13027fdc70b0ade19ec3a14ff9835217f40fb478d90a21e32424c85710913fde2a58a609feb1a5c35d4ff38e121c9a7f8c8630fd53fbe2fe81f49fdb212442b87ec901f21d440747bb90d21eea7f5cfb710512056418881490271da44094fe98fe220943d444698aa211a27f3c7eb10c6206239fc70b0e7d3f963f5886310853f8e1b9837d16a13f86353835b0e293f7e3e5885d10d53f762c786e29fb717cc3714fd99f5a21927ebc1ab035a0d3a7eac4430a6d3f4e38483670ca61ca27e1c36d1f851e167e283988ed71dac3c247c990d21f227e8c3b7077214da7e7c88f111a008a7e6c2a51f913f2e1ab8a569f9308ac1b1834e9f8f1c1418c86a707321c4c7e2cfb70fb92d2e1b7836d16953f0e14c82f09f83173c1f047a38f461eae43087aa8fcb21fc1cc876d8eda1f927dfc7311f7b21ec3e1c8550f851f0643a87c09f7712642614fb98386089a7dbc86910cd3ed60bb8371073a06147d9c7db1f6321d43cb4faf90fa1e7e418879e9f5b21d443948358b1a210443088349f570e741d0c87310ea1f6a1cfc3a1063e0e7a7d4c1770ab60dc40c1457f888211822bec57f0a1a15f27d3c44508e9) (ReplayFast.packedGroup 6 0x3f4130808520a607828b2c42b07bd458e2fe81f29f471a3c7d1516187863f94304515f8a3613ba8aec13b1f75456e0a98124a2b3171c0e851578932214a8aac54d21c1454e25583c4a2a3133c20483eaa29f07d40f981d31f9a07428a6c5d303a1452e12681d0a29300fc0e651478ad243028a2c56909d5450e0358f9b885e028a795cf2b1f354506020843101453e4e12680c29e573e4c37f8f2aa00b177410281e088d7015c10290d488cb119428f846a84ef09dc2fb9004a27f09dc7f7513d8046058407a50f7a1ee40ca89dc389060544e6251869d024944de1d4819ca0ef018483b50c7904e15e2401c03308a6200a402c5790fa620a2401c48d100a200c7f8903f218d44d61f28478a2670a9416851318bf607ca897c2330b5544b6292852d08f544ae295853508ed44a625e83e2a24f15c40c7503988a240e2892d1030919448e21f8460a24321d486550c380be430a88fc5470981050e0a1875aa15342a41f4511d8a921182819c0332065446e2b88389031d446602091178b8a0f7a88ac7fb212242f2889c47b222310fc055c0ab0189443e1538124a19317b4864510d868a0bfa885c2ab02494426260852d08c5441e2558bbea20b08640349002a207201c3f651018f421462875c06921d543fe25e8fc0a1fb01ac6fe50fb8ae6063a63cc443016131de63b8c790a6d43e622983c2a18f431c1e150f79fca428a873c7db073542be85185b1006e210c7f883c4a14716c430450818bea0ff2834d04d0921416682e9055a15e42c2819c4532071409e2e583dea013149429684768efb0ccc18040dd81ba1df40f0500384e23fbe2fb81f290eb146c43a4fe18aca1b0a7e1c5fd07f937f62f783fc90eb147c23b48698bf641a225cc42d0971217610090548eef17843bb485786ba420242ac1a92011162602f858890a30ecc851483f80c63fba41ec6ed20b120ee0cf8dfc90731c1481348318e1240ca417c19b200506060bb8180830b05dc0c247198e0a1c620ddc19f03750f061d583c0878f0eac1e3482586163f0a0c3c177030d060e0bb818283cb06840f241df8342077a1f5c3ad07d507860d081e08e5b1c1c39647338e0e1cca397c7070e5d208e3828fe08e2b1c1438a43ed875a0fb238bc7050e2d1cc638387308fcf106c87347a18fce1e823c3c7e70f0d1f5641887d48fb320c441747658fb21d923bcc7d90ef11d8641287608ffb20943fe4795904a1e523dbc8550f6d1e0e42a87828f9721743e547d390d21f4a3afc8690ebd1f5e43a87d68f9b21d43e642a390a20a8a403c857100d163641f858c904320f42c6481f9076163240ec8390b19146641185188faf207428c47d5904214623e9c81f0a310cc63eb83308f8f1f54198475f8fa60cc2151c7c70545001e3af80068ec31d8400347658eca001a858c06321610c1e1da8306a0f3069c83c50638e1a418a018c5b9006142263859088a0bb018c82e503182f240c2393c7090e4d40d610490348ebb0ecc3ae501d8e164072702c3b31c093fde2a48ff6824b05ec09246a18e1a1a8211bc1ab046d1cf6385873c8e831c2c3a047438e161d0a0f9c1a903e507c60d481f083ab069c0ea41d3834e074a0e7c1a7039d07460d381d083df06a40f743dd87660f721f1c3b307c5188638786208e4b1c2439247238e121c8a390c7090e410ff61da83fc856306b415844a5877212920e6c1a70399063e0bc818e8e531c2439443df87660f7a1edc3b307b5401e0399006a1eb15bc431484d8bf2213285dc06f217540ae1c5902a819b1c2c0664ff980ee3fe2808c3b320213f4e2a88fd2a1e7053c01150f18bfa43be03481a9043209bc0f950ed8a3e11ea25cc041076a173c27983df097212d423e50eb8432028a874c10f01e9428620d90a0a1cf00dc85050478b96411a7e6c3871f991ed63ec87b4a187080c86150e581ea0a5483880ad21c71a3412a50e1887e119a803c1a905fa401a854d0a90c11437e29684f4a1bb15c486dc43f08e9202e434880aa1b3044407a50a1875616c485050d182fe067283bc3ad21a112ee25d9076878b0eac1e241e38342078a861c1a10bba430a750c365069d1dde0d0877704c23a82751c0f9010907de03981a905fa07da128c2511d45435e2ed83e8a1ab00a404350d381d6008a868c4cf07d542ae2ed90aa908f1de442386089d1f211c3bc48638cf63922272c4e51d1d11c62388536909b0ed403a84e907f920de32f858d109a218c41b509380be424a867c54d0985433611286149d9b156476648618232028a23ec43f0a6d11e623c852708f91dee430877a909f215c42747d190ea1f44198412f823a12ac01b812ea19715942c250c98d2e1b82863c58707d143161b282d09fdf0b8485844c983523fba262c4c50a3a13222f2c0630bc90f861d983e0a0c314b429384ea8fd71fac431806320c116262c4858721870b840f150478766011c82345e58bca42bc04450c1887e11ea044c1a1011142fe30b8632a17b04740a550bb84de3842857d0af0ff9411e22f83de9d1f137c29b48538ad214da3c9c79310a2411a3fad05d1d1e1fd23bbc5e107d119763bb88530cb942e643188370b1907d60d481f4a16f17bc21590b58b8a1852429c82510a541863fb905c8117068402b80898bce4182000c0890002022a752c3ab005a0f12751cea51d4542ce119834e8b77)) (q (ReplayFast.packedGroup 6 0x3e6c684827119a6148c298803d18a6037426091068917178c20b81ff21ed037601e8c5304e2334c2918531085e026c68b8d09098207fc916409582f605f491c4083812a14d429180b308ce020c602852b019e11dc1388cd308a603ec0bc83ff085e345c81987ed100e122c2ba8d2d0752307204ac5350a4602cc2338083180a14ac067847704e2334c229806b076a11ec06e8c9701f605ec0be8587004600fc6418d2b08a607fc20b8b03012a253a2c3c92f0d0a105c68b427180d6010491d842d0b2e0f7a06ec083180a033c29a852b220a11ea044c07708ed020e06785350a5611ec65a8089004e03ec053817b24ae020c0fc821504363a8c6418d170ee616cc7f8900f037645c42de90350566334c6938c53009612f409f408384e2014c8018c0f00e6339c63483ad0105022664b925324ae3a8c82980a701f6014c64b80dd1a46022463485870f5e34ae3428d168b0f0b8465a4089992e009c029925524ae3a8c3b987711fe240fc82e8ce70b0e1eac0f182dd0111161e2c385dd0bce345c695884d085643e4669525788463422044c771207e014c0bd817920ba339c03a816909d23cac0448cb481bb09842f180dca4ab325c929c201196949462b08184a1d305f40bc806521d1440e88183c2a49f16bc1028608a49b14d42958c0f08e930d67d9839a983b04640ce4c0f80ee458a5f3c7bf0fc12f8e5f38be301f203ec5fc4be397c603f460e4be797ce303c07f8c34a49705e40ce5249992e31a46738cb519f217a4206885ca48f133c82552458bd20fb2921c5952483165c011523f876a14ac291853102e205bc2608c4709da31846518ca7195a12ac49fc4cf127d48f61da8474a47705ec0be83b30082008a91cc1a7007e008a8c8c561232148de0af8172a4070124901478f804e1e3a91ac05907d548ce02c9231840e021a917c5990ca948b62558b0ca45712ac52d522987fe0002913c55b0f2d48961da847ea4470dc41cd48318a9e0d944185221827605ca90fc6370c8616aa90ec3b9076a13b290dc5cb0b9212fa90cc7cf0fbd187e387861f0a6d483e1e6843a8aff191c2a884990792483c25f857f2051485e24c84c0a4070b3c90152158c8218d42d548358d5e1ad42d5462f8ab2460c72985788c5318bc3148834a427166c2c786c0a3070de48c152118afa040c3c3c7871065483e30583f508654836296852709dd1e5e0c282478f2e15e2121c2470642090a905cfad1f620dfc8f081850cae033c23f50df8ad2437c23f5209893215a41f7908d09da1b140a0908ea40f15642ad8aa8a40b03841fd8478906b20d430451d386aa474a901c5d103a9480603883fc907314f48cb8838a3ff191c23051fd8e9a47ee33591faa3c71b748f14b6986320c4c5b4519f8632467a8fdc38f0e8547e643c872ea3ef0e8439751f58f82098a8f9c5fb03e147c629f8822a3df08a442b51ed894204928f5c3611fe547a603781eea3cf132423c51e5909a3f0c18051e382be0c0a8f0c37f0ac21cc215ac2b50fa1477e22380b0a3bb17340e847b98fa21ee412051db8ade40720e7c5cd039d3f7e7ef82c2a3b30cbc16151d7909a11e28eac1cf0ba2173439451838ab2460a8e9c2290489474631885450e31473e2a28838a39b075c362830483d707ac6ef51cb8ec220828e4c6d50db6471e32286390b55469e2ae91a6a38b0dcc397487386b61aac38a44b3892e13ec36584b310e61cba8e1c2a505a947062938466a37f172c1f051bd8faa21ba8ddc7850e2946e63628141060946de2b09184a36b0e647e28716a36704ec26151b18b9e0f7a8d7c1f11ff219d423c45f78bee07c28d6cfad0e6146ae24e812490bf1db442f51a99f6e1c528d3c6cb0e5d46963118716a34706fc16951a1893213b28cfc6a90e0146761fc85aaa337076417751998c923fca8cbc86f0fb215da8cac86d04812a361be837f1519464e27f857ca3230dfc3978faf0309463e43b8fb71045463624c84bea317150c3528714a3133f6438a44f9877a13e47a851878da21cba8c2c37923071b343974815902a21f28c0c5d1039d44fe02481cca1fb05043628302a05f171c0e74e47839e07342c7800903e5356e05c80d7030a40bc6a6c7830f39352e7238d4d00c601846a54d4d9c8e356c02f8d4c9c8f015402b80591c8d412e02b84110bd2021c82583eaa00b171c01f81d09d4310bc87e483b8d821aec1528ea084ef01bc13b47c78b6600ac3b98771201e1eac41d81bb200a0d6411487c68f1f1e3c04347c78bba015c80281e305320dd413487c30f8d405600580ad202a074a12fc06f227d09662d9802b0bba014c3b98771201e1eac41d81bb200a078c14c835904b2097c3e887b9048945fe21f83dea2a700a420e9152a2fb1f6c1ce4fa38ba63e8a8a7c5d3009a453a8bdc1f31f9a07d28bcc00903a11dee02485d1059e074a2c5c81109ad0f9e02383dc8287174c02683e281b708dc1a7408381061dcc3b8903f0ef60fa41f380db0b16050a751c02700a63a8a3c7c78f00013e8e02683e0908f009c2ec80ff108e0212795cfa31e5545de1309004a153176485450ff809643fa8b2c5c522c911c62368470a2eb042c83a4775900e1dd22dec2bb0b7945ce2df83c28b7b16f40dd51718b7e43e28b7c13b05a945b62208620a2d70a94181516988a604444b74ae985c22ba28b3c5e300ae) (ReplayFast.packedGroup 6 0x40526adc37b1ab5200e20088029f8701340614ecd8e0e3b327cdc56518850bd620282f48f8f085c3e347af88161eba7cac5dd249d3e4e20892329d47105c87b4d4d8716478a696c363234511ae213846a9a57010c8884d2780c24542691c05722ed0a8e0d282a298ff158463f4c7786f231da68bc565218134262b28c4e99f315248704ce7807245ca439c54310e516ee20e85ba99a70d748e84ccf86ae3f1a65ccf950dda1bd43798f1c98e315c463842538b9a094a48ac5cf122932d6026914c9963088c8024cad88624462653c0771f85325e026907899270dfc7d88fad0ac231fc0c186c5028213ba643d1d9047d320e438876d1c1931fe1bf872e98f7079c6ef4c778aba461a63ac355072d31c61c680f3031d31b623a85370bf2137c1fe4c698ab215e2630c74f203931762b7839101c61d148eb892298a7059c88d4c4f8a92161226dc4db03050ba67d687310e5a145c17487d0988f06146a68104988711ec28f8584987315e4611ce530e5d30762b983910e8130160ab838905fd2fc633480cc97db0d5c8c54b5196a211ea5f5c6530e4d2f863b7818496a341c40388474927f0e3c335873e92470e4487d42df86da08a41cb833105be098a22ecb5103b22e2a22cc03f043e020a129c04504a607521e2c45908ba14da17ac02d0b62176c04387730ee23fc481f83c509f648d2179c2f5064e0bca48ac04b225107d62fd81f490bb3a842b4842f0b8a13cc88c854d093211f2423c54d087e455a3e3c0690bf6453a3d7c06321511e961e4843a8eef114c4f5458780ca11da1a3c0630eed09c601c85bf2075044e00c905e812b0114089405380a61a2c04a4175809a020a04ac053012a09c41a381750f490d1e5f88347180109c604a81f90106122c0fc8009200609c2245c48b18022fb41018bf084e314ac29a827108f5122e24585868f4b32c41058c7082eb08340ba458799620814643448b841a08046494347841208345f541759802081c63f41138b9a094c0e8409582de05c43458095007e044c0ba8cb118fe07ec649417582ea08241018c6c82eb31c40ff8c86822700fc02081f902ea0d1c6308c47195a00248828cb90bb2010465180252142106c3f4903f20ee044c6534347807e082437f8c7a82eb0ce41a382d1189e32c463f82b9199e313c2918531098234142558a26812b07e40bd83390a460d1c298817d02ea313c658809505a231fc0fd82b9192606a4034923b0046333c2608d050956248a12cc433014505d60fc817b02fa02540ba820903fe321c0d48069247648fc01141758a6a05ec29585230a6205f462e8c4318e2080c63681a900d248ec01184c118ea0ed490e8c7b095624fc63b4113a20a14d4295916304de11ea04ac03f010502260bd817d2485020e12791dc80a733e429a852b0b0e11dc02985870a5614d423d86851a2e1084684405382fa05ec0418c230f4a011c1d9805300d6008c2168587187205e447a8113012a3f3c05180d704f62452029c08318461e9402383b30b0e30e40448c8317c205d4602802b01fa014c3e387af108e325c245808522ce09646958d22908f05ec0be81a900ee008a3d2c7a50f8f161c89547a58112320c66985bf0072148c29a84610b0e30e40418c2302fa1f1c07b8115180a106402987af010a1e943b982391fe2032c0218c5322a634223d7c1f90b0e022464185350a5607f464b80770f5d1f1e291853508c2334c2c38c390112320c0418c230a5602548328239001200ec60280fd0832014c3d281f903fa325c3d7d00308f51e962df80390f4a40ea2c3c5870106308c0868089190609d40328c0500de325c0fe8ce70106308c086827500ca30140448c83005601b463492471a1109d629a852b02fa05e407a827508e9161e0418c23021a02540be817900e209f407a40958a6a148c0be80c90186011c23040898106308c29a817b0a4605f40228089202e0252044c0890a6a14ac23b8083184601140be810d1f2503760678476812b118412680ca811301d4038806b180a01440418c230112093406e4089987203f463480950112325c1108d170bba217465a4095891602540358ce70812342204ac083184601140d3817b02fa405c01183b519a6100467340898a6a14ac04a806f0111037602285350a4605f4065914d08c102560418c23008a069c29a817b0a5605f401183b508ee020c611817d008a148c29a817b202e118408590648107020c61c80dd0b0e025464b821504e1025604a8c0524a6037404a8c0501fe020c61c85350a4602cc233817b02fa1ebc68b87c7202e08848b48cd28f8f015c0eb807100da49223d7c095180a03fc0138057010a1dcc7f880dd010630e429a85230166119c0bd817d0c0240cc6699017202201c421c40dd812a301401380ff01062f840ba8c8301ba345c212820b0b661ebc64b8057108e1f1c04247af810630e40be817900de09bc86c427184de01bc801924c81bb020c61c80dd2176325a06ecc8301ba334c2c38095180a07f41384587812a122e92b8c0484e302546028057004e03fc0418c39010a1dc481f82710222253a138c42b20ba339a06ec095180a009c07f8083187210648b887f321761de464b805703fa021204ac083187214d429180b308ce14ac03290e904ea09bc0878d23192e11d41da827119a6114c04a8c830916345c1128d09082a))) (q (q (ReplayFast.packedGroup 6 0x3ebe7d78182a3930e1c3ed8fb11f5a497c4ec856121fb31fc87e81829f9b15c43368fcca30f09dc12e80f7033a0dcc1ab839d0fb63eb451d8c77238229b2335c13b054e053a13bc25d050209dc12e91c9054a29d43358d4d24be0d5c4ec8371073a1f6c7d8856f14da157c0c280cf2182461a8e4ca7501ee0674335857324c647247e6c0f321810bc60b7892303390b9e33580cc84ef03dc12e92611f9a097407b819d06ae0dcc1ce87db1f5a1f747db827724ca0d8c1c682f105aa04cc47082e685e30d5c1c68373073a1f6c7d687dd1f6e09dc93281ad05e147060ac8c709f9b3f3453a51a59f6e46928d1c4571de13f3607b8fcd033945a628d91c09f9b0974115c67b045539769258fcc85e30a9c173c373073a1f6c7d68a3b11ca31dc5369255206109de35187150a1a461451d425d84ee097417382f099870e24602815703ae098c067912685e329d450c837306ae0e743ed8fb105b627641ab8373073a1f6c7d682a5071230140ab81d706061b143978555031e033c17842e79432097413b82e685d31c3c117834e85cf0dbc1ab839d0fb61f747d88fad1f6e29d4173927524ad0b9e1528389180a055c18186c50bf61cbc2aa850d031e1c5407786a31a5a07ca0c0c1771f621f040c087d084bb28645a68357073a1f6c7d8827714ea09744ec82db8ac245a212ec25d169a0d5c1ce87dd14761f6c13b8a7523461c1416d80cf0ae21f045028a5f0452430432b82e904c90b6e12e8277169a0d5c1ce8a7514761f6c3e687c10e221c143ac831305b61b346ff8cc304b606243e8826305ce3972936c0f7052948b69168104a4af49444ec425d84ba2862879c15521e5097670687dd1f6e495c12e51d987de10e212ed1d9169a09dc1ab8e0d0fba3edc1448a750fb63eb41b187110e0a1d649318cc324da0b5c16886a3052e1c543e8850d04ba1cc2936c24d1b8603ec78b51d994320a248ec526b80ca028a8ecc27714ea38343ed87cd0f822d349318a3b0d9a49ca636c22904810bce0b882d684ef19a413b42db9c1a1f6c3e082690452281213bc2db04ee0a946a682f3151e0d5c1ce8c6d1431475e2b7874298db1f6c7d8927685e70a94602815703ae248c067926c85e349ac502427785b61c44806836307160a9438581792252055c7eb86db0daa248c13b81bf1a5a0b440998137027649542ca86ba85b703dc159872b05e606742b9839122520b6c067818f109a033c23c42db947628648948b4d06ae0e743ed86c524e22d341ab839d0fba3edc3ed87cd0ae644a4385831323b227bc09d8c6d0e2a1a8c16d82d7034e04ec89486c5072215cc8a682f1029e49548eb818e829f053c8d542f1852e0a9c1788141124649560779254a4f70e5c93ccfb3030549c63e687c103b20c44938527793b245dc53652759432035c4ec421380fe181c1094c6d82f214e48b990c1087e03bc636425b865e096c17750d386f60612078c0f121a549260769248a4cb071c8d7c13705ad45de06b837b220d09de602815704ee07ca832d1e9235d0bce9328a2b14ea45dc0ce9065169a0d5c144839d0fb61f343e092630cd244a436289ef143228ec0ec919b05e60cbc0a08263019e248a832cb4d06ae0e743ee8fb723464192931c31d24c549ce51d89ef03b249c68cd832f04c549be1898a3aa4d31a8c38a521d8792485a8bbc35724de2a3c2b7866924d245dc1ce87dd1f6e468c5f68a5f14ce10fc5a8902ca2ef0e2c2b78669229a1d1415283570e160d8c7eb834f22ee08bc1ce911b0fba183c0e49163243949be1c582a5180a055c0eb89230606033c03786db03e60a24936ca05143249ae1b78e0d045247d68fa87daa4d305f429a847508f60fcc07a52678d760b527f6cfed0c654996515926106ae09f4502885714760db41ce87dd1f6e41968ec8a5f027641941e4854d1ffa1a8c29687130c461182931c31315e149860ce925f82ae31c2895c54d225549767d9839ca30f472418e9186a4b70f24232525985ae32d42624a8f86de0dc454752578276476292ac0e9004521560fb885504ef01bc491407384ee2154039818ea4a715bc3a0524f835216aa926c345066e0b4a924c0e7004548961db9224a4870aa4350523f85a60b5402481d0a47b1c5c13dd0f910e108ae1c79129045603cc638827b200e09e291cc4450c4148d62b9816b031d41e62a683c920f212fa0c0c26305ce0602919c8651f62061288dc6db223548b63b587e2a43b3edc8ec51e38a5a11d28eec5f90dcd47665f68a66a25f3f5c897834e953f0dc41b68a9ea3a301148ac4b4d86de2d328e4c39f0fba297c8d1cfb7239e28128c3cacd10ae2c428bbc6690ade0e2c8e48744a2e7151452f4b4d86da2d328b8c2a9069d45a606b8184a2c70f3c35c85d4a2a7164c2c786e6a2a3414c16c514f90921e9a8a6c3b72479452e34d85aaa27701a40f7512b87921182056c0ad046d44a62b983910e8919de33b85aaa2371b542d550a98a9a42a288cc49b097d09163188244a22308bc8b651078abe061287dc3710309215e1ab91cf10ae21c419490f98eda0e7287bc389069d4366022914aa1530f2489150a1828a157c0c150798a5a1182832c3c90276131282fc2a502ae0c0a82eccb503a200fc21d5053868a0952122c0b9048940ee13487c10fb5405633186670b554016152913a9f9f15a423d4fc782fa) (ReplayFast.packedGroup 6 0xb6c3cc87bb0ebe091414b8a5f05a606bc11f82410166188c232828f19693f1e1b9839c84b70dd47d687cd04b61f426ffc229047d37ce87084611be3011c83a42f785ee01f2673c45119cd334e2a6846090db0d74669886d0489350660784788f8b15c4860448b8bf21b8a17bc19305ee122c47088e50f89122e2458a190d6a0d7c94f8df104521c2407b87530e4e03241d1828f14ea276493a8a5f13de0b6c05c879d0f061f0c0808263040207f46cb8da122f23f1a3e2c74b2582476a17bc28f05ed122e94f8a0485ef064c245835f05ee0a941c082d11a821f140b582a5255e384c1814d4185ee0e046a047c585ee0e0493a848b06be0a941688a191be205ac95781d7181e1f126f8c37b06fa2b023e2c7c508f10bde17b8d5f870a350217bc48b1be247a450c8a3b13de076417b8171075249fa6acc0ad069d036e29980af088a036a3e2c65704d627643e28a750f3e0b6a17bc48b06be0b4415482971be228648f483a905ee28ec4f781d924fd353e2e485c30d210bde50c8a3b13de076407b806502de03d400580af014629d44ec82f725460fbc7ed84f085ef0bdc3688a6c8f9f35646a782091abd0bde1ba82db0f361f3c536814505ed37c693a8a19147627bc6f881f10be244ec1d48dfe9be3076418a8df09b2b11ec33385ab243e173c2304b1f8cc245b2245c1930746350458f80f70ba24a7c0e8800b001203d4167803f07460b2465a835f24ea122c0f9859b0b321aec11b8d45069e14c429184c09a8b14bc29084c089174a7c957830102be1a5c37090c90b3208dc4f7848b1a8a30bc1a74d4589163514616834e9a8b080c1008d44963f03dc2e8929f03a2002c00480f5007e01141d181ef163e35063a791d6963f2c7c50c9275147607646a04d4381fe350a6a0cd951be603fc6a04b1f963e2bc453f927325494b0e367849709b7157c26d52c18cde4b020f5c15b03d54b0633a8834a4af1b140a0925683eb13c403481f4a57f195c8f052bd8d96464295dc3f108f14ae68e392b7a47216aa95ac43f25454ace33d82789f5f0dfc2b08faf23c14ac623984f0a55f0a9417f52ada4aa449a39bc6e70e6e4682955c51b0a3e11fa954c68308f14a9e35d82d29f8f3f1c07a52a58d9a4642951c3ef254315a423a472d8e5a35828f1c56923c54a7e145807c9a7f34fc6a182091a89384e2fd806f03e537fe6a48e13041a37fa94ec5ed0dc54a6e03280a3001603d294cc55f06fe31dc0a28faea5270df48d3528ba4aa0a9c1a7528982de0c0a941c22f247149fe7628d61040e3a2203ec07d149147ce36287328bef17dc8f9873ea4ef01a4898407d872a01f28e9c29705b13f261c68fc8a30f059c1814e5d8ad20e2c36e86029a570e2c8eb47bf8bee1efa661d00909d91efe7fc91e908f11cb66ab81ff1b1918a61ab87148c0b1b743a246038cd21d12150c7bf0f390a7e28b872e84bb075c182420f8fb60e7a03ec0f704ba4984941807d04ba180c107425d80fa180c94180f704ba032450c829f24da07e45028373073a1f743dd8a5f0172474c47188df14761f6c7d6926f0d9a370c60a8db725361cb434784830542196c3148dba853f0dcc301839d0fb63ec416d87c1054a28144ec82291985097603e860325060dcc1ce87db0f823eb47d8825d0c0a0a9414f460586ca191c2a887290d6e1a8c3018373073a1f7c3b487db1f5a28ec9378a670d9a469c380872d0e5e29b428386570aaa10fc23a83ef14a9180e1aa8a04853f286450291a705b608a453689d9180a4a34629420f86e603dc8c340d58cae49fa068c16b18e101f613e82892506097472e807d25260dcc1cf87db1f623eb415283650e12286416d91a701a21abc35a928913b1034615283650e120b4c0e489d914da30141c49289206201bc2cd81f280fb0a249318649026e04cc1b2837301ee0e7c3ed8fad00fa469c51d86cd18fe1cbc39685550cae23944708a6d13b24954818833f04aa34ac23d407da4c60e7c3ed87cd0fc21edc7d68373035e286451d89ef24ee076436688df11c6034406a8211041e1cb48cd86050c0601f432c829e9cbb097438492991cba09741b29299054a0b440df82d50d6a1abc38480f725154a6613e828925314a6e3e68fad0e0e1f44366825b84b61cb294cd29904ba4a0c51d8a1924c60e7c3ed87cd06ca0dcc4f7929b05a20a5c366919aa53706bc931839f0fc21edc4f781d9041e49dc07e824d1b6d4a6612e928324c602cc3249053147628641cf81af0fc21edc93b80f913de076410752778fb60dcc93b89eea2db18dc8b651cb82760b5a829c36320a60b4230ec61d046d08ce1199238853f0a7c15091caa3c7478c27652978cde188294ac3ef086906060c085150309397607b8e5ca5270c744f752918abe3ed238ec71d1fa220d212ec25d14e54a3e7e8901890ab070c16b407390aa01cc89451d78cd2475a946c1d7019e098a945c19d251305e40ab8c0507120d3c18185fb045e044c0f94ffb8e8e3fea943c56f21814a1609b82d08e4f191c393528381ee4a0c0ce8bf114e94a0e12e8a730e8e29d2940c6570d8a44a293fc0cf218149f616c9011098949de3669270a4e72b5c06b8a7ea39305a40b95187873a1f6c7d68a3b18ee29b413bd1c1033904c6067812d87de11e2001c131000604b212ec25d06ae09dc1b99187054a47241ce525798fe)) (q (ReplayFast.packedGroup 6 0x10e07780f30cd244a41c881790d1e1a343a3856f0e16048c0b0828901364d4c039804308ca3e8c11384b905e5026e144870b0ade19a41c89129024617e4236809b085a0f2c1e68ff5051219a4951912901de03a4079839102f215bc8a682d9266e01cc2d085a9015a49548b882270596062489c42d987221b5416c924d044e2c7c92742d9834e085489e92ae8137119483a809b241d058633491290bf203cc1c881790d1a15bc8a6874f0e160a541b18fd702c20b642328fa304aa0d14117885105a50b660bc83631fae0304993824a82c305e4385839106c63f5c236866922521a342b7914d254605841e583cd2626495499b9349054e1a5c12482d882c305e41b18fd708ca37b40609326824717e423680ef02f215d42a98471269a1a6c1fe9337094a048c0b092af21de05ca4c0c9a5136a26049aac36f04f54d4e334856f1cba0e2c1fe86db0e890b6609982d8a6a313fc2828bb0a69f04cc09b80f0a69b137c238534b82b213b2558c53f0a7a2ac25d7c53f0c512a8e29f853d175d2a865518aa1090238229a4c74522e247725e1c48717854d1e3ec857a937326e41f789ad8a0a14244d649b989fe14144dc53458b36163c35d52a7834e06b495353438a3e11d213dc35704f618a29a0c6070e054cfe27f8abaa6730dc41b79338a54f16a42cb92a695572fb41ab878495072a0c5558fc5247d4cb62ad837117c12aae9968a83239e2aaa55dcab317da2aea99ecebf1e3207fc1028e91007e359241cc55b10713c6e75f8f1b1b723c2c78c8ef30bc63a8a99dc37b244d2a7653e831515392a0e541850715094ce61b68a8a96bf121c2428b5e974314242828ba0a66f4a8c8ee8474a66b1214581519b86ea466a999c8330eda0e7a998c53f0a7a14ec5e64aab8a122aaa997c371030a083e7d8820ea65b141455647978ab60dc43cb532b8a5a11fa933c2d50d2e499a994c18924aa0a9c8d55267a1ee499a993c2a724a948b6916839e97572edc59491cf17554c962ab84d6a6472bfc1ae8ac6a39b0054004813e8fcb0dcc3f291a6a037153c2b7901b0e423fcc81483330cea1d0a399c5611f623eb43e081830e6609940a091cc95830dcc1b88ac0a5fb08a41325085a10a1192029c52325fa014a990c54f20521c9298fc2990e314c761ab8fb4a4a70e1492952df8ba21af25edc3df09892e0e5c18bdb17112e0e3538b8282274c5408985aaa2974b7c5788ae306162bf26fdcfd1229614da6f6c43f08c21194291824a8227044c00f80f49a7f34fc1068dec9bd337a46fd820b1a7d4c6e239843285630ac41a7469d8d3a0ac298ccfc510cd0b6e1be82da97071a945c15257a302073c39151858fb648fa14fc5691925096e7d68707053e096a864c353073941161ab871682933eb40a48517230931ee2fc90448e3308a41ac875e870f0d6c38c41e7870e079c1bf856118f6495c18042b78f761d7c15b8240852f1e643ce875f0f860a5c864826297d70d9c5f542ef85320db4122921905dd4c5e7d982448d83173c360483b8b9e20ea98ac01d002e03d2327c6cf09f61c0231ec63d0c9e446a8cec32f052e467413153138e6a444488d4bdb8d522f6a988c56f0b56446c33a8744a61f1b74852469f8d3e1284158530d85320b0a876c51b21d94b2e1b992caa60f006c00680c4829b0d4c982414985324c1a002c14d000a0522985c7090a9e126423884eca24f055c893530980760312983c7070d9a096a982c37306320e6a981c6470e412096367882484d70c2c1354043a0ea0624021803b02e54c060ab8922a5ff1a5c37152fd8c4647aa302c38b0c094bee2f785aa8f4b184c3d252f98aa2191c8704df38aa2191c21f8df2a5ef1d1c5f852f589f6467a979c22906de098c3af81d7052e3012978c6c521154bbe14c8b9084d70db463a426784d60ca413352ed836228126f6c2071bd94bae966852d20594ba60af92e78ad24292972c5c509894b8e34280cca1430ddc85052e18b36163c35e52dfa5be2db418b8b90a5bf0c341888b729bef007400780c485cf1d1c1734d639b6e358c07c8df68cef0d5412046718ce219da96ec365002220d496dc2d500920b4a942c1c325094b662b0837f03054b5e1b286b70a9e1ca2875c03b21d549461bf9250a5ab19b48604713840635821cbc57301e610fc33d847a848b0db41cb423b84761c4a03ec07d05060912969c5c70b860b5a968c3ef198715a466145a18b42166437352cf89324b361e48ffc8397072c16b52cb8fca1cc2964c23123bd4b1e16890f703a142ce38790b28cf319cc33c85aaa58b12642a683c9097d0bae1bc856118fe0bac0c151718e1a45c2952c66908f54a7e36591a7092e49d640a84d6a4e7128429b5187854a0e248c3523f86aa0e728cec1d705fd45e623d8479088a467287ec56106fe3ec47d690fca1ef0b442e882d49b831b1427a4d95887e11ec3318d9498c30a9487b433185b61e7c19842f7817218c4121424580fa09143a982f7048a0d94392851b0e46318412282f706ca1c8c320929f140a1c942a88a5f017203dc06488e511c229d4147868113de48fc15482a5242a28ec8bc86cd062a37028bcc51f0a3617e423a516d8aa2191c3944c618d023182122c24500f943260eb830090ab04dc42a4245848a357c53a424594320df41af8a730e0a4a7c502835d04520bdc0c989d902ee) (ReplayFast.packedGroup 6 0x244e1b9827a921b3fac38a488d9caa3c7c1768ebe911714f429d8a5a8137013404d48898d9a28e241cc4ff0a0a2aca3bfc4ff0a0a2f623beca630c5e28d23b5c00f0022134e1b288350e5111b628d934285bf2b145678acb253229e20fbc5591871036e0ce818b09723f5c0b040818aa21182021c0810522010a039c1f709d5010e2b7866900e6010c3a7857508f611e4296851f033a0e44894923508da248a039c08100861a34148828900e610fc2a68cd308ce0f5c83a407381020a0414482910d1e010c3a3874f0cd2036c03990e9043e086403d80c9158e15bc8a680cf03f2129c3858575033a06240b88391225219ac04b8b9f05ae495435186b90d62167c7eb83df0dce0d44265877d1072134c16f810511120c4c44542df8efe1e043c1876b0f823edc3f0882d0e2a15ec48c892b122624a428a851705bd134e75e8f111e1a3bc471285e309a520e678d8f711eea38dc7698e6d0bb2424a3becac710721df4446407381020a44021874f0aea01cc0ce48fd834e06a411340db81020a4406d477d890a2322269c41b215d0b1e0e1804e81b7010c3a78575033a062405092208103010c3a3874f01b62bfc346868f0cd215bc8608285051a1df462e847b0a3e14b453e8479181e1114563914d01ee1cac08b81190276130426186a30d721ac41ef800f22f216ac2fc874506d6020427f82c704f614245d142c78a122f22040cac705b20b1c26980808efb15bc23d851f0a5a111423c8c0f25760fcc1f7819114fa458c563856f229a046409d843b09861ac42d581ad02e61f3c1688af50efa1a8c42888fd121a4d5447f40bf817e008a5cfc2a507160bfa594c53f13e12b4e1bd8ad295ff044406d42a7854e456a57bc58f245d2bd62b786e702d21d14010833f256d036e3a7857501b60672573c6b905a52b1e29f853d14c12a0e0378dec94fb32d426082cf097d260690d865492df002c00480f48e7327ac05c89de81b719a48948391008615bc06d847b08f248d4491852d0a3e11b62fc84e902ae130c35886e681b7010c236873901b649ac09e803b0e9e03cc4b78363052925be3a782d1068a438c14a48398902121c4c0473980e6010a39bc485173d11b6021866901de03cc6f6856f229a44a41c88189027601cc04c9329255e16a42cf933708da1cda039c13b0971010e33480430ade01cc08890c08cbb14fc29d8a6880e7010c1488043023201ca165d1a31e1d01ce334856f0086357423d8445088e0a1414682370d1e1a3432e847912de14d421e87470e9e1ce462e856f229a045c0398ba126722aec499839d15061f6c7d88fa9028205cc09b81330046481428484ff14a501ce62e933100e61f3c1658af515ee29f45638aff090220e2165cabb21062712163cabb04f6420c4ed4073828631741f293310ade4534385872b15ce29ec039817302822134123836b0e8901ce0a181a701ee04dc09982cb058e008c1a7920506d601ca573cf191aca3afc1028f1a92671424282893289a72bd42408af688bb142427f8505178d01ce99884d301022b9c0398bab1ace1bb476d8f491b0e106422e473987164d4c03a92ae8cbb010c14886690086357423c83ef07e60f942b787470e9e027c32e8e490e8a44a46f6833d06660dac1c5868f051a1ce2269c32506462aec4e7855b048e15e44138fb1101e1f5c2698b2906ba2eda269c4d31d05359e03989cf0ab615e441388291f623edc38a8b9321422eda39cc43b02863a149a88739073a1f6c3ee8fb11f6e4cfc7d481411ace05ca742c2d915cf2b9c55d932295cf4cc40398bab15f61b3c573473986ae13fc537465d808619a46ae8479257615bc23d8447088a1ce434782850cb92eae9988073139e156c2bc882710523ec44078fb717563a0e26b90a1092e2e3a039d08314f601ca32ec3f31bda027c1f7856f229a10ec0a1865d0dce454c34b91af07c501ce84180728cbb4abc32e815124820f8a740c4ff0a0a299232ec00f07a6446a040cdcd1ee63dd47698f711afe185c2f1820500ae009c32e808091f33d747b884131afd23d647a848111f137b62b7906522620e2c3a24d67922a0b4a6aec11100852a762e583da89f31b3c27c4a7b953a0c741898a7a92df25bc2644abb86aa0d5c50340438e9e19a42b785750086430423c868f1575354e035803f01452aee0ce8391225248d449190310bf205bc0ab884d0dce10ec34b814305ad25be72e8ca6848f156c123818280871d3c2ba8043033909264a081258172274a06dc03f24d501ce1cf87dd0fc63edc3ec8abb0aae15e2021c68f0d1a15bc334914d0e8e1d3c1c8912901e6010c23a852d04920a2406d812500e6089c04b817101d20b5c34b86bb0b2e4954879910e824b19a42b79129229a0a9436d8157180a06a4877816102e5036e29680f3072205e42b7914d034e070c92a82a701b60b2c0c4812484931c2c2b78669229a0e440798295049205e41b18fd708ea10fc074816120a64c2425c47cf92de35546a981ff04161f3a6aac96f041a080c3e74d539aa20814740496f92de354c0fd82070f9d354e76081fd1acd25be7498e850402355225cc18902e5058609b816085e7121c240896e85b30b6417981ff04163572179cd53040a3a0a16ccea71b0e07f476d424982f20d8c7eb8249038e4a2a0b0c13324a9048e2e786ba81370d8c023804b22a1)))) (q (q (q (ReplayFast.packedGroup 6 0x44f62ac913d238948be2ad857b1ca631fa912c5632341482e2928584878f156461141bd837a0f1a0f9c06903e547967968eb103f63baa8e4c5031ef542b62a490ad0b093eee2a38fbaa2e70d5c63481f7105220cc7db876d223318a4378839aa0c70a948b7501b90b618a27bac31921d118ee21f857302f21c2480d80cd183a193431d86751bf53a1632387470e412f261b087530e4d29e624c83ef235e0f240b78434910b0d4c4a443a794f20e9c29d89531eea22044428e850a722f242b79062979329e41d3853b12a622044428f751d0a14e44ad864722460f5488c89411792418c2b486cb12a9418e21f906308e944662b8906321b92f264ad8881110a464463f80cf10fe11e43b690150d5a45b47e98361179143ae33a856f08e929e61d38e85087e199c23a847921ba15bc2b480cf128211be4ad92bd12a90e9e29d89531eea3a142378a790bde0fe44aa86470d2245cc96b83a70e8e0d444a4894d21d6256a53cc46f0a76254c44088851eea3a1429c91190c8e438489183d514f23f4c35684f894f310fc53c8a891bd1446644088850792448c326863b0b5640a488c446f9d0a14ec4a98f751102221429c85f508de418e21f87090c8e198c891902907aa45b480a8335067237ec83151738c8e4b5c4a487270e8e1d4c4ad9139929a43be1a990eb86321f92874d3332325434e1bf91a6a0bb155c27f85789bd343bc23c4d3f9a7e37a27c9c37d03ed0bd602c82f4990f00ac7c94c39822a43aa0a7c135029d19ce29f917281d703ac96442338ce608ca5a7c359190d2c5e2b0920a896715742594b0180ea479257dc559227215e2568c37306de0db45a74a819ade105c6c3493385a643fc16848f5947a18bc53b476b86ba1c5206dc68701b5117621f808087270ccc18142dfa39e27ea16cc1c705a1036e06d80430aea48943ac868d0d1e0a44142828d05b2154408b90e085b315d43ac86e905be11742b4914d02be064496b811108f243b47e783931116303c1fc83ef22b611141b58305159e1ad441a876b0d8a074449982d911ea1f3c2ad8c39121d117616f85750eb2064415292d706ca044423c90ed181e456c35a86af15a21174168816b060a1c762fc86e088bb222c90d82a5059e07440b98009028221348f2836b08ba2a0216fc5750eb21ba416f45358a0a27521c9c56906ca11e48768fcf07f214d42228fd70e390b7e96b83650222064423c90ed07260ed48ad86b50d5e0b7c2b48fcf22f214d47eb42df9ff2222c16f8ad1162e1f3c0e882cf001a00248e44ad1876a0fc482e843b21d248ba16fd21b0af2209c4198fad0eda434c53d923515a20b7c1bd923f16024a4c57d50d390661db41cf90d2a46b0c74869522f922a0b42107c20f24a10a9e09982a6a44b065c06d522191aa1a94475521b8ab2156c2ab8abca41f173c1f151e981ae4cea869ca31149a291c94c89ce95b3329c23c4ad581ae434a568cad515b24a6456851b38a5214cc23d51af8ad213b28d1c575051606728b8c52526552a8603a83fc9513004c00480c2950f17f42d54a818af2091c413883315423eb43b6923f15022a249498a8681b7036c2ba9136a2c70dc491f50e9835a43a28a8c04707bd43be7e783fca1d30d1415492b69e23401c2754235846a188206dc68701b52c5e58b8b0509ee2c1a58bc50309fa2c5a04dc09b07b913e62d5822f2571036e0c980db08f2036c2b890c11e2213e42ba80430eb21924912868f051209f423d90ef0a3e456c296910f21d21f3c179915107f24bfc84551518dca3822874c1a7038e43a27dcc55920493c4606d8571218213e40218575257611ec28f8533088a111c0c983630ae205e43ac86490e3a1dac0628f109373163c1fe44f989f2036c021857513712b2e296851f098526e60c985710eb24b5c35b854f0cfe11ec29691b289f31a3406d85710d0e4304347847b0a3e11142ba804307521d648ad86b522a22b3c4458479244a443c7dc8c71238221348b184f917422b2c5d344f98ab20dcc27c89b915ea382227cc88b20460d5427c516391161dfc52c8acb9c12121c5654fb9852a43bc47e82271f7243a28adc3650e51454621d92bb0ed60f8a89ed34710f9308e611857aa27346b441351278ab24712887c389224d1df619e833305a513e6372877d140628044fe84f913f143be7fc8c53194d43a61b2851f088e1ca487982cf02e5438e2ac837306aa409238ec3650e3a1ca2853c55906e6409206dc68701b52e8e1b98ecc80df01bc5d150658a5214cc23a4fc7996a118a7bac53f12b13c6e2438a4e9e23069c0d590e29d0b14f44a84acb9d0a2b2c62e4e85936218bc4cc4e83883e3d02630c17918c1392632492d685b335fc7b88f4105b23922447c8910902223a724c41f120137b62ac857a9acf14f429d8ba8974f2e2c3178ba69acb0d5c7e34d5d8b9a195262ec9b7090226c2153c4a1054d2f661b7923e979325344a2895b178f0d547e34bb78a12293a5d9c50914212eae8e78a1a974747a4898916a81b72e8c3a983650e1215d40ce81790ae2453406d4ba3808615d41d4875895ff057c9574af5890e12142828bbe92db121c2428a4e85e70bcc99a896c959f40441ed875d0b9e0b5a565c4810c5e266a562c5c9214e1952559c5c30b8e0b4a53cc551010237c4233492b8b8a0f82494c53f0a762eca48ccfb3247d) (ReplayFast.packedGroup 6 0x4299852108c602542304c11982200048e880010a6614847e385330a42192c2334c1198221ebc38e8c3398063394208932a98231ebc38e8413a0922fec2098cde8f5f1ebc03285290e3a14cc23b47af87fe000401f80a30e3a1ebc1468cb4981710842048ce496d3338c683840b19e51ebe3d78b6919c610046794b69882a100c66f47af998e33242048ccc8e3b0ffc00085330a421c745b487af1aa6302c22c811508ce40449914c0b8bca302a5b4c71d0bca0ffc5b48c0b99a205d680880010a6614840ba924d08cd2da638e8427199a4ae429483b5034e14843878533069a174c543cc7b1a211fd637a8ca48f63080c5f947af8bca0484601471d8e3a105c20d8cf28e3b179467b84151a0d17960d385c70bc9179e0169038842b1c3c38683b5150d000610a800089171c34385848a82432fec2108bfe804f336437c8ccc8003088400081210f621c3c386870b034e009c2f383b50b56174468e871d09d21b8238ec6f11a3d179e1108001004e4adc64a821f03f2339488187af068f1c3438586e10dc6132c16e871c804f179c0008221192a07e438587af0bf217cc6728d1b004e1b9416e90590822341a013c4cb1a0e10448258347004a009c61b8c21049a45d23d7c0010442048464e8d1e8f1f2da45c5830f16dd1c7682a905a8bcf000410f822118051796387870d076a4bea167c045049a031e08680c680030004090870d0e121bfc37d8d0f0ba21aec96f82cf1a8900a63878533069a14a42908cdb198e0ed463d4001824200042f380290dfe1bec6874029805212f43c7402980521bfc6484029882601641f292b70c02087c0fc84390fea104c014871d189a312c82385e518aa316c2d785f30f5e315a3c7c3e50c02087c21c8fa28e3b009c0148c108bcf048410f86ff17fd00062e983b3043e04843878533069a14a429081a700022fdc63d86f51815000600085e719d21a3467745e7800204842e983b30e1e14cc1a685290a42069c63d85e70d1a4c4a2f3c6f51e55000609080010a52174c0d383b30a421c3c299834d18f61bd417ad2c91a2100060fc8121256e323437a8ced0be633ac17a8841108a1eac84b8d231866338c213878f0002306c07b824d01523f0a17ad3311f2904863d8821f03f22fcc64482f5194a1c7465492b70bea32ec2f78cb300ea01341d981a70bce210442287ab212e348c6178caf084e11ac6248121004602a43c78c168bcf4adc2f78cb31a96179a38ec71d044232ca38ec21f17e6322402b84132156179e7ca8cb70d1a331217ac5e719520884659821f17e607e417a8cae8bcf1c3c38681a7076a179c65985c725f5179e64487b1043e2fcc38e8cc10bce07e420f909f21451c76386870b09d21c723d8c21f03f208843d88bf3191232cc63180570bba327c66090772136329484e90a2a13f015c84ec845212e427284dc21f17e6088465981f90e1a1c2484f8cbd213606fc96f509f8df232ba84dc529034e0ecc290870f0a660d342e98c7b1952480c6248029248e32ba83bc41f0826329465485f9256d327e10f87b117e6322402b8c63044232cc0fc909b0f66425c64f8d4b0dda32f490190d51891327e11087b1196607e410f8bf3049e32dc64f8d4b884e32ba64fc5af1912318c84d87ab108217743044c9b88ae0f0a3d8c7b11936088464ec6f71a0d326e37a87b098d7326c62fc68719411ec6110834906860bfc10f81f90e1a1c2c3d88c5f0916302a62fc3b50e1e14cc1a685290a42069c6358c9518be327c02a85f918f64adc2e88c8b193a427464890770ee531ae02b8d4b0bf2347c63590c30f66425c99b84271a21427620f909c9a97015c1da870f0e1a1c2c0d392b70b5617446a59335213e1baa99ac6fb1a61427e38685290e1614bc37184ee9a97352c6688d1d005a021c3b98d0720ef3fc42dd4d4b9a96334420e8d069a97109c20f8ccc8f6308841a4834305fe087c0fc9077256e4c9c6a5870d0e161ec43718c0a8f63427c3d89334a13f1c3438586e318d51ec617087b1107e430c67247b18e1a1c2c3d887b32122425c84f8087099600b43758cdaa66b1c3438586e3193d41de10f8d4b044207e42eb9335192a2fbc62f8c8d08264ce483b8770a673104c3c78087182600a41268c4524061bec64e5077a07e41dc6485335843e352c11081f9266a17cc68f8c0b18d633b420990c30f66425c99bc78f010e1bec61480291a6209349018c5aa66b08841a4834305fe17fc294852f09da1c2c3725331884e338a995cd0708262ffa994ccdd080e3032993d32717fe338c2038ccca64f4c9c5fa8411198d4c9e201841d17ed4c8e9918ccd082e33ca991c41b08423322989ccc50dea34d2964c6f30dfe330295cc6f50de632ba95bc70f0e1a069c1d985d30b550f062da84a908a20f02881cce519a2101c601449388a216dc8818492842f01a401f821701454a2e2e78fba8c67185c11e8632a2e70dcc29f9172a027141429d8c688f130dc42ad90248ec70c4c1224589887e404a0dec5bf037904a608e803502521e243b187ab0f5216240dd527f85c22472927c04b246b01040b94d57a4fe08040fd8d569e7f48d479f524185720aec7215235a48248d47a9524187ca10249204f3f9e7e3db420a9240a49b093465a51d1849a474282dc5e920b549067a384031ec947de1b9855d23ee359291ac4011ef5)) (q (ReplayFast.packedGroup 6 0xcc66a8453184a009c2f28d19005200b4625871d040a459c1678c3a806700a403d80270bca10ec01385e50052312c38e80010a662c0c1278d19040a326460785fd00ee400c1378de8804f312c0138033049e33a2019c027198e00cc6728045005201ec21b8c4b0e3a00042288b03041a32a2019c029004e331c016807b008a312c38e870f0e1a069c2e3803319d216dc22883c30fda212401b8239217e33ac2f585ab086a24c201bc027198e01140198ce908a200a4016871d0b6e0f0c3f487ab0b8e0004387870d034e456400885ab0bda17c46768c8d011632a2019c0270bca1a2467740298052009c2f28bf7196208e466385c7008a312c38e8001049e43646748c1b0b6e114401987ed109242fc3428cea8053009c000802917ee00fc01b811904b100de29985290b0d00a6014805d076a312c38681a70f5e031c37c86f31a5234c401b85f9238d031e1da870f0a660d342948521034e342c68785cd0dda2a1a02ec0291896093c68c4029876a011438e870f0e1a069c01480c700ba334468d85f50b56174468e8d0707821fbc3c6816f02e2319c6288cb3057a04ba02ec05d199a1bfc652405d80d6000402e8c0f068f400c126c26f2365017602e8d0d0dfe32ea02ec04508a2317c0d3870d0e1e0ed42fa85ab0ba2312c00085290a421c24297805d04062c4c34384bf0b0a2c3458886a50a0a343a02ec1a70e1a1c3c1da85f50b56174402e8cae818f00a41da870f0e1a069c6018c070bea16ac2e880c71811074621d8b02818f1be45ff4029808a1c74000802918062fd42ec80c717ca3a8c81987ed100e12345f487b117de09bc60740c78cae312c16791b2805300a42e880c701bb017468786fb195d00a6063803f000207441268027034e03743fa802881bb00fc00081d1047214a41da81a70a421c3c299834d18f616bc0228451217e212c3f8903318521bcc60840c7807e011430b871d000233442db8451018e074486c823901ba3082063c5d11a3a315c683405d8df21bfc65e4045804e337c2f28cf7068e009c66f85e519ee0ed43878533069a14a429081a70ba231ec68086f5195500de38787091ab9009e6258037004e011402e8cf707ca031c1a3ccff0df632aa06ecfed0065031e2d8871d000214cc29485d1049e436467d8c1f08ae00cc3f68849018e08e485f8cfd068e323c1018caa818f174400081d1007e32ac1068bfa80bb0f9483280450d06340a022c6eb0d0a0174375803718960f9400085330a520d1c02280c701ba0b3c609820509522f9206ecc2d040630ba063c3e50a6614a406e404587ca14cc2948c21008a0934063847680bb1bac01383e50e3a000429985290ef61a1c1a3805d1a3232542db87eb00650176294853300020f943758347004e01748198ff11086009c2d885db07ca1c740008c3f095231523bdcc4b049d017602e80fb10051dde1be853f03ed009e37580270d0a3342013ccc918961c7400087771862020c3fc8807049e33542468c1921b21744013448d88aa03ec246424f8e1e1c242e6824f0ca91dde300803707ca00042548bf5040a322c12f9064895300fc032810f04b1020e02e90d6806f00dc0418cd50dd619fc66e4083806e3324625871d00021c240418b0b160618c422a8ac9049a3062041c08312110d1e12f8476810700dc04140958bd64192041c3e519ba1a0c832403798961c74000870f0e1a069c04a80370b8e020c2288b03120a1dda041c0370b8e020c093871d0002069c1a38d450e1a1c2435d4347824e1c3c38685210a5e131c67f84a9095e241c3bb4037812a020c01b812718961c7400085210a5e0d1c2e884c70ef6176c5828cff095e42ba582d0391fca2c523bdccf71a3a11442578b0c868f02542db8083006e1c741a385db0c1242bc42184ab1fe212ce81c8cf2868f02542db8083006e312c1f2871d00021c340d38cf708a22c0c48283c3086e1fb401f884903a208e485f90151a350256041871d012a33ec2598cf70bb642bc2558cf2812b1ebc04181271a8a0f9438e8001012a18042198b05095612bc68740958106049c6a28c4b07ca1c740008347160e12bc582890708662c3c000870f0e1a069c04a85cd18421dde30585aa868f00043bb40838002148429783470ef612fc0414b158bb6428a583c0011a52025461344a9960a12a4679408381060d1c000877b19fe32ac37e8cf2806700cc64d44b38d12340a041c347096611442298083160d2c3e2e3800121b23092041c0490002171c86c800101063092583c45308a200043bd8b07182e309c37d8c20960f00043bd8095196e346437d8d2892130f9421944b3989600042598b0c8dd70f9483244b38002312c3848b130a861c2c58a89050e3a2c0c1f2870f0e1a14a41a183490a5e069c21985c70b5617c42f6830109d62bac3528b0f06f212ca1a3cc4d18920f9438e800106761c241a481a71a8a0d1c2e885c721ee316421986aa868f0d1c37b8c5a868f1bac1f2870f0e1a14a4297890909da401c62283470dfe31421a3c5ed068d24264848b070b5617b421946eb8e1a1c2c26584cf1882401c622905905ba1bac37f85ed18a1315e37e8cb28f5f17443d74c5598aa1822355cb0b160a1aac56f4c55981a08146504c118dda1ebc687408b8402022a3d7c0010e1a1c243bd8d450d751c761ff871d0f5e304480893269897) (ReplayFast.packedGroup 6 0x12fc3d945e5998a0004642834b181a081c19d83490b8617145598d3326520aec56f44bfa12e321c68a448d8e1a1c2c94e43c395b60c4c56e43b98b1e1b821a5ccc50696348437f8d14869700441dc8cc500023214387870d0676148438483490a5e08941a58ca103f624041e08d350bda16ac2e18ab30b8a34cc25f86aa87830d0c1a486c5060240f21a5cc390d160d2a1dccd030772337420a8d148773340c1dc82250a6614840208cad1a2a102467791430d16045423343b99a42108468a434b9a5e340c0008c85069614cc19d852108ce30ac12a8455047a2cba1dace0d1f660b6a121c3f921bd068e1a2833705a1038e0d88242817f004405d80be812b02540718dcd08a2371a071c45508ae3d0204acf731bae114c7a5408b90661db44e283c3139d006618e839e8023004446381a30032038c04a819c80330f041da8019011605e43d888f122e623ac384854f1fa215b446e90ef0bca22ca1dac3b5077213fc2d888dc8033065447287ed0032235427b88dc80331ec40ca80190fda23c41b988e50ef231a40fb882710661b147d6876d091a0e240ab916b219222ca3f6c3b5077216c200cc0190ae645323f5c6cb23891fa672991928f63038c460478d8a7e1e323d7c5670e791e8e1c587428ecf0e048b546f38a0a18ba2d3c559068d168e17a91828b3b1d2c80e45958d4a1daa1dbc6cb245d0ece39681fd04163ba2198c82309fe465a0d2c1770e0e0dfc19840e381c606920e8cd8503fa3b62071c3b50032168c2ce8595076e169c23a84790ae202541418112818f1d9c38b401f9fb2473a00cc3c10cae07443d780190de62e8c46080190f5e074432b87a28033006407181d1003e031c0088930818f007c33687af0ab2195c1da853d090223dc54691e110fa1e7c3ec81850306033c0a08cc320ba24da00fc09500331ebc2ac81d10cae0ed400c83b7003e1fa4448853d0cda221c1be873110fa1f6406380f508ee15a482e8894818f195c3d787e903a22244336888706fa14f457d87b1076a0ecc1dc84350b62031a3f4c48503a223323d8c88f090a121c49847a383261e8a3d7c08b11e107461db83b303a21184669808b11e214e432b88d50a0a19b42bb88aa83a30744311864b0116195c47888eb114a156429f835d0cda1c5c455886506fa46b2378c7af0f623e843788f268f631bb437d8f328f5f3cc47d286f51f3d1eae1b7839c8f471bcc766837f11391e361ab902285630c2c1a99317214108de11b82b08f0b14fc3bdc35721051de629d88d48ebf40841cd471d8086475a38dc7471a55022e1da83b70ade022a379c53d11991bae1c4905e8dcb0d9c32487228c2f0d9c8cc41d18aa207422f2c13b0bc917fe18c839e8beb1d4c41845e79f8a488a2f2c3b307721adc2a784c68b9b0d5c8dd45b786b61e1443945b18ada4d2a2c3c54f098115de1be8afa89530dcc0fb448d917223c463b88dc886f20a47db887287870c5c1cf4245862209121e0c1a311c90d1e242857a85eb394c2bb41a3834a0ed41d984350346152c2a3858302e2169c2ca86bb0766488446a8f5b1f2e12ac72141d1876e0ecc8ff41a383a215940d186830b090b3e2a585670e9216120e8c3b5076610cc0d2c011118d05d67ec8bec810b158c2764011834a00440ba868f010905d600883ff0b3a16541da8403083610540ba86151ebd06961da83b31e7d02161da83b3010a3ce42108f34810b103c2048f42802302141d9801103a208940d242bd8a9609662b18584849f05bc73641d1810a00441da81d104323b3a0e8c3b503a23a7400880851e0608947b3816f02e239a471990c30f4640d20e8c011043e0212008c01100320ffc4308084834b06947a084051ee1069620584011e91021604281a4837b00e40de41a5876a0ecc0d28d6f1aee10046bf41a5876a0ecc0d2840d08323cda0d2c3b507663d042038f5c834715948a64175810a0ed41d98f35083608947af4085810a0ed41d981751ad610246b64175882a100c6ba4085883a0212097c1a3034a1d7a071c3b5076e15c40718476818f13fc49d8485013e225204ac3b3076a027c21a408b8cd211d2042c3b50766108c2088f3480ef0154015923080bb1adc83140578b921c6c8394045898246c4261403388021fac673402d8bf22142014ccc50dfe3482013d2b905e9000601392b7005a00040138cb504fa00a40ba92b706860d2421c80330bf64a2489d4033804e05d40148439006614a41a1870b069214bc0b782ff006f13b43724033804e00a495b85d307661c340d390150bfd00a601381750052174c1d9870f0a660d342948521034e31ec2168bff2592300a014c027256e01ec0ba860b005100b62f2809480530fc421c40278002009c0148c0f00ee0d1a014c033004e179401480450e3a00dc6688c95005a16dc228805707861fcc3bc805d010a0804659405d804e17940148045189603f407f8c37059e308201bc03300520114625871d006e322c1028f9510821eac02e845518320b3c6188d2319ae1a1c66e405d804e1794014807b18961c7400081d0806f011401980290e3a179c7f888431f2a00dc1068c88806f1c740148033008a179c7f888431f2a428c2ec8c6a8067009c2f283b50e1e1c340d3877b1a3200cc69285f50b56174469486fb196d00ce3bd8027006632640008c0f0cae0932019c77b008a))) (q (q (ReplayFast.packedGroup 6 0x2ebc41186a3239622ba010c02111ca22d418988e706ae165c2d488990f161af4457893105322c544708fbb024e0b143e487dd0ec51e2e01088e5116a239c0d681a702760b5c16886a3067224dc47084990ad61c2c4738adf0a8a162446440038042239445a831311ce0db40d38cbf19822c4c15988d9094e04ec78f82d71c5a1a8c001878b103224ec29f85cc9277126425384cb0b2e003c470850b0ac6151c1ff84c122fe14da46cc8e70b2e16a446886bb160d008647288b50626167c00b80210b52236437386cf16d205a449d889896d3239445a83130b3e16a437388d90d9e3ccc343839502fe44a448487589627165c2d486bd115e24c47974adf8626239c1b683570ec62b243ee8fbb1f6e49a249bc357175e21c43b6876291cb239c589889911ca23640af8937115e2c5447081a9035a35346ef88ed114e0ed456f4937835206b40d392af066624da58ac53f0bcf0d5c18c85e710452c4e0d481ad180923960d481ad11ca301444c4b0f8e9a313a586cfeb20b923962af84cb11ce0d5c472814106e249740c14b0b8eda3592583c6a51e5d2c162ad8772914b05144524b038ee21f6a574c5511d091dce282877295bf06644404add9f6e47c256dc53f0af12b264688aab11cd2a362ac873090bf1c0442f839e950f14fc13d493b828a396a49bc2d102764a9a498c6a711cd24960d481a704a236b46db8d9d1b320ae493f438387060d847eb490d86160e7a484c1951131241e0138588920b151c2c24901914602e446448f7801e00740618beb1bed23c61868317124923ae6628fd691cb167c0d485a9035a0bfc182838b0dc1237634691d691ab1b7487a48cd86660bfa463c635118e1d0c28d85271fe60cdc31048c786660cfc7f9851f0c4123061f48de68db31b643f748b98d6e4572459c0b9141103160098009018922ae2b483ef0d85229627d92c2913b04ec7dd489586e2497456a48918a7a0dc4447c6310fe5221e9828c930fb521a666184790282195c7d748618b863fd2425c7870209210e30c87409083155c3b94835890a15f20b1c4a102c613ba401c6d90da6021a3fcc56509de14742c247f58ab62b523f9c35724791fc61f791ae8fdf15ac39e47ed8a96432a3d8c5670a961d0430c87428ceb1a9c18c901a8cdf19d433780868f53026404880228913102c244904d21ad18662f98ff30c32031a3bcc465192e09423b9c53b0af11dc62b0837f1f623eb49288731019e195c68b46ab82a2056c05f463b8ade1114337847a8023004431d44f9802213e2269c01109a5058600881608cf300449a7467180224c8231ec0110c79179600890f28baf004498845bf802219e22dec0110ce116ee00892c08b5700446ca457f802245e2294c011202912fe00892ac81e3004407844b380224952245c0112491104e008912e87d3004488d43498022471a18fc0111ffd08b60089214843700442bf42158022487a0ddc011106904a6008822c8243004482b40dd802240a2063c0112031021e00885aa804700440114083881641a40414077808201ac21683fd09e6211c1ef40558a7e15640fb8579063e2432015c53f0ab2031a014c04107b9009e015870f010e06a4014802701ba00b410d4039a2620c0c0f740298242021c0d4802b000200a463e8caf199a086c10a80390ee6009c4268c6500ee0d2201cc00118fa00e465782090b663fc480781bb00aa17240944029810e00ac014821b8e1a14a4385852f10d2009a014c02b0052000437f8c728053021c090802b005206a410a821b0dfe16b46528bf30072082c3468687196e32ac65d84510bb245821a4c21b17fd04860158087069204843008b688693103c2108cdf0243086c090408780560d2409080868783150c4894087805618040008349044e021c4f4434b807641d21a4c02b06860d240b7802705fe00da043c0010696021c639434b800208241018c6e8677177484940378a521c2c297848b006d0aee38685210e1214bc35e86bf0b9e1302126c6bf1f7e1302094c4b31a15021e10481ff1911015665782bb1a1d00ae015868f005100ae0948c03049a04a40158c950002089c6598c811806081c1a183490782347c02a884d18ce0bfc574405580521a1c832402b802200046408c03005632cc103870f0e1a06a40438c6700aa0cec03b87730ee23fc4807903f0b7a33dc68e834b042a16ac67285d707d10d2e0008c810b9e17246688ce71a310cee601824d99ee108c6834087810e213468f8c9d1965021e0008c81180600ac65982070e12339402c824d010e1dcc7f8900f0b7a347419d8cd10b7e3a940dd84a705661afa19dc0010e1a0cec384834921fe173c16886bc825300046408cb306760d2467b817102de0b446288c6705720d2c094821b8432441410d434b9a0e319c294852f1816339427684cf16f504a664a81fb02510c067f4839885fb1c643ee4121824210942138cf2849b104c619421b849a303a014c21b198a00a42468d350dee345210dc21b005300a468a421b860206a410d8cef042a33140008c8506963034103802b0b8617146998cdd0b7a1ea43f885bb1a29086e008830103521c3c38682fd1a4217c42d5821b0bc90bf61f283010e1a14a41a1870b069214bc17e886906050bf618082fd26250c0616e8cc5000232141a58c0d040e0d0c1a48ca106020bfc4268cef2162) (ReplayFast.packedGroup 6 0x157c0bb83b1075a23ac38386cb09ae204440a88fe91d7157c0bb83b1075a0ebc47588e90e0a1f4c3ea87dd102221bc26c84d70282066c3628823157224b4490838b22d523ae474854511d62b4e0cd88be91d723bc46583570332220c44a931d1152033c33dc67b1a2d2056475881521a52ae61ab83712231030e1c580c2922f15b48d046038ade180a245c6b1010d063e245818e86030dcc383822906aa0c02100cf271b1a0804774491197862f4a481c5450b4d23fe1d783b10fa523ae287850d0d96135a460c0711bf922f63be92ae914f010421885c5195a211c1f048a38a7e463c8c1489f86e60d5c8b9853f07361bdc37e9189224d22662ac855b157111fe29e85a6887b10f423f488189a213347284851846202c2421c8ff08f1200e2b290da850f394472d84cd1ca9000e00182868b3b000c2ce47a980062302396c0030f511aae00186aa8cdf000c33746798006200a30cc0030c31030e00180c2817f000c05f402d800600b2008c003002113e600184f889a7000c2694671800637ea0b0c00302c118f600186788bcb000c33845d7800618f22dfc0030bc916f600185d68b77000c2df45ab800616f22d4c0030b75169600185aa8aff000c2bf4529800614a225fc003097d03c600180f08967000c259448b8006122a1f4c00307d1165e00188428693000c1a4452b800648ea18fc003063d08b6001822c8437000c10d4215800608520ddc00303750ece001885081bb000c06e40c78006031a043c003010d008e0018022871f0e3c1c581f0874b027c06d4341a25614b496642618aa24c0a0fec353214d07461be8dd88353010c5f841a78d1e4b8a089c3410a561d0a065cdc31e2e1154796401d9aae3b1474c81fd1ad1005e0fd8ee8801f3c9c76281ff1d31000e00781170005003e00782610e5a16a400181a9034e04641d2801721c21a14876400f803a000c146800f0196098439685a900060a140d4800f034e04641d280170d0a11e42d2916503a2044c44042618006046434781a70e5a06a43e741d18352069c6f78e890766098448b4113800604640d483a5022e0a3414280f703a222640898597122122660fe84231dd6240c76548818352069c7718eab03fa362a396c0030522227a2d4c111000516960d481a71dda3acc0fe8d908b3f0d748e786312329165e69e823d1b1d0ece1288da908aa3ac21d2c1a9034e1a34345801787661cb474482051d5d000e00b82830005044e0d481a70e5a35846a4868504c2364200bc881114e005c2d485970b4a167c089800307520e8c1d288a301ae2262451cc3d187e3f5a00bc1790352005c00183a3074a23ac7eb8ca1114607ec147889e8007000c45e401780060ea445e4003802e000a564c669250d24f62ad889492771a9c13d49259f5a3ec42b08925030523ae1d483a3074a23aa49cd18921a524de77d8f23082e3c4a498c1411b8124be29f87f2924b46e463f4017802e220248fccb500930124262408989760f64044491d89923c4248dc5510e51243e15591ec9217171c2f7842f0c29240e228912519cd24062c783de91ff01940878225228123f624d858890b714fc353885b104518ce2e185c10e4116e622a85b90062453c31948fb8fb6359247bc319035523862b588e085df0d4c17748f186ea49c2452c37711491fae2ac87ea91db05e47e448e78b5e42fa470c15f261d1f1e00087c684b3151c12c48c98a8e432a463c747118d058e2b68162916b151c8c6405d86ca0172457c5c320e518fe31f911091470004642473386fa1cca15bc359056d210e384928e8f630c9c8ce475f8ad24c2a177c30b05dd15fe2b4857e81372a7404d44f98a5213e22ebc38b0bad1d2600792dc8b3b15ac4018740850f0d841c28286870712643f842878e96210c2ce427fa326394c869426b8e8e1c9a0d5c75f0af106361b88ad281871d243d84017921203dc384801706ce06347eb924b07520a1c061418d874609fc0c6818b002e0d9c07b81ab034e192412a88f70d0e03dc8608df684b71b3412d41ad81ae4cb2061c053113d005e07b800f003a030c97c80f70e12005c0d6836107060e8c7eb8283262a2f8a0d6c27f04d615cc1c881ad002e23f43a386850e8509fe484900c84d706b413582811192228c13f8355117909fe24288bd0a7a239c7dc88ec835b09ac48480f70e120a540ce8179071a0b9c7eb836512022324242827f035206b460288f11b6d09fe47f88fb06e6243a135c90911c1005e0b8801700f62424481890104d6041c13f893d090e0284497427f890a120c050893884d7232445787830fc22424451826b04fe2382135c0f7035206b40ce88bd180a09ac45a427f870609fc44c88a70067156c6ad401781ee240444f8171120605bc384801707520d841d180531fad005e0d4800f002e06b40d382951bbe23c46d58da103fe36ec3459143228236f44928db5006636ca478c8f1123e0c4448e4903835a069c86248fb921623fc47d8903121e0d5429e8fb892131d443f648e786e60dbc48d438382f21c241c148e581ae4cba46cc36305a12346188839a90334ac4894478b8ace2c3a35ec74d17e100862b391fc8007239445a836d06261af400186cd11da008456446bd91ca22d418988e706da167c2d486e300422aac468402191ce239445a8357034e00840bf89090ec623843ee853f1f6e)) (q (ReplayFast.packedGroup 6 0x1c2c3a181130666165c29b84298c363fca1e7c661118d0ec61ea83d70cde23ec86043af8dde1c5210dc54d1125000e1e7800311c505b62688f3c800705b429d88d300061424462853f11d214f446584ff0436236a0c3c819124505b600185090a0a13fc46288d311b61f5424c91af0b6205040a9815f02ba226c45b855b06ee05b40c3851f088e485c1e88022830f05dc2b483b1075e4a8c23b8669019e23bc0c38707220105b624c91af02ba057c2b484eb02da0c7c94a843902fa111c24684ba875b186427843aba41a3f3a196c3ef0e621cbc32b86c50cf50cae1fd91ae86470fc410a43098cca1b62090d319239d000e09088db079e238c001853d0a7614fc46588d311d21c241d54003864622fc1e788e30006156438383b1075e20140bb830886470f3c47180030ab21c1c1d883af06e6201419190228007048446d83cf11c60ec41d788ef0ad60cac44d81770ab60cb445f8003075a23a43a58d1310090eb6477812111b615ac19688bf00060f3c471832b1136156c3eb4003879e238c29c853f000623a2196c3cf11c623bc195889b0ab6048446d83ad11d21d1c81588b723ae19a419988c70db20c4c13585e511160cb21d6c55b0fa50cae09088db032622fc1c883cf11c60cac97b871d0fba23a456e88b086574bdc72e88e9116e0d5c3b142e5872240c2090c2e5117e0484184c1931135048609083cf11c6155c0bb830911de162c863430982ee0b9445f8121079e238c2ab83b1075a0ebc2bc8805104e1c1440788e9264a1d2c36282e524a622fa172c3cf11c6155c17287a1116e048419588ef07160dc41d883ad048e15e41968141104e203c99286c506110cae383854085cb04841e788e311360b94477832b0fc61f6463442e582420f3c47183910aae0ec41d6832d0af2209c407932509b21b140a082e5116e0c268b583088657226c09083cf11c623bc38383730656249c36288b702ae0e248b590c9116104861e788e30a7e23a409088bf0a7a2f244654121879e238c1d683b1126a203c992855709b205040904309863222c2090c6c5079e238c29f88e90a76234c29e88cb099610a4367826b15d21d1c45b833506660cdc35986ad0e7e0c2458f8120926b0f3c471853f11d214ec469853d11961f6c32392d70bfe22c2496c7472111249e2ae83b1075a1b4493a8c768faf1c142a047d382ee0ebc1d887050a7e1f4c4148ada8a830ec41d7817710090cae2ab83b1075a4c942a08813065647e2196c3b1075e15e41968827064a0c8c3eb48ff8a7e2c3441148fb91f61622196c3b1075e06ac195832d100923ee24e84b291e715bc001486988623d9a279c06b137213ca2c5c3b1075e1c1c2ae87d68a830ec41d6858a879f0f3c569442991de2c1c46d43cf879e10a446243ab8756211a214c195113610a44658565079e15246848751004e150444988d30a0e21a22a0cd090e9a23bc1b8854111b5224e21f9157093205f40bd888702ba0fec8d04887863e008c1eb84c0875705ec0be83ab075a338466583fb07ae008a404c77122f910a6214856708960f3c3a691fb101240ac5f88669188623cc1678259033225bc47483dd110e224c49a88fb124d224e28388d2910f0eac4498f4109062312441c3df1169202621483cf10031d342b386692112310c2c2846d0bf2480228cc353110d10a628c84290a8e1d4486546ed8ea216122a0c501125914660ca83b1075e23a4382854511de226c0bb85610a3110a60ca842911a60f3c28388c48853234c1e788c511de066444d85410e0e0eac1d883ad075e05dc2b087d70fa620044048877096231fc37684290906220a479c36f06e223ca434c86911d1162e47f858a912f1a9c18c85450b99224e4498869112d2c4e1ee83db001226e2587c7db02992c2e1b887f2879f06541e7889a960f0dcc496c3b1075a15743659275234d24861528d4c91f70c4c55543d387de46bc8f18cc3093e1284341931b0a520f4c25948af87de16c23f6c6a30e2e188c83c43cf879e1d443f683ce9153205c067818523221e7c362887d257e0fbc33dd061254515561ab9222879f0f3c4748ad306ae06642aa88af110622547da89211152033c2a2867b119522be1e788e90aaa2b4c45788ef125a14e486548af879e23a42aa8ad30b06160445788ef079e23a456988db23ee134496c8fb111f522be477892d0a8a150c46588d3258a12641e4921d02d605c409d84ef115e10ea2aac56111de143456983710aaa1cd446488d28aab143456983710aaa234c39ac6a504f515562c1855f0aaa236c24c83ef211a1cd48d0844502d62b7e33c84c30b9e485a55ccfb10f3e1f6c43e92230dee4712496c70502ee0ec41d787d70fa6219443b86290dde31fa490c3570e0a05dc1d883af0fae1f6c43292230dfa18a239ad2a30e6a42321e7c3cf11d120461708ece879f2b4c43483cf11a50fde04f8172879f20442a383f70aaa15841d583ad11de236c3ea870b0932338479b84eb0a6e0f3c22286788fab0fbc46d43f78a8e2b4c1d583ad0faa151446583c91996333479b88db0ac6126490e83f70a6e23ae221831e8fab1c140bb83b1075e1f54437862910461a8c46d889d116121a61d583b1101b1a942a1880d17d914665858518902f0fbc43447a187620eb40a284d9102e1e8485048118762204426dc6cf06ee051426d4811916e) (ReplayFast.packedGroup 6 0x7f451140058aea06742a9888b17e20014477895b0fba20a42ac8b0716d215e2002c5a70aa62fc437483ef07fe05fc2658f6d02b216c40028e7c8dd31ba4242850514b51ba61f783ff02fe132c7b281590b6239cc002c4f123c6127c00282dd1fb5169e2a986bf0b4e18e45d08f968b4f09f42a98bf10b4e1ba47bd45a78f0e169c5af46e991162bd42848a591f96429a2a9c575033a15d42a986e902f21d64172866922524d340ac91e2932b1cdc8e48a40930f12143154885943a29dc45889dc85df2b4418882ef0ab2471443f876d110a0e6a177c995130e2684177897497ef2b1c5fb8559238a21f443f87d90eda2d7c2bd4bf7943a28bc4f98a3f05df07641774bf586ae29da5f9cfab23892d7e2ba8485122238345af45a78ab219743f187d90af6169c78d4bef8d0e478a06ad25101aa47825f4c54f0a6e03762a78445088e037418f84c297470dbc86448ef9f6e2e8c477895897cb25348cf8948825312cc094479382f649ca002c00500c21e4a5f1c7f1093e0fbc27886611fb6478a330c7f1093e14c4297852d0a3a0b9455e80990cc12f861f791e297a7142452c85591fc6308a094c129017a008a40cc3531031262676982e11e1525a6189885e91df413c314466187de4a8c94a866108710c4618888ef12d10c4618b831113112f3e894868718392dd6334846c96e3156c5f048fba01213d207ccdd11b0603e4705464587de23ea31cd07f16ea1a945b8459d872218e432286790b3a19fc8944bc386a6420a5d1c9a7135221cc4c54b9d83ee12a41bc899696f714144df4b698a0a227c4d34b1b8a3a457a586c9ab13862fb44df4b07a02626f2577c96312be2fb44b2405595de12a44d4805513152bbe4d589c30cea265256dc50512c52b4e2548f9312fd04a60948022841b0834100484b909615f255ec4b3094211c48d74787890e12145e2418f871a063a083c57d0f0e041a555c5030af9015635380548c3f187c31f4129825231e239bc4870e6d1a8624f86a0937314145e7496ba2e246ba481c7f102ba240a49ec505154924d629d853d1559249e240901e9207054c01148fba0fa05748f148ef861625aa476c28b035923ae0c981ac87530ea40d648e386f6035c282922691b737c489141ad800e24240d647038a0e1aa43814809802a0ff20d6c1ad14d90a8615082da8e2710fc81b85a4835b067438981ad148e20242ac88da8683496c8958341151223aa46dc373000e191c2a890e10ae2448c02390752182195c33386630e62134c43f87ed21f1202640480068f2f14148114713800e06b4523895504fa1c4c2ac87d70f2e14ec50b89d714ca225472487ec8f2f156450b879713ad1c4e1b3826b14e106b6523895511b606b432f8a5d090a438c50141ad948e236c4aa827d0cbe06b444485590e5615ec85388270fda3eb489386c50dd61c4a3cbc0d723221e5c37b932e91b7291c00388db1ff629c246dc955000e20240d6c1ad1113121452e4809a5ee29c2037c2a511da443c0ab838900de30123f6c35314511bbe0da81b70ec106b632f8a17035a275a001d0910005197e29e8a5c868f2bbc3668b1a800f001c537427b8fea3ec4413855b0a7a0d1a003c65f0336197c13d8021148e1bbc1ab8195000e29c440489d68ddf095c0ca88d713ae29c43128a5c84f7291c32f89550dde197c4aa8a1706de0d5c46386bd067a0ccc1c589d714722254189850d155609ec49d8a650d4645bc51446ef832a236c50b465f8dde0e5432f46ef94da067452387ed11121bbc92f88ee9113291c3f6895511120e5c471488984561fb6536865f033a2224377c357073a1f6c7d68a870fda29c42ac91730dde1cba444c36f142d208626283b18e1615cc47e83b08ca3194435d465f8cbe0a0c52347618ec22082427c53f0af63fac8e7465f8cbe291c0c98a6d12aa0a2c50b8d5f243614fc50189d706ba0dec06b87f51126489c3cc8a650a123edc38a8a528e272224538420d841a1c4a3b7c3d52245197e32f8a468d270d74449465f92aa064c5368d5f14ba197c4818a708cbf209c7d88a170fea275a315c55b0ede1fd2312c56106e215141ab87f304f60e7431586250fb63eb48e291e10bbe1a4c32f884f103923be1b9836d1739001e1b983711579000e00180068ecb000c3b2481d80062072410c003104123a600190b88b1b000c2c6481f8006207a3b0c0030ec11d6e001875a91c7297442b8a0291b7275c1da8a7091a733e48df900091970e2c463c74d23ad2316896849d01e10ade7db8705208a410428982b6917f0dbc114903b18e9226e29e90e2906f0fa489447ed872214fc3ee8fb70e3a226a38bc29923351c563f687148b6b000c1ae837f0a7e15ec766882710523eb47db8c7f0ed61c5c34985df0b6a189c41b48b7819e2b22458c3571279226e4118a28852f0dfc0bb870705b6035c11491910d8a0a5a12ec25d04c5224e8c58feb0ee520661b790248faf19242b8870902f23f4c2a892f9087e020481b85cf1f02030429484f907c20fc486e47d58fb6209c432839b15b61bf45d742eb86fe1c1c0bb8fb11f5a0bac3e847d3839a460448f41e7854a079a3d0c7470c2d1d162a680bf07ae442233dc499115d19862e2866e8c37173c1ed45e58a9e0374390458b8166188c870429f89320a7a2a0c0b325f1136621f902c89770e2c36a8744891b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c0e342d98aea067416c8005055215d42d4819c8b6312a44ad42d98aea067400285b105b1187e18e897485b30b642ba819d02b2083c1d38005135a16a47bd8c5d06e618bc0fb861f0d8a401230fc9990902266a16cc575033a05641e982d889f317e42f6843885b315d40ce85a905b1026e1ed85cf01350b662ba8759041e26b40ce83a7000a058416c86c5173a26c44db89a10626120478542d98c9205648458b1b09e2127c8ad83f90d6a13e2107c0050aea083c0b382d88713126427580752149059e2a6849902ce067216cc57505b206720e4c3630cd2010c38e86d90fde0cf436984f903922b9a16cc005041e06a4154c16109320d8c258813b02b2422c48b85f90dc64bfc154927c82cf05e42b6861f093204ec0ac908b1ffa433c016891682c3314c0b08363054a0e240b391ed05b212fa2d4c1a90009099e9408266869314245e242438a0a29a2107c575033a090c10788330eda20a47db88271f5a001413e87d7035219741a485a90ab20dcc1968552838f0b9407480ef06c60a9c0b08023038e030493282d120a60aa43298650848715d4121819c8c2f14144ea87f5142916c60d484b187de47040ac82890b624b448f184f11c26127c0c58aff1fb5090e12184b10009134e1898a3e89630fbc0bc836302b216c45f1851d0a5e0a94629806f250a2af2121d1c11116083c4138fad000a154c0d48243143a18bc8938a0d0d8a461a121c005041e209c7d688291f6e20cc3b6888b2382154c0d485a90c9225b41b786170ab21cc489386570d8a0a9c0ac84b1048640c419f92391636134a30bc39f0aa625b41898a3f054e12c462945a98692449c36285a9142a2fb450d45a99c1a18bc8c38a3c8963033c0b084b3038e484442580b300f62b3c027449593ba1fd450e4349943a383453b420f800a1254107865d11163f4c95a86b50d5e199c27c420f892a00141a484b1041e192c95a859d0cc6199c33685a7202622122d3c55109a5167633492b4841f275495a88ab0ab619a4067857914d6464437b820e89630d2424a8005096206a445580f30fae404c50e8a7706de1cd2258d2b50fae19a432b8a6914d60d5c2ac917325961bf44894349869212c424289d3160a296a258c57b0afa156c29a4349800a0d242428a5b202606a45314349892a15ec2be8559069200140ac892117c5125624a853b14a2121c2a9857c892b154c2be8579090a121c2ad84b1092a27422a9c5090a0a294224ac0050aa6125424387d714ad12562bd857d0ab212542cb8fd30b521ad4894863f0cf1165e2848a568aa70d5c2a9848714a209f48c58c831421154e002857b0ab206a424aca59092a29aa258ca4f14b612562438aaa885310a42cb43498a0a29aa177c53f1495041629d8a4480ab0c3c38040058aea0674002867b0aea0674002810505de0d24258802702f2211c24c85750eb22b1c84586c500aa1cdc7bd434985de0414002802702f2211c13e8499096212549788ac70e6e2f4a188c17902b21d7a177c179004e001424c856902b246841fc83fb17d215a4002815923420fec1fc8499211604142ba87590692041400283110932422c13e86c505120bba188c005062212c6324854f06ce1ca435986ad09f20fe40ac89168623041400284990ad215d43ac8159211646841fc83fb06220d2662986d701d211cc27c8349063e1a446a792e48623126484586c5004e05e4423827d05122fda082c005004e05e4423859d05ca033c07780e90622041418f8289097201ec9359309008202544d287371095041618882e501d203bc97b8005004e05e44238105092b14244d14105892a033c5638737063e12e403d81050f023edc284882314ad12562848b6e862319a489486c505ca03a407780cf000a009c0bc884725ee2b1c72e859d092a0c7c14484b900f649ac9848041012a12c418889b510b62632258c5751096121c488867516ed125633491290d8a0b9407480ef019e00140138179108e4bdc5638e5d04fa0a2424a8311063e12e49358041098a1a8c1cf87db0fba3edc3148973133e23c44c2449588c2033c5638575063e12e403d850906322d2c916893b090a2442230c5091445001678a80050c9610fc2b48179092a0fbc95a86630cce05642d884f10a3a14bc33883cb08c1125600287d70cba125447789ad105221642bc855912b619a489489530d8a2f9224ac0050fae1afc13e8575092a1d6425886390b4e2902258c5750eb21afc25885531f2e1aa43538a688b4f121c7c24553945e45cc51644b18a1229647e5855909622df44498b78892b00143eb86bf04fa19a472e91290d8a125431c8ba11482121c7bb44958cba12542a985a70cea28f418586a910bd169e33a8a688aa728b45138a1f0d4a25a224ac49509630d4c32e8bb306de0e743ee8fb70962140c4398a568963208c53444959446140c51340058aea067400292f7092a12c41f781590b620f4c28e8616896325344d6888b12b631a4419876d029a252224ac0050962185c28e88af092912c624a815907a5125600292f704fa154c5268ba10e6e15f4414880b14422e844458a45141e290452186a91f260ef425886c5092a422a2a9c00525ee09f4445855312da15f441385a70f8212a40ac81fd0d8a0dcc50586cd214e287c1908c53251a0c122d3c8330eda28bc5d18a1c8aa7222c57a850914b2) (ReplayFast.packedGroup 6 0x2b14487d14b119b2e0c79848af82e21f3c4f7403980720bfa433c33f2219216697c8529240a02fa184c6690611199624b84fb09ad17963238747079e09ac2f283330cca1cfc2f686908f0f325c84242ab866a233209ac2ab026a46aa0c0c19703011d061428a188e6745a423283b30e8106060c08a488e4722bc5ec467787ae118a2c5c6770b1608fa38dc39910ce0dcc5b346cd9232060a320c319159d169e32685a6891b08a45ec8be70ced060614681808563052487340c7879e24fc8fd851b018d06061428a190562281451d818114ea49bc366880b0fb63eb463f848c84b70c2c14c835304b62c3a2b0c1b115e10ac6158848d83222762158c1810562281453a8a2b06aa1234536815f054a1584114836f17b21f6c7d889250e6643f40c282fb0cae1e1a246c36f1f564a4a158ca0514ea12340af856106de0c6440587db0fbe15a47d687690561123653a90ef14d910a612884551d290ac63988c7f0cae1b145f090a514aa299c38186070561060650c8a050e362d340c043098e8e15bc844912d21da11e42fc848c85630a444f741678e8e19a40b38d4f0c821c8a0c0c7470322060451588310ec2276451d8a67114a29b20c0c19113b208a41aa874714760ac41858a6d101615ac3ed8181019e19a48eb908906123f3c08990ed066610a23b0c7470612243a116c3cf0e8e216484386db0459076e0ed81dd0ec12b465488ae2951708a45454133826604dc01141819f620602567c31d15c524e6353835b12712aae24b91bd2315007e00f91a682eb0dcc0ba91a68fcb0c743f24a91863a0e62545c59f056a2192460c8c108f523c647887db11a30dbc46842fd86de0c2c14c82fd1015223e2a2888e95070fe404349b19e863dc420e8d80915f0bac3ed488f86de223a42cc747079e22bc2c789b0845b1b541f4822d10b126c633287a8934b06c463642e9975627d20f4c367054a0ba40f446e58222248a2f9c7470dca0f3c60e80cd0be606ea0f4c2a5071634b40dd86db03d2383a4d1c345066e0b524d0d1cf12b1266e63b92931515227e9498a0e875f0d5c1b9855922e6227c3ea87dd1f5a3edc1d7912693330d544ff4995890a213a4c6c55913b926161ab89da9173458c4fb474986aa271a30cc74900450b661f7837b030a060c067814108f20b6430c88b880672824019895a92ef1204242897692ff120424289ae92fb0df4383931e92e7270c8e7897c839702e44e3413d8d7204f40e549319f5a3ec42b48b1725b231fc296893092d3251c05c89f4916722cc4ad406d893219a42b483ef254604b45ba8fa700d9059e3a38166876305e41d84869885a21a2420c4f7108123f638688fc91db001447644f3885a13ca485c22312150dd61aa92f284b70dd412d492f86e249ea008c54f002101b6223806c922f0dbc1b983711521244e1aa9082835714fc0d5490f8e8e0f3c48741ab86ae06aa487c365115e06ec28e87230c8208b433c924291f70d5c53048ef90ee1e6463f91e125b21efc92844f586fe13d2036c3ef0ad20e0c036831f15be13aa098c131030922e62b488fa89eb0fbc2b48fb11f5a06140c180cf028204b4804865723e613d2457c36503761c92442c53d142521d61b788748093404402448758c6224ba42fc2df149521661b286b50e45212e18991830742202e1aa886682430d5c0904167a1121b4c0b345a38ab2168a11ac4490469058655d816116411fbe91c808680e715a47fc8073235d001614580048f7f050432b86c50f0f033c1d5478199723e323afc04107c51cde71d82031c3901ce7fc80728e5343b426346e980d205bc1c3433b84060cea371c15d0655191632284f0837b115c0de46118c22021a36ccff30e46153c909465183da194234fc6a9156d093624c824d211919ee384854f22ad161e24c85868c0b15ac302466384be2a0a329c5931fb9194636f83048c8b127c371463f8c2610e22d8c5690c0a1b74958403d808200f4260406780ce01ac8d0421b8ad2086a299c17306560c7a258c6d7010d0b661f7887482cb0594487424d849a130a106c34f05b21a7427742058a3a438200bc041241d003e0078017040608247444201840208346b482051d89005e00b8eae870f3fe483784f085b314bc34f834e855314cc951802682cf0f3c33c80870cca1fba0b0c35b149504a67ef83868137109c20d8d6c800b04a4002857502ce15d40ce809b000a04a45f882a8825315d40ce812905b2269c28283a7013600140b08bf1132e18bc4d542d98aea067404d82d917d61974094800502c22fc42d8848709622e845d345b181362fc4002812909622e847bd42d98aea067404d8bf1000a04a42588995148909de39684b8831f15b40ac818e8137026c2ba8276813700142ba8043013639243ac409b800a036c0218569054e04a42ba875905b2222c04d897f134e26ac1be850515a618bc57d86c5132e195c0b0828902be0c143228c0f2536437a16cc649087e4be47e98081018202f43968fc0813715d4002804301b604a40ce816f02c212c414487bf17421cdc04d8e6d13120b647a045a98a9e22e216ccb8f171a0ef45c5420f8ad647ea0e3c13b259d04a616c81c70aea00140b3819d041e04a425886c5074e26b42d8412985b215d4002819d02b20a9c58d84f10c9643841fd80c1025108be1178b1e838f15d40ce800505b2)) (q (ReplayFast.packedGroup 6 0x289c10881ad0fd607a2108c70902f20c4442382e5144a11fc5174207a02607a697b8a2e816301bc4a4806f016223b42ab836f09fe1e3451640b180de02c41ca8b210f561f8c3ec866903d215f42438485145a288c512853f256a08420f4c0b10722475c1ca84ff0a1206b40ac83d3144502c651681dd145d01be03780b1040e0e5400281ad0aae0e9c15a857910661db400c8395000a06b42ab83a70af2209c7d687eb10661db40bc839f12b6250c189839103d2252a15ac3950475081e1b781a9072a081c14c855912b50a661d3902306aa2512103c207047713fc0d6420786ca16a40ac89ad0fe20fbc5f083d30a3a0eb20c6c6cb03ed01be0c680b111da1c241b78e490be61f5c445806f20ba209c4198fad0eda469c269839e80df0a24037418d816206340e781a911160dbc0978505040e28240fb862f0d8a1bac4fc420786de0d545ec90230fc615643ec883514c504be4458a5b14d604bc50041cf90621a3496b418d816205e42b881158aa20d9439392f922da036c1a58712816302c44ac836f031a23b42ab8357074e04520c6c95906ae0e9c1ca836f073a2a1c3ee87e30d463edc3ec83af20ba06b40d48b0d12e604ec24c90cf136d02c60c688ed01620dbc29f855706ae045627f90228163073c08a836f094e469c27f86cb10fa21fc0fb87d90eda2b1c8c987ab087e121c058418d86de2aec1ce87e30fb2063429f820704234174003420786de063454386a30a7e07741038735035229aa103c159027612641c184c5219e40448e541dd8a7e0eba0c6c36f15760e743ed8fad031a001c3f581ce831b15c40ac818d039f06a453b418d86de2aec1ce87e30fb21f6c7d68559224e1cc43628657214a19742bd848717c2295a097c48521c504865048c7713f1045632e8a6909ee3e4c36286d10dd628f2087cabb0cba408a086c263019e1f12058cabb201629a4325912a80b30a641ac87dd00b21f2498640938a9a221a041c6ab026a02fa02cc7050fb61f743e88fb7047500761498a2b0322292414889ef03020a345928059050a007418b871b0fb61f747d88fad0f76020c5ef8b4516ca2afc0d882290b16146c06a4083851a281418b8059158216dc382828503020a34592871b0fc21edc3ee87bb0fb61f0400e844b01ee06c43a082291bfe0adc05986230c4e18b43bc80830126455455a409382ee04bc38c829d091e201c40e408383ba09942ec821080b30074148805915c6024c02c8b73050a2d1c1b7828d03022c845918291003a2a6445b80b10d0e020c56886050fb62e1c7d891068163007402c8285168e22dc1468b23052234ac041c22916e60dbc571914b16da202c0ec91f480b30a444f78285003a0a441468181012601645958b5917722a9c0d882290e0a05dc1bd810d0f0e02c469582912296020a086c3590c461a0434686430c6e1ee43d492ee81270a4414686e502322f3c2cf81a7200e1e1c3e74059803a0a4414680590f0e024c058c68f050a00741488525021e2b22049c059062e0a349768083803a0a4414687871d31016618b8181051a2c94142801d0c461a0434686430c6e1ea45a683990fba1eec02c8b45134a2d9202cc285003a190c34686810c6e1ea45a68623199d00760c8828505220a4c146818100b21a3c345902f003a2c745668ae3162229fc56b818d02421c141ad91cf0c6205dc1148865056a3ac200ec28d0522016481786850d161a3c142829301260604058808303f6007408a8cad011a38448f28ed91d9636c4228823d166d007600e90bb1a8102c60e78e990bee06c4560861c80b30464142829105260a340c0805901622c745668ae3162229fc56b818d0e0a0d6c8e78177151502c604181af1aaa303c10382091af2360421c80b10812361a041c38f062e2e245918b7f067e2d1a02cc093051a0a4414281810526073c09085f70106016472387590401020e56081810362187202cc291050a1f3c60780f71d323a4c6a8825101063a343468d3f00b204346d08429091118765a28897166d17de59581b1071f2cac1c78bac8197026c0654169801a00240b44121963a2b3457e8b1102422b5a2cfc6810d1a0332049c293022e024a292c7cf0cd2167a04dc525013626c2292c4150842108c6b844939b0223e42078d7481972a046bf40b197962cc45b08bc1111e2e92049c09303020a34148828509261a3c81780b10a4a0c6c74c80cb03622cda249c28505220a34049818101ee19a4058859f0a4a0c6c30e8c972302073489f802509262e0c088912d0e51124e7948f13126e124c77d459f981e198c23c452596e619040e74083810609421c7cb5917720cfe114859e81632b340588b10839f2e245918b7f168e04845b940b1963a18c449f4093851a024a041ce9301063a32049c5f70162060414881cf0d1a1a2c142868115ee188c49f8093071e1872049c1130e861cfc292851b067e027c04990271232131a30ec1190f9d17de0c082910d1a1afc2fb838b121d17de0c0862305220a1449f868d0d02044c345873f02320cfe0e7870b0f9e17dc89882f900260da430e834e81631a34340868b050a0a4445781810522073c345828515ee188c49f88dd067e0e3c3e7808d021e0c7c05884490a5a147c4c049198b9241ca457c1cf03022464457873e927f2c7457e8ae315ae0dbc66748af915e473489849198716) (ReplayFast.packedGroup 6 0xdec334810f0aee0614067812d176d117622e828d0b521174445899909862edc84144f58a122efa261c76106ca0dec2ad809f01b60b647d8879f0fb621f45ec832d167511762ad8005133222544a842df936a224c4d9422da1da15fc35c84c283ef044c0fb85a9154604540ee8a43130e2534116834d05531424520422d930e25342ad8579104e0d3414f8a41149a12040218f7a83ef044c0ee811503ee359c52184290752156c2bc88291f6e0b7a0fbcd6714960ea43b0837b0ab60a9c91382470af2033c0a08827149a24c4968862f15f60fec1fc8a310cae37a41528445088e186208ac06f03ba044c11681f7022a2ac4154845d09a60ebc0e489dc88bb044c03789d2855307dc08a8ab108ba0a3415484d390ea271a154c36f05511176558836f000a38343ee87e31f6e1f6457782a910ea121427a857c85531cd455641f793b604562d485350ec216a408a828d0ec226342d48935038f0dbc25d4115926a134a089c2a9038e07740fb8115079a117408984f394de0ebc538445d835a29bc14683cd0ef60dec2ad8577030a033c56483af0efd0a8e1d78b42822b06b41b281150c8e07a48b686b50d5e4be406d845d0a5213cc084847883ef0aa4523402b84521c141bd855b02ee15e4123862f03ee2bec01588270d921b1c32c862d0fa2207c08f82a2822719a438e80430ade044c86d873d071623f48ee42a9838e07741548525060610a41bd855b021e15dc0c280cf1156154a087c37b0ab6043a2bbcabb06f6156c7d887db17b21f542828b3c85d314144bd42a983ba071c2b482a90a4a0dec17485690ab624a42bb8579174222ac95a80cf0cae06143cf887d23c21dcc5da4577904e3ec47d680d51499149621f85690e120d9408a86470aa24be4040916d01b61e4c02386af0b4a0194054802285d31d840218ac90cd216740678113056a24a45d09226838f01bc0ee89d70606071a154c2e905510eb629f89da838f273c1538429075a13d45ec87db1f62185c56d81c70aa510a614688ec875b10a41d689cf06de3c5429285770ab2226439a8ac28aef0dbc087452582222b2227ac505150910a6214864725ae1254153836522da1abc35a864725ae1d8442c84d386de00144ee85590a6a12ee3a49022892b14ec4ea44298c8e4b5c3b08aa5155224f429d8577022a195c2b492f9228e036c21f810916a10f3629f8a6e875b14fc29d8ab687531414522438f830a3ea4067814125a10d3624c856907de027c21a83d11206111c06f8476838f0fbc04f88ab086a038406f81c686070ad4174c34d043508b603789ce83bb02c45054137826e05ca0e3c3cd004502c6058819701620a2c03781dd016227d44e4822d1392156c29f8711128e265450982e920ba15e400381c717650ba61af853f104e20a47d88fad1f6e1dac3519063141a46dc6af8494845b27d42ad835d0759071627f8006816301bc0ee89c90ab6283c1b883570faa224c7d88fa9028202c450a84d3176606ae09d83f6816307741ab855b06e21f547d88fa9028214fc3888579035620a4189831d1f6e2ebc35180b1075a28344f0813b23960a941c591c305120714181833705d20fa458f8a1283bb01bc0ee89c9143608b40cb84ff085216a41d48830845b17d41c785f5045a1d8425d438f8b3e156c2bc88271f6228741bf862f03ee4b6436281410ece28320eec38f1436149428281dc87a713d43ed438f80de0f4c4e48a1b071e22140f4859e871f168c1b8838f142e063450e438f845a0e3c25dc4bb142d168e5ab85a3104e4174420853d16aa07a45a945a39f623eb485090d3169208b45ae43d380de272450d85a9141e0f4c14683710b52167c2ad857910661db491f89f487a7167c00283d28b3f14ec50a43d38ab60f4c2bc452589fe285a269c06f1e2912ee50a88a51419123e810916288ff057c36f83050bfa13c21e9c8330eda0f4a214c50514290f5e1aa878887ab0d5429d908287a7458c4fa411586ca1c9a037c11500de064c50743ad912628520d4c193144104560c9811500de288208ac1a902290e3e3a38830822b064408a418d89fe063208ac06f02290bd64c48e6c822b064c4a68a4d0ab20454521853d090a0e3c00282f5148d0e3e242853d0ab227ec11491ef14960f4c51885a309fe141452385a91489045608a80050fae293452386cb09fe1ddc5254115949a05e44fd8571071e0454525438f887e15c41be81790a7e0d741d68a450cd60ad41088a47071e469c1eb8877234a334a1e9c37d054a443c3758c05019e1b140eb872f1f7a098a1d6c55911250bd627f82f525250e3e25987c4867f084486d42b5908e29e401342a9908e0844154406f832201ba134c31316d507a61b281e88423199c21f88fd0a5208541ea8cd2840f3e6479086f51f2107061aa8dfe80df01bc0e08a0a83d31adc8b641c180de07040f488ed03521f5c442905d104e3eb43f58a1c83d306a41ca89f5143a0d541b9839d0fb61f8c7d687d9234e404c0d681dd8b5228520e0c06f035202c650d81dd143901be058806f129102c6058806f0ae20dbc0f4836711da155c27f87d7144a14f4242905d204643a4413882d06420c741898fad0f821e0c4f18a1f0fd6055c8878a2f019e09a413181030cae075c05991290976219c36d85d72472021c0e0825483d30e544fb8bd90fb61f8c7d687d9040e))) (q (q (ReplayFast.packedGroup 6 0x2f6442f81bb159206aa0e3ca0714022fb44fd4131832e0acc0c1865d01a200cc27f82b301a202c40c180330aae47a40984183856603440198557099601bc0588183107207dc24a81c7139d08ee419876d04032f644e741f785660344019806f030602c44ea8841104e3eb494989dd070a1c720c1c2b301a200cc2ab80b106f607dc100853b020a222c500834901da2f6451b87db1f623eb40c281832526033c0a08a6b0c760e2c1f4916a84030acc068803309963a040fb80b106f6155c12392270af205040a280cf104e20cc3e0880f0eda08041148bd9146229140c68497149a0e2c5cf916b03ae1b1413284d70cae44d2100c2b301a200cc2658e810aae15e4413880f0f8202c41bd9227019e091c0a2814103ee05dc4fc8a0113f6125c0c68a0907162e7c2b7916b03ae420c3628321064a135c132880507ca195c21e41c197b22f9c0e041f7832e07dc5e4888a83ef0acc06880b10066132c74091e903ee357c4ad41ed86f6091c8f481eb828a252a0e5ca3d01da29ba0e1ca31148e03b627f80ec83770e3c5de4137826e2772068c28501a1063e53892d114b104f629d8505122504de2ac8373097504ce2828a00822714fc50340ed86ee051426d850f048d0346141857501a20672073cab30c2903460c880d101ce064c2ba80f305e1039e06882e705020344073892302d604dc089818f0b42454c1c6900725660d1419b81a313464b1c9338697027a16ac2fc83cc81cf039c07681330971063e152815703d6248c25c80e70265044e2b9886281d7279418989e681a3497c0898c711f9a032407585bf10aa03440b782c70386068c35191c101e606ec0c9838d03960de41e88ad904f104de0ac8137031d044e0dd8fcd158e03240c98c7123820344075816f035a16fc2ab820105ae247c08981ed085215ea100c19323820344079838d04760b5410081a323ce09e2100c193238208ec16a86b10d7206b42ab8c7102aa03cc0dd85750eb20e340bc8001059a0b2420983cd07e213246fe820105e607b21e6d171255629f211dc1ad022608ec1e684290af90de68e081bb03261a8c16a81cb835a155c11d81ca831f0a9c0c741cb8cba072c2bc41ed96520de42bd41cf813205ca0ddc70906ca073c152815703d631846ef823103da04cc0dd41cf8502064c8e08fcd08ba073c089c1ad0aae08ec445857907a61214089445d8326470411d91c1032606b42be8379085320cc3b688271f5a10a463b8019146110a600c8a4c87a7209c7d6894d0fd6256a1e6c1ad09fe15f41bcc8330eda27944f389df13e60de491f43a59ce63e1c2688f7a871f2cb42ca8bb483cf079c4ef41f5899207d21a4c58f0b22169a174c6cb15e50b7e2068f668397072c41442d99cda13547ae42d58d721ac42dd413da5b604f424542a39ea2135473141bb871a05e485981bb05a9072e7db88f50ed627e43178a0881c3191427640df879a13cc52340bf8a9a10fc07080df017e19dc01140db8e1615bc23e40438e9620c2019c0330086077403780db032e2f244aa865f13ae261c52e40db832e001a019c04301b6065c03781dd03960a8c002853d130e2514002853d130e357c1bd855b00660b647d88fad030a060c63f87bf15190b6643289a08547072c2fa87610a7a261c4ad81f786f6254c28282471f2618bc0a086c50ece252a0e5c197039600140fb41cb832e1d4c2fa8005089603244a0853503963772116cfb711dd07de4a089c723de276a06dc043032e036a089ca5b14c61bcc51a40db83ba036c0218d5f022608b456381f712a2298c315920912d907de6af811303ed08b62fa81f7911625444718a5a82270c0c5e4865d000a0dec2ad813115aa47a43cf855310fa0cb40898a76826325640988952835727fc530869314b504c63498944822729ac3498a0880570d7401540db808601bc4e98d5f02260c0c06d89dc82272f244ed40db8ab210a44e3835d11262752021c0db035a044c0ee806f026207dc4eb828d035614f41168043054508b64478a6e8087156c0d58abb06de010c2b786690e3a42241c591530b42195434882910bda0e7437386150fb61a6c7d88185019e43b423d8479088e0fcc2158133098208b450142a385462d02116c36f0a7a223c1aa879717ad06ae1468a030ab60dbc29e83550f12408c2408e810356294a0fbc0db148d06ae1d288308263036c0898a5c822b134c4ed410f93fe298c51a82290e45036e08a81f703ba01bc08780db08523c54098822d0a7a142416c834d03562cd41d78b3285b30dec2ad85530aee0e3a098c53d157619a4841850902620d344fe81ab911e165a098c37b0ab6154c2bb813081b710a429e898703561d842d4822d06ca156c2828553013e036c16c82df06aa280216fcfb115721f6c5ec8b3e845b14f42ad857910661db400c855b0a7a15e4419876d17b2072614889de835716a43b0855b035626b41748b7b07a62f620d5c37b0ab60a62087c11503ee07741bd811308ba23ec087822d11da45f47d88fa9028206ac0e4829f06920b7a116c10f158e23ec0ee837b0ab6130c7d881851f52033c0a08383045a0a7c5e28509210508b609d84990ad6429436986690459130e3ed8bd90faa2ce2087c55b03ba0dec08782df137222a426142df958e23ec841410f8ab623ec0ee889505be0a3408744c38a0a13d2087c55b03ba) (ReplayFast.packedGroup 6 0x3434e834f015a1644839804904a2036c2848a3314821d8c3ee8fb723e2295a06dce37057e3dda027c6690c061c2c006812126a61b6c36a846d08ea3e9c043852d07b2131c2e8804e810319a41c8860325ee15cc88782e51246454c0b59073159611ea02bc557158e15ec4148fb7035e04bc42f4011832601540bc82b500aa153406e83910ae605e401583970762036c47e849d00220da4301870b1592048489186db0429004606e8055005600440bc854d01b6127421f83b1072202048948131124612fc09c84c500ae11a401d84b882630204894801102f2153406d849d072e0e442b9870b02ae0554860812101d21c7c18f8820810305e42b988fd076210fc337864d010104862d0869d1ab1040e2a685370886024a06ec193024204c4081819100aa05e40d6856d02b2126427690a50bf20cac8e0838301ba01bc0d4896d158e1b142ac857b227a0f1c414837d1f6e47c45ad41a9824201540818191035a05e424c856d02b213b485285f90656037456383830d8a04c44a684a9075e14244d7413183262824090817900aa040c0c881ad093215b40ac84ed214a17e419580dd238206a453b8a1d23de298a06ec49901ba19ea090c103032201540bc82b511d5040e0c98191024206ac0dd80550056040c242896d144a290c0988a3502ae443c09a80e901de0c7c13b41bb92b6121453141ab835604844ff8a090a7a064c01589f703fa27ea0d5c193035506be5638557066229820d5c121005606ac0f481af21de290c29e84ff0d963e4c92f8a0e83572894510889b145d04860d58a09005627dc87781208357064c0dd81c7035607dc243819100aa43bc0bc81ed148107de0dd81c7090e064402a817914b207b62b8843f11fa084423a83230681071e01581c703d243bc8c988271f5a3f3444f41afa1de1fa40d741e99eea29320e3ca2f14420dcc91f87db1f5a1faa0ddc19302070644015810283573f3403741a98322256a081c95b22722522076ce711ef2133c7b140cd9096280a02ac055035603b402a810303520b940678a0100de285418c8bd9117e1f7432b8fb7019a47c43a38a68835303b4081819111d6155c037812f09fe15e497b865c81db470402a8103032200ac4758a2711fe0b9c534405581da064c0818391005606a451083a90d524bdc52588730c06397443586c514621da402a41a982060e440d4806f25ee180c3628319073e1f743ef8fb70ed221cc121919e83534704076412f86324cca090c19313f5043621b8a0681db064c076806f021a040c0c881ad108220a47db887325ee292a076c10d0322064c01581a9035a2104415876901da497c51840ed8d5203b2086c191072a06b442088330eda04342ff806e821b06441ca81ad108220cc3b685ff03220e540d6884110661db401589f7247e0db492f8a1e820704840c88a0114d6254c086856d032629140978373247e1f6c3f08fad0f062a3432b90c1256a033c528848721c6040c2a0865c821b048408681ab83262912086c12114ca29ac0c88953140200ac513812f06e604c491f8a370fb6055c7d687c1224e2a343628657060a075c92f8a1504520432090c121035606ec0c98157221e283c52689fb019e08a41d4855906fa14ec2bc8f93104e1b143e0825c837706ac0c98a4d14620ea429d862e835704840378353030606ec88780cf073a1f6c3ee87c10356145428b855914120dd450e41bb824201bc0d585150a2e15645048a3f05fa28720d5c12100de060c1a9839d0fc61f643b9418386de0dcc50e41218322064c09091c1035904860c9802b1082209c4198fad0eda497c09081ab030606be5268c77146106ae5178c77143d060e4868bc7147d04c663b83a1121903b6187864e81a3121c24089608163011c8b4404386aa2a42019c17b093a036a015c0ed05660344037804300560eb401980b120ba20cc3b68bd9139e0acc0688033016201bc021802b075a41744138fad2526357c4ee4043808614f4098802b0566034403781e913a5010e15980d1006613fc07682b300560344019855700de02c42bc88330eda010c10040ed856600ac068806f138d010e15980d100de00ac098805d0066155c2bc88271f5a266c02189dc80570acc068803309fe00ac29f818301da0acc06880b106f604c409d80330aae132c1778113158e072c55d8bd9112a0a643ed8fb11f5a3ea40c292930282033c53b843f07ee2e7c2b78ca708ed00ae15980d10066155c2bc88330eda20a47db80b106f6489c067818301da06ac5ec8a4b1176217c0158a43159229320d5ca071c1a27ea0c1c2b301a200cc27f82b301da034401980b10306065c089853f06f60e9c8bb80d70f3a1e7c3e1887d20f64a4c32b8a770e9e476a0c1c1970566034401985570af220a47db80b123d20d7c09880ed03da418c35189450ed62562076c2b301a200cc07684ff035503b6159813103064b5c311805d0d6e0d9406880b106f605dc09d8033099614440e180ed04522f641aa848d0fb61f440d791d281db03b44fc41ab856604c40c1805d01a202c41bd80330aae15e41238833028a1db40d58bd9146106ae098805d13f1060e2fa81318566034403780330aae060c09889d5138e1a4c4ed413183060acc068803309961974740813105660344058837b030600cc2ab92270af2033c41488331f6e1db42ab818d038e)) (q (ReplayFast.packedGroup 6 0x156c0158a21009e033c02b8a4d00aa0bbc52580e5141e0dec919882280ab179402a4057802201244e7802b144227ec02780cf24a21e643dd8fb701ca283c02b829113cd015e1148359036237fc12080b30c464be48aa8a4b10e6291202ac6470e8e0f3c1358ae90666484c085873280a3054409a4049802215d40ce80510092013c00889c70236274c02a80e5139208ec08a905d0e8e275c8eb833302cd0156024801113a6046c01589cb009e277402a853501ca43bc045834d13ad01260088f15009201462ad804f019e0dc40c28fb10fb600ac86488b88093013c008802b138e272c02485150a2e15642ab89dd13ae397407289cd05fa2722024c0110056272c4e38049050a27245ec87dd0fc63edc3ec877323e227542f289da809300444e380cf13ba03944e481210452275402481d109ee140c32b89d7256a2742027c0110aea0674027805100ae016c56483090ab601b60158a2113f6290c525884f11fe1204523806d1481015e028804f00ae0a1403cc0ad0022481c5078a43149a0dec29e818d148e0d3414f82a9218d016e0088051139d015e008804f00a20a144e789fb141e29341bd8303148e4a64518889f031a13fc365887b05de205484787c325f20f940a0808308f2023403c865703ae4bf2028c05b00ae0a14028802b01020c240b0809f017627dc58a8a06817714f4015888f0f1228b406d81b1052227c204fc9f51122286a040c02b144a0c2458a8a6080b7015c14280510022274c4e483090229015e1428051009e020402b809f00220d3490d83ff122e00ac05d805b01ba27da02dc53d02ee0d541148bd90f12420c3ed87e301b63ec47d687d9033e3ea40c2814100b603640668707224e47843e885df09a2196408f86950dde28a2066d05d031d02ee0828a1c813f0d340158a2514c643bc52e4057869a004401589dd00ae272a040c28500a2013c040809f019a037c08780df06a614f405d89fc821f0d4c29e87890902036c0d8829113d1037e29e802b144627dc24083d6819b14f40ee8a1106a602ee2408788813f2664008891713fe284c531810f17b21f6c7d6912723c21b1432b92e908f2329c4924081850a004402880810117046c4e889c713922774240823b1bd9020600889d280a32b240278051013e0f2426c90a9087610d405d867d225a0202028c04f050a04ac181855b02ee004448b802b025a041409780df0fda280c51488d7019a4be40a68319045228e405980830fb624bc965830103820144045865b0cb20a740db88e90f2104be015812f01aa27da097cbd90fb63eb49494105820a0772096c3030056282450e8a2f025a4be405981c1052206c44f9412d94b229c453b84fd0f0904ae142804f02431534008802b1396271c4e4835304522f643ee87bb0b1606c414889c4820705f4081411b8a7a274a082d0ef142d037650180d5a1de2822040d2cd07e60c7a02bd0ef13ad013e040804f148a013c056855b020a15e44148fb70f76209c7d68fb102ee00ac02b8a2113f622ec521885f06b20a14507822906f6091c0c2814100b603641848a4d0e0e47847c9865b0cb21c6432b86c5053a0a6c1d586ef148e090411f8497089e201202bc04f015a156c0828579104e3eb41428a0f06f62b24526805723c102b600889ce81030ea4027c081009e222c056813300562f0c4fb40ad809e222c05680dd14b6244c06a8a6b09fe2994247855b0af6120440b8a5081ab13fc532856b01aa2854447830914d103568fd8b1501a903761aa804f1116141484140db8382115424640d58e8e090a056c04f06e2156c05681410d9902b60158a27144a156c24789271082288c9688a28809f00ac02789f706a602b43ed9223062e0722056ca010a7600ac4fb8fb11f5a2b245e18a0909ee03542b48a02809f013c05685390a2214ec06d88cf06aa0dc42ad81771f623eb47d4818500b60a1450a8bd9045203643ee87d10f760a7414d8ac90b1629ac0db81b50e621d9432d86590b1902b6247855b0af204f405680db8fb62f641428a14815b0dc42ad8fb11f5a3ea45648a6b0e5e0354268856914c9022e0bb870705d61f4414d814a809f0dc40158a27230a3ec47d68ac9009e28bc27b80d50ad228a2040c0110a6a022c00889d313aa00ac4e5849500aa02042be88410902275c4e886690259022e008808b15920122045c9d509ee140c4e888ab13ad0206148808a80e700ac4e540578cae04148a3818d148d01560088136809f00ac51383d513ed01260088495026d00460c980dd0722180c362866925ee00440c88055005603240b08369158e0204079806f0312012402788e117c2015c8f888710eda01cc284878f20862902039c85b0cea0c3c51840578aea25fc48889b4809f0e44301818901de03a418f92f7009e073c259814f026a0abc8a986e720e60fc456590ea809f0e4430180f3031203bc074831f0cd24bdc2b9870b02f2015c09a9353096611b423a804f0a5a00f202bd153024241cc0068bda809300ac02a819101ba020497b80f3031201bc07780e9063e004433484a702fe015c47588e109322f8403980490966046c0568ac70a1229045a5893b14ad02b60648dcd1c6e39b4769802f00be051c0958790809300ac02a819101ba02041c8860325ee0da407981890cd20044037805711d62f8447080ef01d20c7c0b0870b02f2) (ReplayFast.packedGroup 6 0x1e2b08b26800b001c13e8004805710fc429400580b603640c98005099600ac048405b81160342002c005143a00ae082805b01b201bc07b800711da23fc07b80d900de01cc5d187db1f5a02b4015407380e6001c06c87d7149501ce07b800711da00ac06c806f21de03dc00388ed00560df4521853d0319016e015837d0116001c06688ec805703640c9808b000e23b42ab807901b201bc072853f000a037c1b7802b10321fcc24386230126022c00388ed00b601ca072c079000a001c53b87d701b101e606c806f0116039400388ed02060d4c03c402b811600aa082c19301b1040e06c819301bd0396002853d14c5036604580d881bf001452640dd9792067206cd1a3000d03361d3818c815b001c94988ec80e70014535402b92b6001600280730056036413e806e80e7001403980df00dd01ce045800704fa00140ee800711da01cc056894901ba272a056c0051abe262c17780cd152501ce00287470f422fac03985390159037e115800681bb22c451640db866e31e2002c0d925ee001206cc08b1abe3c52002c0d91abe022c003800511fe06b206cc0071abe022c00281ad01b2036c1d3865d158e3dd432584872152295a06dcd5f011600140d680d906324ccc82e40d99abe292a068c8ed000d033627f91e8818f15442b88df30e2502ee19a8392815f1b2c3678b94812742a452c4091820a283a03cc36f00f101ce1b386490e8e1b64039408b851a001a040c4a1120501fe08180928023002400840738e8e031a019c54d006501b6020842d1f8212d4035852b0b9e16241ef405582f22af2024c5430e6900460068744800f001c008806d011601544e3855b00fe0124503802b13ee2514242807280ab001c03689fe8093001c02480d900da01fc008854f11e6022c4e38a0906fe0154040897712f2121c5974081a41206345014055800e012406c854f11e601b400889c70ab6282403f857b104e0a7c02a407f8a7a27fa036c00701b2004401589c713ee156c0368113140e23fc8f88a0310de1f642bc850914f227f2036cbc900910156504827f1405001e036805500920364015808b010202446af853f0e22156c03f899514c6289449c8823045a001a03fc53f0e22256c4a4893900fd024606c806d01020d7429f871510de1f64045871120ba042a040c08b01b201540248081019202445638a6112b2261c05c8485143602bc53b874f041e07146ee40af8ab615ec413829f076e001a048c0491abe01b402480d90a9e1d4c8f5863506c21c9435986ad010e182c04580550ab6004429483f108720a0c95d807b012203d406780af254611bc05d837f2322311c36588888177298c13d8a1c8103022c06c806d00aa01240158bc9068202045e48a2d06b2256418184d9000e072c12984ff07020a5c06d8a1b01070a044f8407fa412001a036c08b00aa156c06c802b00da1c4403f894f1446265452788ff021501fe036853f0e22022c02a855b00920364008802b00fe20a47db88231abe020a03fc57b0af2121c24084fd02162542036c08b00aa0124036894f14ae2f24527853d05060332036c06d051e0122036c02b011601fc51689590b2e27c4243857d036220b43db806c80ff022c024802b179202ec24380d113c61184512807f0172041a068c0bb090e03642a7804906c21d4c39286a300aa14242be8283104e20ac7d887690fea03744f040bb80921d4c01583611292142405d40819abe29da039c57b15ba20a202ac0491abe0124147802b01b203443e980df00e600444ed8055138a273404080e480e7004403940df80920a3c045804901b200445e4824901921d4c06f854f06c200ac8ea810c81a301246af801113a200ac008808b139614240688049011600443a98bc9019209246ee40d1875a276c41180d110dd04366d481b11389034606c8011075a1f644c6857b0af2034427e810b8606001a072c9d709fe036e0d8831b1d21036606d80d91401036e06c80db01ca156c01589f7021a1dca072c0d901b6022c0248bc90506251429d89ff130e27d206ec31b2681036e00889c701b3036402480110056275406d80dd1abe19745138a6b14d224e4411822d14c903765e4888b14b6261c1418a1481b70364045895281b3022c06c80db00561afc00885750a0a1aa489b8f9681b7004401580db06ba272c2ad889281b700ac51640d98116036c06c850500922f2406487530a7647a41418a1312d2037206cc08b01b1036e0458049179203243a9801101b604942828ddc81bf0324015895d024a2a5406ec4851ba5036e0458011128102ee4a1925701750366015804912921d4c1b0828f1286495c0d8831b1d310336508896d0c55020e5168949144622b44e58a2f090e020a05dc1b11d5502b60ee89491396261c512409f9d923d248618e62811b3bcc78e84af1c4d022e0cb804880ab47c443587cb0d4e228c02a89f28107156c31585b480ab0d640d880548103057c1c140798aae13fc47b406d8636084a02dc43710810156186930c809f08444628b50809301240088f148093004402489cf0ab600ac51089fb06b20154027805b1496224c0368a4480b71d1c8eb83330716059c0e1404f80920154521853d0022273c2ad804f019e29341bf80e516e24944913807909021e7c5228a4110fa13dc1968a4680af3df47a184571b9d01560088049139e)))) (q (q (q (ReplayFast.packedGroup 6 0x53c05c812b058102e60a381b1089608e407b80c90172049a045c0e902aa051c0d883590116071c07187bd0f761f2c3ee82c302570c9c63a410181ee03a40a381b1089608e406480b90fa63682071c0f701d205540a381b106b2112c11c80c90172038c11f862306520cbc86487dd0f920b045a78127029e153c3e981011b45049e25784ad1b4632d46e341018d461be4390868f1b4903a6074807d01ee49840e740e9847249b206cc14901720412068c883116a012c7dd40b38a8e455a03dc60d0c2101e603c813306fa04c203cc37306de04b2039c0b900b900de0ca803680ab12ac0f440378326055409580d900f603a406781930322034402a80bf006e47040ac856d029203940c1810b021e0d4c1cd922d0fb61f8403c8783038204040598171024e0594039872d25f2041c24181048257064c0c880d100aa02fc8e0910f20620dac07780e50216043c0e08353056103be0c9815481b303640774127a14a46842c384c520e611cc3ac8d4e81df05640b940d98316064c0688055238203640aa80e50216043c12d81c081b3064c0aa819301a2064405f805501d203bc18f8127019e47040ac80e50216043c0a7814d06a61aa43ed87dd0f821f243d882c481a3064410040558322080406c80550322064c05f803701a2041c112818481a3056449180550322064c0aa80e9017e00dc0fe812b01a2041a095c601073e1f7c3b480e5029e1c0c08340d980aa056449185b12382064c0aa81870d8a033c0c88037017e069c97b81851f9604aa02ac1590cc100de0ac924f006e0fbc3f884f10a3a14bc24f8055221e0b947ed896a806f064c0c88195017e0564927856d006e443c1729031067a0ccc1a180d9214a086c32983de81b33f047d181e705a601ca01bc1930322065405f8159249e470407484b3054e12840b191af08e600dc0fe81b507c23e8c2e281f70dba01cc384827880e71d6406c403782b2493c25984a1235e0fe40b182a7019e064c0c88195017e47042b6817900f605c488591ed006e0cd41a2806d114e01dc0aa85cb0ba601cc15a831120ce0954107810480e70e7c3ee8fb703ce01cc0ee8107245a3c742108f22818f1f5c063427b814649ac1fd847683ef05cc8e68387044e07da0dac75d246a0f720c2c1851de23bcc2108ef4830b061478584171e31061620d84151e1904de1a988d124321c5a095c185025606d4478813684f305e421f855109ca437213bc26b0816361a135c25d04ca10842048d7884cb109421182de84bb124c47c842708223d7a129cecf1dc21354725424991023c22123cec303fe0492108c6cf05d1072e77b8f0f08a636f20c6c1cb02660dec0c641e7a37e0f747e0891a82af13ec94f40d58d4e0d5c2aa892f04221f72061c047222d017602e89c7032a055a02ec157018601743a68a0880bb017450080c302ae091c3a889fb140e1a941e0405d9142055c0cd89fb01aa0174503824904a618944ff405d82ae066c4fd81e714064a6487789f900ba27da129c157033627ec4ef8b030031092606a828113e903560ab819b13f603544a280c3076a1d4450341e78932055c2b180c30eaa16a44fd851913ed03560cc81568187091c4fd815703ce27dc1248a030332157c4a280c301a90926124815683cf055c0f382499192055c2b1824713f60dc450085850a96012450341e782ae280c0f381991289079e2af824713f60dc40618a090d96469c94c919110fe27e406b876d13ea00640f340c3848e27ec0ab802113ea2254472835115760c4c06189f8848f066c0ab42438506042a11dc54911b633e2116ca8921023f82115c5492245084e4598a62842314348d440bf82aa080418c80e4806700cc05f8ac8841f071c0ab810b111e0552100c07d029107f624c8532835f0c540d7400582aa00141ab91b483ef1f3c0a341ed886201041f041bd847a06f20f4c41b0fce3f9c0e24005800a2a3a0c0c005030107760028b8283a3001424441cf800a452a0e5c005153d07260029262838f001453941c5800a142a0e1c005092107060028a3a837700145b641b7800a2e6a0dac005172d06be0028b908357001453641a9800a2f420cbc00513b1063e0028aae831b00145534189800a2eb20c2c005174905fe0028b7e82ef001459b4167800a2caa0b0c00515f9055e0028a0482ab00145244151800a237a0a7c00514cd05260028956828f00144f7413d800a2c4209bc005161104d60028b62826700145ac4131800a2eea097c00517a904b60028b66825700145b041298412080c74341259dce3ab40fd8f2282431afc350411f8152042498440898026111c044411b8eba012c4694115800a06645dc41138e1a1c3c043410f800a29d2086c06b07f9042e0028a18820f001452a4105800a297a081c199003b001400e40e5800a28aa06fc0df152e1a9454d40df8d4e1a7a065c0cb0f0232e479186f71f39032e351883d19723e3c37e8f248137032c04d80df136210647a440df884a3a0a06cc0050d7e2332068c0cb01363c6420f8ef2819b033458c86a715c1033635286a915c901ce002899100e6270202cc36d00b102b62b285368127157c0bb87050a862aaa02cc35b07321734289805881230dcc8d3408b86b61514318886d065e04a203ec00500f901e6187814880e721cc4dd4007800a001a037c36f186a45da02dc55f1129) (ReplayFast.packedGroup 6 0x33c06b8197006e248c0d581411049022e003805985120172029c01102aa052412b82dd00fa014c47880b904cd001e08b81030566001c0e0801102aa0d5405f810b11aa06ac077819700b2052414092910116033c082856f25a902fe00881550206001c0e0835500b2052405f819700b639740d540bf800e0704081801102aa0dbc02c822906aa08e49808573017e033c1cd88bf0fba1f7c32b87690f461814894874703561b140e392f5056e03c4353814f0c461c041a08254820700140088155021e43bc0d5803701e700440ce40598566040a003c2dd000e03cc008815500fa0394185801102aa1a9c02c411781ca044603e80f3800a0522078c673127503b67c08122813303b416c84d1099a399a00dc09900361cb206dc0650201036607880ad03b2200a05ac45f016902de9549120816b1a2404d40ab9b8a373c13c8dcc80f3159402190812225010e2b286c301564142019c159010900767478296802b0a1c00a8f0309aa3c7a00ac4cf04910046149801103360522008c19b0486004411480428023004400a80330326090c00e804302a2065c07980d706f60d6c0bc81a524a202dc05a829d05361e643ce87bb0f8604ac12082630c4e076a021c28b00b900ce1478146803b0a3c0a3828b002a06c402e401585260804072401180222f240e340118326066c00a828b002201cc14980c9226e36a4147828305160a4c0a38201039a45244b7829304020a2c064818b0636039200ac015051e066c0a3401583360a2c03e805d03620392008c01105160a3c0cd807d02ee04f40bf81b106b2357c09780d9032605e40c740118336090a002c181038e0a140858293000a05541b78048800b0a440a78191051a0a4c00e8011028e0a1400281050066005402e403380f224840c64005851a0a4c0088147050a0014019807900ba00540c4812f035226643f240158302071c8e788710eda010c0aa4005800e051400a8673026a017431880048067007409d828d24b2007435c86b1022218ec2de401182320044149818100661d62008c293003a0a3409d8161028a0a9402881730022045c088815b258e036c0114161803a04ec78b8d69022e4bac12d8f20828b07240d78160826b063409e8189036e04d40c781a90abe051493c88d0835f07240d742ad82fa05ec39642a9808203da151c041008a0f72150c2a105463d140ff8f76854708b40fe8f4e85433da479d81dd1ec101162a38044853f3d5c0ee8f8c85330a8c79b429787fe18220e2c3ff0389070e1ff81c284ff0ffc1f54107883a041a13cc41b020d09de241810684d7141c08342658832041a130c417020d09761df810684b7108c08342558a02041a122c411020d08fe20781068477103408342378816041a116c409020d086e2038106841f101408341ff8806041a0fec401020d07de213810683e3109408341ef8842041a0abc607020d035618c80d481030dcc0ab401b8036020203bc11300ed0426084834a822b04544d441ed8b8a07b2025c04b07be0f8425b890683d3044c33841e78e9a1eba090ce39024236620eec415020d01fe24c8389214a054c03f41d9894616ea0e7c20522d2119c2778441096106ee27084e70789062e6b1818b1a86365a04dc09b0876041a0d9c4550595038e071854b0401069e35286a71709062e07e80fb1a6d040621c8101020d061e072815521de043a0c2c1cb1b6611446db4183877a041a0bcc2a11bfd059e31e82d682c708ec870822d1a2d02c61ed83e10162313a0acc51d241505364a9813780e6296a099c333066a08640b782fe8243115c22a8e2e820f041c090890914ad04860908a410336041a096cfa3126504860968121142104b60968a590042041a090c1210266253c3888fcb020e0dbc70680490fba29447db813713a2225428686290bce1a8c44e8a22826f04b452c86bd020d04b6083812d0266253c1da88c3020e359431287db0ee2293a090ca530242296436591f68243048408341338332041a090c121025b06544e84121804228443a6837b0242294c6af8a41059e096452b804914a10486265880081ef0f7c94583dc806307fc018823d0f4e212447340f39abe043a077c0f3260103763a882bc818f057c36b82ad214a048205cc1c103b2042a00ac35706ba059a003c1c7025a031c06e8007051604b403e801500a703941a98154802b04b403e80e5025a071c06380dd000e01f40a381cf04fa042c0aa81c101ee091409b87db0d8a3ec4496810f05b61b4405c8196800f051c003807d00ba022c082400780fa1c243a983610506090c92b80530746001c0f781f1002600542cd8599046d001e06c80f70192001c6cf81d90381001e00381d9062a36aa003c0070375037609681c7018e03745e4900c81bb2f2407b87d71f9a0a52063c1c7025a03bc06e817901ee1f5c2b880c71be64304343826081bb04b407b81c701ba03be077812d051e403206cc0f701b103be09680f7038e4bdc03e80ef020a0704072810f06160a2448680c900ba01cc3ee8c1512fa0a04085413181421e92096c1c70302052206cc07301b205da095c35d036618b41204127806e0672080c25d04d6099413b8d7681d3164c1dc40e38a960602056c549087e02b205cc0370359022e072808b028e06c405c82f701c6071a05cc0e902aa051c0d883590f7a1eec08087cb0fba)) (q (ReplayFast.packedGroup 6 0x72606e81b302e205240dd816f0d1a065c0e0814502a21a2c06f813b0d5236fc35382771799071e18783191725070e9208eb4838317247fa41bb8932069209dc13b053e07bc1308f4e829306cc0a280410b960524346811a80ef06a497385f900ed06ce0d981c10d16040407881bb0d1a06120ddca9d237e493c01381ba838306cc0a291d90d1219f4215846d023506de11382811ff106ce04d8689252a02d2073c1b3036e08b407341b79de207fc78041b58bf24d1406541b39e063c2c0fe8ef2836306c47a08f37046e3d220d8c1b11eba083c7b841b183fa09847b340b395f22ec418a8039171d001e0598006810b0214003400f801e001a016c02d000d06be115800683570aa400341a9a44a001a019c033000d01160228006834f0a8c00341a5a23e001a03cc079000d010e021800681b3036400340b7816e001a0cec909000d058e0b1800683374474003419983ce001a0acc159000d02c6058800681ef03dc00340dd81ba001a068c0d1000d065e3fc8006815b02b400341959196001a0c9c8c7000d06464018006831f3f84003418d9002001a0c4c905000d00860108006830f1e2c003418584b2001a0c0c8c9000d05fe45a800682f30b3c00341779f76001a0b0d0ad000d056e68b800682ab3e6c0034151989e001a0a7cd09000d053667c8006829341b40034147905e001a0a2c563000d04e62b28006826b151c00341338e9a001a096c567000d04a63ab8006824b0654003411b8b0a001a08cc583000d045e2c08006821f152c003410b8a92001a084c26b1751039e0ee8eee81cb1b2c08740df87de10ca066d0cb000d031e80080068177082c05d40099bfa002488b40bb83861dd491440b38a961bb2042c4a1010901f602e89a112a1015601c815f0d062f8201fc60f0d121a0c11a81e8807b3bec7918f1d00aa38aa01cc0b30012057c003803d000a02ec04b8171008200fc01d900100fa03343a880c7054a0b5c08b833306c60aac01c8ac50cda478c87880df01ca02ac135814c81cb07bc0ee8dc91c063d5407d811881bf02544a889eb01be368c12880fb1bd5037e0ab80db9baa04147c440c7817602cc04b80cd00fa00fc0208009007a001c0cd8005006e15a40af80c70d7e036c343868d23c617549418a8281b71afc1b486870d1a0a5432885d5010e15fc11990e4819b1a3c03ec0b301760104003803b007e05c404b803d000a00dc2b4815f205616143fc80330a9601f436286df001e18542e080cd25361a147cd40cda00219b413e8f9b019e1afc09a8109019a37940828eb4819b037c8c8826b034e2f72007c00f03e619b48788f9a801f1afc09c800f019902fe0858129024902ee0598007033600142b4815f017634242c2924f017d02ee34780b302be493c04d40b3800e057c059815901760fec8f18cc30d06036a05dc0e501ce001c05984a10046056424f807b017605c4099811681770a9401e815f0202026c26f80bb0259039e00380e508fe0a9405984a10046056401e80050ad2057c05181730236026c34180e723c6137c05d411b823643fc7d181b5015222f468b92d51fdd039600380b302b21d44059800702b21a3c07280b2827b137c06540e5800e00f40ac815f01ca137c5f740e58d7e032a059c15f06560394059817d026f05ec01140e5800e15a401e819b000a00dc2c2807d026e039209dcf7f1e8a09e47bb40e59a1215a42c2854b0d7e04e406f8639209e0dc46df827701c904e67cf8f9703de3e1209bc007000a066c68485690b0a00f41ee80bf02be0cac11280a2826b1afc7a98f971bba38fc82784af026d02fe05f809a8167001c2b4815f09de0214195803d0b06009c01584e507ba111c011816502e20146347809a807b001c0af805109320cac013803d004605f422380b2807b001c2a3815f093204e401e8172825f096c11681dd1ad504ae06681278ea2001a03dc6830d1208d403d41239e0a07b477740f181e2048c67a81f717f1048e12d81ef180103c60788bfc8233254402e80950c6209ac4de4117854a11fc2b1815f246e44cc87b8199042e0c1436b8087007e111410f827a82231b2c4ba402d88ce0814232920d088200b4042410f8aba0dcc5f9410b848e3a5a084cf8303ba3d62083c26b14b5041611e805c8207018c92240f381e63d046b682451e6903ce079810704363d72079cd7503fe35fa078ccf103e23412002c199000903be108834681cb14e47fb893b1449038e0e581b3030902fe05f8e05016902fe2a38126816b02d47a98f7b04ca362a05ac0b51e8e096c6b940b583ba041c6c2408b866644ca03ec51d02be146c08884ef0a92151c0da847f01c6147c03e809b10c2057c152868501162bfc45e83330442039a045d0bb1f9d01f6088858301c6151c0af851d0a3613bc27682a502e2499c1998aff21e244147cd4053821202d2003c005000e00440a4807d00a6065c01b81870355014e00890d0800f03cc045801102aa052403e80e500a60704003805d01de042c1b780bf0e8e071c078822f020619a441b410380a607040a4807d01ca00440aa80ef02160dbc0a38317017e1d1c0e385b7029e24ec29c8ccf0c461dbc07840bf80a634ac0e0405380a6042c00380b984fa0172029c01102aa052403e80e5121a1f6c3e080b90116051c029819c817300440aa814900fa039448687db0f9a) (ReplayFast.packedGroup 6 0x49400881450d1e046c0cb81550a42148c430929b04da09cc0b3827d06d2083200dc095003602341308edb1f123e2c7538dd503f616e200dcf0b1da63dc417a820315d5003e06e803d02e206ec014816f002200140a28055003606bc33686690cce00e498480e11aa61a1c342829520a6003a02ac029000a004c34280de807f05bc01481f500720fbc0b7802903ea05c40b280390e5a0ab400284f1235e49dc2fd82fb05f21b5c296852f04de00fa026c11d0093426413f403f90a2092c0648215033500de012802902de05c42658ef31cc638c408e803f009207d401c804d1e6e00dc0308f4d0296178484887fb04fd00de024802904be00da026c16f005201240fa83ef007101260b78029004a3bcc01f81711c62398c08e8125000a132c764805f02961e5484887b30ff6027c0248037121610bc94d8e9b04ae07ec0ef40498996040c79b403f9cc60b7417081f51d9100de0128e010052001401b803b007e01ac1f780a2807f05bc6614037804a00146e38f4101f600f4232809512a100960148005006e01ac02480a30076013402a8db3018e00946fa803d01c600fc7784025800a00dc0148049009a01540b78e4f0072132475c84cb024a05c4711802505da3bf46528ca3269a046477f402580be354c745819f023a01ac051803b1b66009485e87910f2a1d6c3d980a71bea4a6c23982571df2178c0f24055802205c401481bb009200e4265826b01660c741898aec809b013402481dd000a00dc0358029014600ec01c84c91aa605c40dd816f018e00f412880551c2a386c09082e103f62baa02ac1dd09560ae402a8dad037a3b5a02ac1fb13d9013602481dd000a00dc0358029014600ec0b881bb018e00f4071922b1c4901261f78036807f03ec4a84037806e037c0b78085006e1cb48d785310a5a147427881450bda00fc08d403782de46bc28e80390056033427885ed028a0132015c02b03de0152015c02b045a077479c402b810e3d0a009c00b0026028a014c037011e00a404b816f007a00ac8d78085040a008c054818e80570284014810b028a009c047852b10ba025c015806d027900de01e81af005100c66ee8dc30dfe378a014c1710142025c07b81bb0072004402b8029006201fc0248089021209ac5cc8313006e3bc2044c1b11b7e38242fc92ff02663dea03fc07f1e160224521407f8376041a018c1710142025c07b81bb00ae00a408380a100ae03740b8809701ee06ec014803d0072023c0b78011000a01fc15380490512008c0d880c905021ba410f81a323be11cc04e82611b8e3b2474d8f4b00623d3204ec0db1d4d023677982611e3101fe35f807f0c7202240468a5a81130c64134407f82763c7471e8e79044608747548edf05720b845b54057807a05c4050809701ee0044002895100ae01fc04a8289019101fe06e8951037600e40ee807f0d7e413c0448efa80ff00f40248289019201fa02bc1710376028401c8011000a015c7788f41011309ac4ce8313134d01fe0ee81ef1eaa11546e4402b828a052409b802a80e700440004057813a00a4050818312a500de78682791e1500a611280a1089600a401e807f006e025413c80b0806f0284039844b005209dc03f8037007a015c04480b18432028413b81f909963b1c2ee8ef102e205bc71790931cc1022604e844b019208e498480a5260e028413b809703f209740c1827913aa381c06980d704323b4c0d085dd03c21eb4807875b04e209440df813f1c6e0474127407f8142112c01482771e86060c03f82191da901fe05080391e1a05bc73782e1146d015e2258473023e015402b40738142112c014814500fe01ca043c1ff1ebd01ce0508277013a112c984807280ff09dc225844708f6047c039c0ab051201ca02ac1b1047e09e479a404980aa000401e8049016238144958119008e4382024c04900ef1a3c05a4049809217bc86680558072015432992d302d61a3c0cb40558b86171c3be8192809301549698055000200f40a280dd009204cc08d81590a3e13ac430867913464a5a024c0dd00aa0124000807700fe17b4430861504420b5a03fc14509d641840ac8683254101de06e82a7007a051430580e1022605bc0ae843500ee13ac830853102b2127c0768683010e268c3104077828a138c43082d70286052480b4055809205140b5803309e217b4026c13301c101260af805500650006000868f0309000600081bb02e2026a000c089028a173c000816f00ce14ac03b40018112173c25e8499009204d40a2817302ba054c0af84e901aa000480b804d00fe05f4022853707ea112404386b101a2074a06ac4990092022425e85cf007a035435881a307f214a43f740d58932022425e8173028a057c02481b7123a1f3c274814101ba04d409280050576250c03f817707a2011c0788471031629ec1e181c701aa279a0bbc4bd026a037424c824d00890226181817702d60222068c1b705120752044c17702fe12640a286e30fe20c7c013808901a10526085817d1fa901268d7816f020100f60a2868d023614e40d9816f032e054422c868b02e205240dd80dd024a0044002862303820b5c01e80491b7e07240e189ca83932e0406f827683872c2c5104049931e25744c9898b06e2012201ec1b302e2116406e8149037605bc346819703820b5c34580050996072482781c30079))) (q (q (ReplayFast.packedGroup 6 0x1a5c7fa83cf01ba1b8200ec0e9032a454a005c08500da040404d8b1307e60fc40ce8143019a1bc42908523241e011c018800b1f0e3e846c980bb1d6d002e04d920f008e002c35f891502022c4c0928143003a2b14348847300d10076144917b04fa007407a8068810b04cc844406d8202026c5898011035a1b2c1f8819d077601fc04d81430202032c704920f0b9e245435f90950d76011c08982d111b21a6419c821300620464238806d1bf101fe4df89ab138613ec24b880c80db062c07e86f71a7101a607c80fb01fe351a00ecdaf1a7637846cd8da71bb61774235820b0b660072033c43f027223040c84063854a329c58092ae80c319b44b7405f821e049c3194055829a02b402383e10b26163c40484a4809704e4025404d9b9a371c0fe8dca806f00dc75340499f223d4c1308f7a807f0a6401f84cd099e399201fc16d1cbd00de1308e9a806b371c1308dd480671a3c342802d88da0332015c02b036100a60138017024a00ec085818f2246019483885c104ea0362012c10b08ca118c34485270235005e079812f01e6005c6b781fd1aed006e2f58190802b17b400280110d1e05648a281ad002a006c7bc80991ec609140b78d82803700542f685eb00363dac11d81fd1b12210c7a8401b802a17b42f581dd045a096c79e88431af5005600280110bda1a3c0ac9145035a17ac0cc860d0be2005400d84cd1eca096c6be4015835a05bc182801501de0c74057401b9eda3dec26a823b1cfa05bc6c5401781e608ec1328f36801b20447344003800a05bc014800d005e06a427891af010a14bc298849f0036005c00180670e5a0094767886903ea49dc17d82310df620ec7b44025805200340b78005005e06a403380850e5a000c00b801b235e127c298852f03da13c401281f524ee0bec118883b0dfe1bf47b740258dfe3b42001c00d000a00a4017804102e2017c265817102de00340028029005e06a40f6801b002e00d40168003235e127c2788011007a00cc01b8edd1c963b6c2d780610bb6009413f87fd108a0c5414b40378dfe393401b85e120d63b9201bc025062a03aa016ce1d0dfe387a001c035002e006c0b780050052003401791af093e14740d481ed010a13c40b884cb05ba00e415586df0e5a00f401980a5006e44cc360802d0006387c70b8e21041204aa01bc5d3196a050c05e81ce80070aac16e91330d821bfc0014035802e05bc0028029001a00bc8d7849f0a6214bc27881a903da0214020817109961f1c03481f524ee0bec051802305ba08c4052883b005a1bfc26580030dfa3902001c0030dfa3ab2001c0030dfa39fa016c02d1cea38ec753800380c20474001402d805a1bec71e402d8bb6009437d8e78804b01840264017803600340b78005005200bc0d481ed02e2132c01280171d7e389c72a8f031e3207d408e80610bb60b74024401782de0014014800d005e0214012872d014a006c8d78531035207b427883bb02e2132c00b81231d8238a472b87c703ea04740308e9305ba000e85e819f006a000a00bc16f000a00a4006802f010a0094396801b235e127c298852f09e206a400b8ebb03ea49dc17d823110761be4783401782de0014014800d005e009401e80850e5a006c8d785310a5a147427881a902e2132c2ed802d03ea0b7401b80170df23c4c72c8e2b1a4e018488a40378bf605141e581e9220a08d2016ce451d7a018437c8ec3002e112c0e84025803600340b78005005200bc0d481ed007207d475f8ebb047e3b0200dc16f000a00a4006802f035207b400d803f006e0094116823f1e19009601b803f0bd2018c00d81a102de0014014800d005e46bc28e81a903da0214278817109961cb413f803d0fee1fec40d81c5004a00b472b4025899617a4031827f0ffa21140eb81ed0df2009400b875f028602fc2d68296804b018c22583cb004a07446df402d814a07b4714811d095a1d6c7918035002e00b402a8e92806f00fc2f48063003605bc0028029001a00bc8d7851d035207b40b884cb00ce09fc01e87fb0ffe42443da86fd0dfe00dc170883f217a07ec7208e19002e49340164037805e06a40f684f1006e39fa033c00d000a00a4017804102e2017a01fc00d000a00a4017804102e200fc02fc1ab00af49ac0c7403f807e006c006816f000a00a401781a903da02140b8872d007a015c37f8e6a80af02940d091af0a3a06a40f684cb00be0b8437f8e35023a42f43c886fd0eb63dbc01a8017005a3a7c02ac0bd196900fe00d816f000a00a4006802f09e206a41dd81230df23c1c01bc5cf004b03747fa401b800a00a4006802f02de05c400d80251e0500be020806b085a028a012c041028a132c01280a300ce01ac0f68fc11ece1bec7b44025885a21a4734833b1c65006e006816f09960f9403185e9035207b400d8e551cea080c012827f007a1ff473b88450b5e0a5a012ce75046e39b200dc00d02de0f940d481ed0bd2018c0b884cb00360fb417081d70ff61ffc84887b50296078c08e8736803700340b783e5035202142f48063034200a40b884cb1c4e047400d827f0e5a1ffc0528765005e00d46dc924d1d21006e0f68f19046e3c2a007c88d05c20b8c73d400d82de00a40128037007e00f40078be1035e00e400291e31aa6004c984801b02e206ec06e800502de2f8401491e300d6028c0068d530072) (ReplayFast.packedGroup 5 0x9540ab933d006e07ec76d4013800a00540018001001a031c0118139000e06b412a800f013600d402480131aa60c1c086806b00d21a3406581b5063e414c970400f9d4201da006c0150046000400281ad000600ac00b802502de003412a804d00d2009c00d8305007e094c229800f15d5009e2f8827d03e5003600a801702e2039c015800d0be218542e1805f25a6131401482a0801b005400b816f000600ac01280e70046000400281ad00360c1401f806103ba07f413b800d063a2e3200dc015005600040164015804e006c00080150202010400ec3df0b9e0074065401b804e001401d802700360402013c0050006000485b802f01e200e40c392f9000a00bc02190b7035a009c12a80cb040e43fc08b81731542166c21f80ec8073001401790b7000240445898139031a04940038047019643fc25a8173008a2a840b492e10116018a011c001004600e485b803d031a3824023c84d01d2493c1ef4043909a03a40258172807b000c08590e10d1a033201cc023000200140d68039007a006e00d90b4807b000400281ad004600e4080803b8082015a01cc001002a0404020816f02e20f7c04c81a701d204cc0ac4015802a42d2011c001000a06b4011802b002e05bc04c802d8bda007430a4029863a18e2011c005035a06340118dfd0bde01d430a80e90d1e0e92011c09b060e3822001c02300760014001802900860194016811e8053000400180290056008c01d8fc107c20f9c2c9858f030e1b840654029804600ec0018005007224ac01480230076001400080c5023e01e201cc0230076001401c80c5261232b40518171034a056424d807a807300e4001800508be00a201cc003004608943478015216a0582016c27502720cfa011c0010006008c080802d0d06019a016c003029e008e00b80c30201000e00080030046042c0028a892102058c0a7805302b5000e00080030047001406283fd1bfa163c8a8809b023e00ec03c4003824a0014000810b0c9602f40608139019a009c001817b004601ac03880f10d064302001c1af087e04e402a804f0b1100060a2802d00a200e408581510252000c013800100da00f4023845b017a24ac3c9810107f6008a01ec039007a0532036c0510072042c01e90e1028a05440028df10d0e430201cc051005a01cc30d8e05007204cc092800507ba00844b786f103261cec0aa4039805a014403983db0c36381401c865301950146001802d016a000c028402d828a01b401681510d064ad2016c003005a4a52030c31d062a265a016c06d0c1e00440008125000a10ac1f180b700c21a3c016406d80064762034c739128500c62e784f90766)) (q (ReplayFast.packedGroup 4 0x2532003c00712b5003e0ce8009000e000c30980a101360eec0088187026201fa003c00d0012001c1f28011001e0494009855d0d96434c43c88130cca254a009c95f02ea258a007c0030012184c050809b079204944a88941001a00241bf801f00b10036004800707ca000c30980a1013606740088115001a270c2ae8373234e020443b89bd1f6e0f24144807c801b0674099812512ca04b40c489bd114a0032004c19d00122562006c195133d0026004800d0e56003c08891f6801f00241ab87e5001b0034099895a801b0034004800f12b6157c87d80cf025a046c28f92a4801f04944a0400d824a067400887991f6e00344b3812d02660624577400d9f621f6c004835706e20034099861f073500360048181019a256c2af8fb10fb61e6c4098357004206540428b750d8a0f94006849703d61372006c971130623444ce400980222532003c003014218fa001c011000200340038003194e00f48088009044e0104480810c8007000c007810b21c2064433f814e801f001c01981010082000400e4007801a000400180070056089400b4007800a06b409c818d018e001c007809b060e04341448af7043e004c10982551c121b2c01b81051e55004e055803503de07746e4400d8002008c00a800d0026003c0028ca7035a026c6a9806b0146) (q (ReplayFast.packedGroup 3 0x4944ea814717da21c43b68e0d139100160928011000a273c0088005149a001c5218009033a292a004c37f00021b2c0088003003e464402e80d704fa283a003c005024a004400080030272273c52686cb2322033c06b92d5141d00160ce80010006001400380910d964af443f91f701ae1db450d80190105001e5fa8005000e0004001805b05022872003c0010006157c4f98a77063a01bc9978a1d019e04e496a8a6310ae02e2002c001024a261407289dc8003000400880050359000e0028003002200240508613001a003c4a88007025a04cc01081890512032400980030136000400580310371004e02e8969111e) (ReplayFast.packedGroup 2 0x49400281790006276c0008003000a04b4099818902f229a445281951479000e00280070006000409681330312004452288a5032a28c2001c001000e00140968133031200840c3800306ae016c1ab8a13142a125c27d8093101a11347bd4007800a04b409981890042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29030 : (runProg 6 (evenMask 217) (s29030,get4 s29030 0) p29030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s29030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R (R Z5095 u14 14) u78 78),Z997,Z997⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨Z2628,(R Z7130 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z3978 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5208,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2041,Z6380,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7490 u92 92),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4274,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5372,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 Z2250 60),(R Z6624 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7697 u92 92) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4817,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5623,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),(R Z6857 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3393,(R Z7806 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),(R (R Z5116 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1835,Z6080,Z1835,Z1835⟩,⟨Z2731,Z7224,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4129 u14 14) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1267 29),Z5258,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7539 u104 104) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4427,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z5432,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R Z6672 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4848,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5710,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6948 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7842 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R (R Z5138 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),Z6172,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2771 120),Z7280,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨Z1328,Z5306,Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R Z6528 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7582 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4751 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1491 93),Z5497,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,(R (R Z7741 u104 104) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z922,Z4896,Z922,Z922⟩,⟨Z1733,Z5756,Z1733,Z1733⟩,⟨(R u113 Z2549 113),(R Z6990 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R (R Z5163 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1971 u104 104),(R Z6250 u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7354 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4170 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1368,Z5345,Z1368,Z1368⟩,⟨Z2230,(R Z6574 u108 108),Z2230,Z2230⟩,⟨(R Z3046 u124 124),(R Z7616 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨(R u93 Z1530 93),Z5546,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),(R Z6817 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,(R Z7773 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z959,(R (R Z5074 u14 14) u78 78),Z959,Z959⟩,⟨Z1762,Z5935,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z7025,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R (R Z5101 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1823,Z6020,Z1823,Z1823⟩,⟨(R Z2651 u56 56),(R Z7146 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z166 u12 12),Z4002,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5221,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6408 u92 92),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 Z2877 120),(R Z7500 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨Z1412,Z5377,Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R Z6634 u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7703 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4826,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5645,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R Z6867 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3412,(R Z7818 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z6096,Z1839,Z1839⟩,⟨Z2744,(R Z7242 u92 92),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4135 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5267,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R Z6500 u92 92),Z2150,Z2150⟩,⟨(R u60 Z2962 60),(R Z7549 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4506,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R Z7724 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5718,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2519 113),(R Z6958 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),(R (R Z5143 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1917 109),(R Z6192 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),(R Z7324 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4154 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨(R Z2188 u108 108),(R Z6540 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3004 60),(R Z7590 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4755 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z6747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,(R Z7748 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z927,(R (R Z5059 u14 14) u78 78),Z927,Z927⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R (R Z5176 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,Z6274,Z1975,Z1975⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7363 u108 108),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4183 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,Z5353,Z1375,Z1375⟩,⟨Z2235,Z6584,Z2235,Z2235⟩,⟨(R Z3050 u124 124),(R Z7622 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z564,Z4786,Z564,Z564⟩,⟨(R Z1552 u78 78),Z5588,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6838 u64 64) u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3333,(R Z7779 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z971,(R (R Z5078 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1788 u39 39),Z5960,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z7084 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1011 u24 24),(R (R Z5105 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R u120 Z2667 120),Z7161,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4016,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5234,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6424 u108 108),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7515 u92 92) u108 108),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4314,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1418,Z5385,Z1418,Z1418⟩,⟨(R u45 Z2300 45),(R Z6648 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R (R Z7708 u92 92) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4833,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1595 93),Z5658,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R Z6880 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,(R (R Z7822 u64 64) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6132,Z1860,Z1860⟩,⟨Z2754,(R Z7250 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z244,(R (R Z4139 u14 14) u78 78),Z244,Z244⟩,⟨Z1304,Z5283,Z1304,Z1304⟩,⟨Z2157,(R Z6510 u92 92),Z2157,Z2157⟩,⟨Z2982,(R Z7560 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4556,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1483 29),Z5468,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6704,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R (R Z7731 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,Z4867,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6970 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u88 Z1135 88),(R (R Z5150 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨Z2779,(R Z7344 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z303,(R (R Z4162 u14 14) u78 78),Z303,Z303⟩,⟨(R Z1354 u92 92),Z5328,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2199,Z6548,Z2199,Z2199⟩,⟨Z3018,Z7599,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4759 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6795 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3304 120),(R Z7752 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z932,(R (R Z5063 u14 14) u78 78),Z932,Z932⟩,⟨Z1753,Z5802,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R Z7014 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1181 88),(R (R Z5182 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2021 103),(R Z6358 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2828,(R Z7375 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4188 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R (R Z6602 u104 104) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3056 60),(R (R Z7689 u92 92) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4792,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1556 29),Z5601,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6842,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,(R (R Z7797 u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z984,(R (R Z5086 u14 14) u78 78),Z984,Z984⟩,⟨(R u103 Z1797 103),(R Z5986 u92 92),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R Z7096 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),(R (R Z5110 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z7209,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4122 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),Z5242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4414,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u60 Z1426 60),Z5401,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R (R Z7712 u92 92) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4839,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5673,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6909 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z7832 u64 64) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5132 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z1869 u104 104) u108 108),Z6150,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2764 120),(R Z7267 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z263,(R (R Z4144 u14 14) u78 78),Z263,Z263⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨Z2179,(R Z6518 u92 92),Z2179,Z2179⟩,⟨Z2992,(R Z7578 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z500 76),Z4570,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5479,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6724 u108 108),Z2329,Z2329⟩,⟨Z3244,Z7735,Z3244,Z3244⟩⟩,⟨⟨Z906,Z4883,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5745,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6985 u92 92) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R (R Z5156 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1956,Z6224,Z1956,Z1956⟩,⟨Z2802,(R Z7350 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z314,(R (R Z4166 u14 14) u78 78),Z314,Z314⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨Z2211,Z6560,Z2211,Z2211⟩,⟨Z3042,(R (R Z7611 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4766 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z6807 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3313 u124 124),(R Z7762 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z941,(R (R Z5068 u14 14) u78 78),Z941,Z941⟩,⟨Z1758,Z5842,Z1758,Z1758⟩,⟨(R u49 Z2576 49),(R Z7019 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1200,Z5193,Z1200,Z1200⟩,⟨(R (R u103 Z2026 103) u104 104),Z6368,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7380 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨Z1401,Z5366,Z1401,Z1401⟩,⟨Z2244,(R Z6610 u104 104),Z2244,Z2244⟩,⟨(R u60 Z3066 60),(R Z7693 u92 92),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4804,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5610,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6850,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7801 u104 104) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z989,(R (R Z5090 u14 14) u78 78),Z989,Z989⟩,⟨(R u103 Z1808 103),(R Z5998 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R (R Z7121 u92 92) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,(R (R Z5096 u14 14) u78 78),Z998,Z998⟩,⟨Z1820,Z6008,Z1820,Z1820⟩,⟨(R u60 Z2637 60),Z7131,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z3979 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5212,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2043,Z6382,Z2043,Z2043⟩,⟨(R u120 Z2871 120),(R Z7494 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4278,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z5373,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2253,(R (R Z6628 u64 64) u104 104),Z2253,Z2253⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7698 u92 92) u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4819,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2477 80),(R Z6861 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3395,(R (R Z7811 u64 64) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R (R Z5117 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1836,Z6082,Z1836,Z1836⟩,⟨Z2734,(R Z7238 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z190,(R (R Z4130 u14 14) u78 78),Z190,Z190⟩,⟨Z1278,Z5259,Z1278,Z1278⟩,⟨(R u109 Z2128 109),(R Z6494 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z7540 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4444,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z5438,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3206,(R Z7720 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4849,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5711,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2516 113),(R Z6952 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7848 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),(R (R Z5139 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z6178,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),(R Z7291 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4149 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1329,Z5312,Z1329,Z1329⟩,⟨(R Z2185 u108 108),(R (R Z6529 u64 64) u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7585 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4752 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1492 93),Z5498,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6737 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,(R Z7742 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z923,Z4903,Z923,Z923⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),(R (R Z5164 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1972 u104 104),(R Z6252 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7355 u108 108),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4171 u14 14) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z5347,Z1369,Z1369⟩,⟨Z2231,(R Z6576 u108 108),Z2231,Z2231⟩,⟨(R Z3047 u124 124),(R (R Z7617 u64 64) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z551,Z4777,Z551,Z551⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z6831 u92 92) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,(R Z7774 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z960,(R (R Z5075 u14 14) u78 78),Z960,Z960⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z7026 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z5102 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1824,Z6024,Z1824,Z1824⟩,⟨(R u120 Z2660 120),(R Z7150 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z167 u12 12),Z4006,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5223,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2052 u39 39),Z6412,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7512 u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4294,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1414,Z5380,Z1414,Z1414⟩,⟨(R Z2264 u12 12),(R Z6636 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7705 u92 92) u104 104) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4827,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),Z5653,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3413,(R Z7819 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6100 u64 64),Z1847,Z1847⟩,⟨Z2751,(R Z7245 u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4136 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z6504 u92 92) u104 104),Z2151,Z2151⟩,⟨Z2965,(R (R Z7551 u64 64) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4546,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1475 29),Z5459,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R Z7725 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5719,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6960 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1124 88),(R (R Z5146 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1924,(R Z6204 u104 104),Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R Z7325 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4155 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨Z2189,(R Z6542 u108 108),Z2189,Z2189⟩,⟨(R u60 Z3005 60),(R Z7596 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4756 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),Z5522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6766,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3294,(R Z7749 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z929,(R (R Z5060 u14 14) u78 78),Z929,Z929⟩,⟨Z1750,Z5781,Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z7002 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),(R (R Z5177 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1976 u104 104),Z6288,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2822 120),Z7364,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4184 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z5354,Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3051,(R Z7626 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4787,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6839,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,(R Z7780 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z979,(R (R Z5079 u14 14) u78 78),Z979,Z979⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z7088 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,Z6052,Z1828,Z1828⟩,⟨(R u120 Z2673 120),(R Z7162 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z178 76),Z4023,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5236,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R Z2056 u56 56),Z6426,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2895 49),(R Z7516 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z390 80),Z4362,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u60 Z1420 60),Z5388,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2301 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3180 u64 64),(R (R Z7709 u92 92) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4836,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1604,Z5661,Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z6883 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R Z7825 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6136,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2757 u56 56),(R Z7258 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4140 u14 14) u78 78),Z247,Z247⟩,⟨Z1307,Z5292,Z1307,Z1307⟩,⟨Z2159,(R Z6512 u92 92),Z2159,Z2159⟩,⟨Z2989,(R Z7563 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z488 76),Z4562,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1484 93),Z5471,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6708 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R (R Z7732 u64 64) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z896,Z4869,Z896,Z896⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5736,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6982 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z5151 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,⟨Z2780,(R (R Z7345 u92 92) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z305,(R (R Z4163 u14 14) u78 78),Z305,Z305⟩,⟨(R Z1355 u92 92),Z5329,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,Z6550,Z2205,Z2205⟩,⟨Z3037,(R (R Z7605 u104 104) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4761 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),(R Z6799 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u120 Z3305 120),(R (R Z7753 u64 64) u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z933,(R (R Z5064 u14 14) u78 78),Z933,Z933⟩,⟨Z1754,Z5809,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1182 88),(R (R Z5185 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2022 103),(R Z6360 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),(R (R Z7376 u64 64) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4199,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1384,Z5362,Z1384,Z1384⟩,⟨(R Z2240 u108 108),(R (R Z6604 u104 104) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3060 60),(R (R Z7690 u92 92) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4797,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R Z6847 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R (R Z7798 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z985,(R (R Z5087 u14 14) u78 78),Z985,Z985⟩,⟨(R u103 Z1798 103),(R Z5988 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R Z7099 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),(R (R Z5113 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1832,Z6068,Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z7219 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,(R (R Z4123 u14 14) u78 78),Z183,Z183⟩,⟨(R u29 Z1260 29),Z5245,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),Z6436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7524 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨(R u60 Z1428 60),Z5407,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),Z6660,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R (R Z7714 u92 92) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4840,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5675,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6915,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7835,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z5133 u14 14) u78 78),Z1102,Z1102⟩,⟨(R (R Z1870 u104 104) u108 108),Z6152,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2768,(R Z7272 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z277,(R (R Z4145 u14 14) u78 78),Z277,Z277⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨Z2180,(R Z6520 u92 92),Z2180,Z2180⟩,⟨(R Z2993 u124 124),(R Z7579 u92 92),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4600,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6729,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3255,Z7738,Z3255,Z3255⟩⟩,⟨⟨Z907,Z4884,Z907,Z907⟩,⟨Z1712,Z5746,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6986 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,(R (R Z5158 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1957,Z6228,Z1957,Z1957⟩,⟨Z2805,(R Z7351 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4167 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1359 u92 92),Z5340,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2212,Z6564,Z2212,Z2212⟩,⟨Z3043,(R Z7612 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4767 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z5540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6809,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R Z7767 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z942,(R (R Z5071 u14 14) u78 78),Z942,Z942⟩,⟨Z1759,Z5845,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z7020 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u88 Z1228 88),Z5196,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6374 u108 108),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7381 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z357,Z4254,Z357,Z357⟩,⟨Z1404,Z5367,Z1404,Z1404⟩,⟨(R u60 Z2245 60),(R Z6612 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R Z7694 u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4806,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5611,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6854,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z991,(R (R Z5091 u14 14) u78 78),Z991,Z991⟩,⟨(R u103 Z1809 103),(R Z6000 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z7122 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,(R (R Z5097 u14 14) u78 78),Z999,Z999⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨(R u60 Z2643 60),(R Z7137 u104 104),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z164,(R (R Z3980 u14 14) u78 78),Z164,Z164⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5215,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2045,(R Z6400 u64 64),Z2045,Z2045⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7495,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4280,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),Z5375,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2254 60),(R Z6630 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7699 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4824,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5637,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6862 u64 64) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3397,(R (R Z7816 u64 64) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u88 Z1034 88),(R (R Z5118 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨Z2742,(R (R Z7240 u92 92) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z194,(R (R Z4132 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1281 93),Z5261,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z6496 u92 92),Z2133,Z2133⟩,⟨(R u60 Z2958 60),(R (R Z7545 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,(R Z7721 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4850,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5712,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2517 113),Z6953,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7852 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z5141 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6184,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2773 120),(R Z7321 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4151 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,Z5315,Z1330,Z1330⟩,⟨(R Z2186 u108 108),(R (R Z6532 u64 64) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,(R (R Z7587 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z531,(R (R Z4753 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6742,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,(R Z7745 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z924,(R (R Z5057 u14 14) u78 78),Z924,Z924⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R Z6993 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u24 24),(R (R Z5172 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1973 u104 104),(R Z6268 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2818 120),Z7360,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4172 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z5350,Z1370,Z1370⟩,⟨Z2232,Z6580,Z2232,Z2232⟩,⟨(R Z3048 u124 124),Z7619,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z554,Z4782,Z554,Z554⟩,⟨(R u93 Z1533 93),Z5579,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6832 u92 92) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3327,(R (R Z7775 u64 64) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z962,(R (R Z5076 u14 14) u78 78),Z962,Z962⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7035 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z5103 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1825,(R Z6028 u64 64),Z1825,Z1825⟩,⟨(R u120 Z2661 120),(R Z7152 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z172 76),Z4010,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5225,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6416,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7513 u92 92),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4306,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1415,Z5383,Z1415,Z1415⟩,⟨(R u45 Z2297 45),(R Z6640 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7706 u92 92) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z760 80),Z4829,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1593 93),Z5654,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z6873 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R Z7820 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨Z2752,(R Z7246 u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4137 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5278,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R (R Z6506 u92 92) u108 108),Z2152,Z2152⟩,⟨Z2978,Z7554,Z2978,Z2978⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4551,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),Z5463,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z6686 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3233 u64 64),(R (R Z7726 u64 64) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6963 u104 104),Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1133 88),(R (R Z5147 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1925,(R Z6208 u108 108),Z1925,Z1925⟩,⟨Z2777,Z7326,Z2777,Z2777⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4156 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2197,(R Z6544 u108 108),Z2197,Z2197⟩,⟨(R u60 Z3006 60),(R Z7597 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4757 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6770,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3298 120),(R Z7750 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z930,(R (R Z5061 u14 14) u78 78),Z930,Z930⟩,⟨Z1751,Z5800,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z7009 u104 104) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1177 88),(R (R Z5178 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2016 103),Z6350,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7370 u104 104) u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z343,(R (R Z4186 u14 14) u78 78),Z343,Z343⟩,⟨Z1380,Z5356,Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3054 60),(R Z7629 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4789,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R Z6840 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,(R (R Z7781 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z980,(R (R Z5081 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1791 u39 39),Z5978,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z7089,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1016 88),(R (R Z5108 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1829,(R Z6057 u92 92),Z1829,Z1829⟩,⟨(R Z2678 u124 124),(R Z7180 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z179,Z4028,Z179,Z179⟩,⟨(R u88 Z1248 88),Z5238,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u49 Z2908 49),(R Z7517 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4382,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u60 Z1422 60),Z5389,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2304 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3181 u64 64),(R (R Z7710 u92 92) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4837,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6888,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3428,(R Z7830 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6138 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2762 120),Z7259,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z250,(R (R Z4142 u14 14) u78 78),Z250,Z250⟩,⟨Z1309,Z5293,Z1309,Z1309⟩,⟨Z2170,(R Z6514 u92 92),Z2170,Z2170⟩,⟨Z2990,(R Z7565 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z489 76),Z4563,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1485 93),Z5472,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6712 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,(R Z7733 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z900,Z4874,Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5737,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6983 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5152 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1940,Z6216,Z1940,Z1940⟩,⟨Z2785,(R (R Z7346 u92 92) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z306,(R (R Z4164 u14 14) u78 78),Z306,Z306⟩,⟨(R Z1356 u92 92),Z5334,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨Z3038,(R Z7606 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4762 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6800,Z2382,Z2382⟩,⟨Z3306,Z7754,Z3306,Z3306⟩⟩,⟨⟨Z934,(R (R Z5066 u14 14) u78 78),Z934,Z934⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨Z2574,(R Z7016 u108 108),Z2574,Z2574⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),(R (R Z5186 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6362,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z7377 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z347,Z4214,Z347,Z347⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨Z2241,(R Z6606 u104 104),Z2241,Z2241⟩,⟨(R u60 Z3061 60),(R Z7691 u92 92),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z618,Z4798,Z618,Z618⟩,⟨(R u29 Z1564 29),Z5606,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R Z6848 u104 104),Z2435,Z2435⟩,⟨Z3353,(R (R Z7799 u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z986,(R (R Z5088 u14 14) u78 78),Z986,Z986⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z7118 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5114 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1833,(R Z6070 u104 104),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z7220 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4124 u14 14) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u29 Z1261 29),Z5247,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z6440,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z7532 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),Z5410,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,(R (R Z7715 u92 92) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4842,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5697,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6924 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,Z7840,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5136 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1871,(R Z6166 u64 64),Z1871,Z1871⟩,⟨Z2769,(R Z7275 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z283,(R (R Z4146 u14 14) u78 78),Z283,Z283⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨Z2182,(R Z6524 u92 92),Z2182,Z2182⟩,⟨(R Z2994 u124 124),(R (R Z7580 u92 92) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z505,Z4602,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6730 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,Z7739,Z3258,Z3258⟩⟩,⟨⟨Z908,Z4887,Z908,Z908⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6987 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,(R (R Z5159 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1967,Z6238,Z1967,Z1967⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z7352 u64 64) u92 92),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4168 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,Z5341,Z1360,Z1360⟩,⟨Z2215,(R Z6568 u64 64),Z2215,Z2215⟩,⟨Z3044,(R Z7613 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z547 76),Z4771,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),Z5541,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R Z6811 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R (R Z7769 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z943,(R (R Z5072 u14 14) u78 78),Z943,Z943⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5197,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6376 u108 108),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2867 120),(R (R Z7382 u64 64) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,Z4258,Z360,Z360⟩,⟨Z1406,Z5368,Z1406,Z1406⟩,⟨Z2247,(R Z6616 u104 104),Z2247,Z2247⟩,⟨(R u60 Z3068 60),(R Z7695 u92 92),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4812,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5615,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3385,(R Z7803 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z992,(R (R Z5092 u14 14) u78 78),Z992,Z992⟩,⟨Z1815,(R Z6002 u108 108),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z7126 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z5100 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R (R Z7145 u104 104) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3996,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1238 88),Z5216,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2048,(R Z6406 u92 92),Z2048,Z2048⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7498,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4288,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z5376,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u60 Z2256 60),(R Z6632 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7702 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z750,Z4825,Z750,Z750⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6863 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R (R Z7817 u64 64) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),(R (R Z5120 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨Z2743,(R (R Z7241 u92 92) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4134 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6498 u92 92),Z2136,Z2136⟩,⟨(R u60 Z2959 60),(R Z7546 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z459,Z4475,Z459,Z459⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,(R (R Z7722 u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4852,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1647 88),Z5716,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2518 113),Z6957,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R (R Z5142 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6190 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2774 120),Z7323,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z296,(R (R Z4152 u14 14) u78 78),Z296,Z296⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨Z2187,Z6536,Z2187,Z2187⟩,⟨(R u60 Z3000 60),(R Z7589 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4754 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6746,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3292 120),(R (R Z7747 u64 64) u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z926,(R (R Z5058 u14 14) u78 78),Z926,Z926⟩,⟨Z1737,Z5768,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z6994 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1171 u24 24),(R (R Z5173 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1974 u104 104),Z6272,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7362 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z340,(R (R Z4182 u14 14) u78 78),Z340,Z340⟩,⟨Z1374,Z5352,Z1374,Z1374⟩,⟨Z2233,Z6582,Z2233,Z2233⟩,⟨(R Z3049 u124 124),Z7620,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z557,Z4783,Z557,Z557⟩,⟨(R u93 Z1535 93),Z5580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R Z6833 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,(R Z7776 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z967,(R (R Z5077 u14 14) u78 78),Z967,Z967⟩,⟨(R Z1787 u39 39),Z5958,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z7060 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1010 u24 24),(R (R Z5104 u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1826,Z6030,Z1826,Z1826⟩,⟨(R u120 Z2666 120),(R Z7156 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4012,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5230,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6420 u104 104),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7514 u92 92) u104 104),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4310,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u60 Z1417 60),Z5384,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R Z6644 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7707 u92 92) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z776,Z4831,Z776,Z776⟩,⟨(R u93 Z1594 93),Z5656,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,(R Z7821 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R Z6128 u92 92),Z1854,Z1854⟩,⟨Z2753,(R Z7249 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4138 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z6508 u92 92) u108 108),Z2156,Z2156⟩,⟨Z2979,(R Z7556 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),Z4554,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6688 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7730 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4866,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6969,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,⟨(R u88 Z1134 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1934,Z6210,Z1934,Z1934⟩,⟨Z2778,(R Z7343 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z300,(R (R Z4161 u14 14) u78 78),Z300,Z300⟩,⟨Z1353,Z5326,Z1353,Z1353⟩,⟨Z2198,Z6546,Z2198,Z2198⟩,⟨(R u60 Z3009 60),(R Z7598 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4758 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),Z5531,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6793,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3299 120),(R Z7751 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z931,(R (R Z5062 u14 14) u78 78),Z931,Z931⟩,⟨Z1752,Z5801,Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R Z7010 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1180 88),(R (R Z5181 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2020 103),Z6352,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2827 103),(R Z7371 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4187 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1382,Z5357,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6600 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3055 60),(R Z7688 u92 92),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4790,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1555 29),Z5598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6841 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3341,Z7784,Z3341,Z3341⟩⟩,⟨⟨Z983,(R (R Z5083 u14 14) u78 78),Z983,Z983⟩,⟨(R u103 Z1796 103),Z5980,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R Z7094 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z5109 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1830,(R Z6060 u92 92),Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z7202,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4043,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7519 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4386,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1424,Z5397,Z1424,Z1424⟩,⟨(R u45 Z2305 45),Z6654,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),(R (R (R Z7711 u64 64) u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4838,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5667,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R Z6890 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R (R Z7831 u64 64) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5131 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1867 u104 104),Z6148,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2763 120),(R (R Z7265 u104 104) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z259,(R (R Z4143 u14 14) u78 78),Z259,Z259⟩,⟨Z1316,Z5296,Z1316,Z1316⟩,⟨Z2171,(R Z6516 u92 92),Z2171,Z2171⟩,⟨Z2991,(R Z7566 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z499 76),Z4568,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z6720 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3243,(R Z7734 u108 108),Z3243,Z3243⟩⟩,⟨⟨Z901,Z4875,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6984 u92 92) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5155 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1943,Z6220,Z1943,Z1943⟩,⟨Z2787,(R Z7347 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z308,(R (R Z4165 u14 14) u78 78),Z308,Z308⟩,⟨(R Z1357 u92 92),Z5335,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2210,Z6556,Z2210,Z2210⟩,⟨Z3041,(R Z7607 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4763 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1504 29),Z5536,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6805 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3310 120),Z7756,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z936,(R (R Z5067 u14 14) u78 78),Z936,Z936⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨Z2575,(R Z7017 u108 108),Z2575,Z2575⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R Z5192 u14 14) u78 78),Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),Z6366,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2831,(R Z7378 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z353,Z4216,Z353,Z353⟩,⟨Z1386,Z5364,Z1386,Z1386⟩,⟨Z2243,(R Z6608 u104 104),Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R Z7692 u92 92),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4803,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5608,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R Z6849 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R (R Z7800 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z988,(R (R Z5089 u14 14) u78 78),Z988,Z988⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R (R Z7120 u92 92) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R (R Z5115 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1834,(R Z6072 u104 104),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z7221,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4126 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1266 29),Z5253,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7533,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4426,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1468 29),Z5411,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3197,(R (R Z7716 u92 92) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4847,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5708,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6946,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7841 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R (R Z5137 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R (R Z7277 u64 64) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z286,(R (R Z4147 u14 14) u78 78),Z286,Z286⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z6526 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2995 u124 124),(R (R Z7581 u92 92) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4652,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6734,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z920,Z4888,Z920,Z920⟩,⟨Z1725,Z5754,Z1725,Z1725⟩,⟨(R u49 Z2532 49),(R Z6989 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,(R (R Z5160 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,⟨(R (R Z2810 u39 39) u56 56),Z7353,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4169 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1362,Z5342,Z1362,Z1362⟩,⟨Z2229,(R Z6572 u104 104),Z2229,Z2229⟩,⟨Z3045,(R Z7615 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z548 76),Z4773,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),Z5542,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,(R Z7770 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z957,(R (R Z5073 u14 14) u78 78),Z957,Z957⟩,⟨Z1761,Z5868,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z7024,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,⟨(R u88 Z1232 88),Z5203,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u103 Z2029 103),Z6378,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2868 120),Z7385,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z366,Z4270,Z366,Z366⟩,⟨(R Z1407 u92 92),Z5371,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2248 60),(R Z6620 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),(R (R Z7696 u64 64) u92 92),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z724,Z4815,Z724,Z724⟩,⟨(R u29 Z1569 29),Z5620,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6856 u104 104) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3392,(R Z7805 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z993,(R (R Z5093 u14 14) u78 78),Z993,Z993⟩,⟨Z1818,(R Z6004 u108 108),Z1818,Z1818⟩,⟨Z2626,(R (R Z7127 u64 64) u92 92),Z2626,Z2626⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29030 ok29030)
