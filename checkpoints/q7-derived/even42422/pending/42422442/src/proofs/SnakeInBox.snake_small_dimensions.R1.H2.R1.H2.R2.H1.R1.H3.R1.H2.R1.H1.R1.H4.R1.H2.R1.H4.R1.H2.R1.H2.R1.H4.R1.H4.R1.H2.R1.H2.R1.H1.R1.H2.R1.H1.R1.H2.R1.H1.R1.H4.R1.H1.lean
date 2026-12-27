import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s21013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550143057966) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1130534361642156102) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 8560118002699601379364) (lf 128106595131529) (lf 128106595131529)) (lf 16980484325)) (node (node (lf 110511187370119) (lf 9297933718055750565916) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568025198314593337380) (lf 6125057697579801018376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443400389) (lf 9003056057440805912656) (lf 16443400389) (lf 16443400389)) (lf 7986815033)) (node (node (lf 10268876933) (lf 117661435084876) (lf 10268876933) (lf 10268876933)) (node (lf 106115288703145) (lf 135249460641806) (lf 106115288703145) (lf 106115288703145)) (lf 1007709) (lf 3260709)) (node (node (lf 1269899) (lf 1130522263792844822) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 127554355527716) (lf 175926223011896) (lf 175926223011896)) (lf 1990891) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1638472) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1130537661385048152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 8560262118987189125158) (lf 59928820162629) (lf 59928820162629)) (lf 16040927441)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8707691939896383438856) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 14020088513050675216444)) (node (node (lf 100615582834835) (lf 972862740790706184) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 82473304375316) (lf 1548467) (lf 1548467)) (lf 8389402717) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 16846323828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758931077) (lf 127555697705016) (lf 13758931077) (lf 13758931077)) (lf 15638241445) (lf 85772107743256))) (node (node (node (lf 1006706695) (lf 7526983234382605828120) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 140754334695542) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 1153035866164822072) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395)) (node (node (lf 3154370575) (lf 100066832859176) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 1153035862943596552) (lf 135802102669479) (lf 135802102669479)) (lf 135804653068487) (lf 3260675)) (node (node (lf 7896026205551489900678) (lf 1130531059214909452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 8707908119275567382548) (lf 4094074925) (lf 4094074925)) (lf 6510338135) (lf 3211591)) (node (node (lf 10847144907794660253702) (lf 1130511269750145062) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166964805) (lf 135253218738246) (lf 48933166964805) (lf 48933166964805)) (lf 16040927463) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (node (lf 1581229) (lf 8559964864919107715080) (lf 1581229) (lf 1581229)) (node (lf 6510223433) (lf 8707836088069808390212) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 29138736029715) (lf 9298077842039919706156) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825655849) (lf 118756651761676) (lf 3825655849) (lf 3825655849)) (lf 53332287234073) (lf 3195157)) (node (node (lf 119309428007063) (lf 16845537300) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 8560036930209727168534) (lf 4362592303) (lf 4362592303)) (lf 141302345490649) (lf 3440993)) (node (node (lf 31338833158153) (lf 1130537659237564472) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 134155988795496) (lf 48933703852041) (lf 48933703852041)) (lf 15638241481) (lf 95668786282536)))) (node (node (node (node (lf 1138821) (lf 109963242962996) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 972891879123910736) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 8560262117887677497380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980484269)) (node (node (lf 900803497552822404) (lf 9298023790048298139676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573477) (lf 8707601867903835865096) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443449541) (lf 8707908156658962727000) (lf 16443449541) (lf 16443449541)) (lf 7852466233)) (node (node (lf 12147990677) (lf 1130481580922486792) (lf 12147990677) (lf 12147990677)) (node (lf 864792845495992472) (lf 8560027918612425900046) (lf 864792845495992472) (lf 864792845495992472)) (lf 1810643) (lf 3227943)) (node (node (lf 846763051944411276) (lf 1130538756467507222) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 101166210285606) (lf 1613893) (lf 1613893)) (lf 7852597349) (lf 3424633))) (node (node (node (lf 4630814725) (lf 1753174) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 1130534363923857512) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947140) (lf 9076680890955053170744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958097)) (node (node (lf 95118293049483) (lf 7527136360068471586846) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 7674728314962298044424) (lf 65424767508503) (lf 65424767508503)) (lf 65426780905495) (lf 9445872513900345000124)) (node (node (lf 118208171548823) (lf 1130533257969762312) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 118757188632596) (lf 1564851) (lf 1564851)) (lf 8389369885) (lf 3506491)) (node (node (lf 10773348927599370608644) (lf 16846340214) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12027736550504451858438) (lf 114362363281476) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443547845) (lf 95667712540696))) (node (node (node (lf 1543626759) (lf 6715371531134182948888) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 6051171642093026263048) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 1153049060304551992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577880275)) (node (node (lf 783713206178758790) (lf 7527172394363048755240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 8707908112678497615880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 48929945346069) (lf 140754333827084) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 114359276273686) (lf 8389107757) (lf 8389107757)) (lf 778271) (lf 3391821)) (node (node (lf 127005875364007) (lf 1130533259983028262) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 129756331606096) (lf 57729796874311) (lf 57729796874311)) (lf 16577847527) (lf 138548935098396))) (node (node (node (lf 7305658333200028598407) (lf 7896107267041817853976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 91268592222216) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1153052359644790852) (lf 14027432137) (lf 14027432137)) (lf 135805995245751)) (node (node (lf 10182836929063844724740) (lf 8265006135112823734324) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638497305) (lf 8707836057283482812428) (lf 31339638497305) (lf 31339638497305)) (lf 14564384969) (lf 3424537)) (node (node (lf 119309428007049) (lf 1130511268542185492) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 9076626829067826954262) (lf 4228243487) (lf 4228243487)) (lf 9445746397716005191888) (lf 3162467)) (node (node (lf 11342766245) (lf 1130517868833275972) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125765) (lf 135255903092846) (lf 119310502125765) (lf 119310502125765)) (lf 15906726091) (lf 112161460944936)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1130534362313244752) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 7674674288259443916838) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298226494919463764140)) (node (node (lf 900812294652502148) (lf 112160655638556) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702859460773) (lf 7674593206973476683784) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832672917) (lf 1153056759033544792) (lf 14832672917) (lf 14832672917)) (lf 1693417238545760312)) (node (node (lf 17044108140563) (lf 16845438984) (lf 17044108140563) (lf 17044108140563)) (node (lf 516157) (lf 8781478919489890746382) (lf 516157) (lf 516157)) (lf 1827019) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 16845930564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259681832964) (lf 127554489745446) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7315693637) (lf 3375485))) (node (node (node (lf 13221568645) (lf 5829873772398985314328) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 1130534364192292972) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 8560181064089500958776) (lf 130305886871749) (lf 130305886871749)) (lf 17248919761)) (node (node (lf 112710479093893) (lf 112160789856286) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 1153029265873731592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441748119) (lf 17249050817)) (node (node (lf 100615985488019) (lf 140754333794312) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 1153022669609173012) (lf 2056371) (lf 2056371)) (lf 15101304989) (lf 3506497)) (node (node (lf 1026919682631073957) (lf 1130504672546062372) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023044231) (lf 135253084520516) (lf 127008023044231) (lf 127008023044231)) (lf 7449944167) (lf 109961363914776))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 8707502788712033533960) (lf 16040452239) (lf 16040452239)) (node (lf 7449747527) (lf 7969885260326791331908) (lf 7449747527) (lf 7449747527)) (lf 8389566579)) (node (node (lf 95668115988614) (lf 9298077839840896450600) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 8781713103371979554824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 31337759285257) (lf 1130511268139532302) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 130851950936086) (lf 16980123837) (lf 16980123837)) (lf 1843297) (lf 3244369)) (node (node (lf 1035927981128999046) (lf 140754334040102) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 127557845188696) (lf 57729259986953) (lf 57729259986953)) (lf 16577781927) (lf 95668115193886))) (node (node (node (lf 40134925950981) (lf 112160387203096) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282388627) (lf 114358336749576) (lf 12282388627) (lf 12282388627)) (node (lf 1522279351986053138) (lf 8560262136579375169606) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 135805928128694)) (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (node (lf 4362543145) (lf 90169483231246) (lf 4362543145) (lf 4362543145)) (lf 119311441666201) (lf 3490077)) (node (node (lf 7969822186296669536392) (lf 1130533258775068692) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 8707836062781040951318) (lf 12819292319) (lf 12819292319)) (lf 1153045214564909264) (lf 3342691)) (node (node (lf 11342766217) (lf 1130534361507938372) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614601) (lf 6789149506826970382372) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 1376296)))) (node (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1044953871208480856) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9076626837863919976486) (lf 13758980235) (lf 13758980235)) (lf 16040911023)) (node (node (lf 13624254603) (lf 7379454321087469649950) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1153012773199069192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 1153055660595642472) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2056435)) (node (node (lf 47832447000599) (lf 1130511267736879112) (lf 47832447000599) (lf 47832447000599)) (node (lf 516123) (lf 1153035863346249742) (lf 516123) (lf 516123)) (lf 2056395) (lf 3408175)) (node (node (lf 855771350710796430) (lf 16846225512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 112713432342661) (lf 107764488110136) (lf 112713432342661) (lf 112713432342661)) (lf 6778560549) (lf 3473789))) (node (node (node (lf 11074183301) (lf 9297861658262689251352) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1130538762373087342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 7969930289725995352120) (lf 130306155323589) (lf 130306155323589)) (lf 2105577)) (node (node (lf 918828891447050372) (lf 7084360464600666636328) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 1153030365385375752) (lf 105015777091751) (lf 105015777091751)) (lf 119311441649815) (lf 3162371)) (node (node (lf 118209782210711) (lf 1130511268005314572) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 1153030366190682132) (lf 4362575925) (lf 4362575925)) (lf 16980353229) (lf 3227973)) (node (node (lf 1368103) (lf 1130534359360454692) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 127556637229126) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449927719) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (node (lf 1433773) (lf 82472499068936) (lf 1433773) (lf 1433773)) (node (lf 12322848423588385046542) (lf 8560226106682844512324) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16980549861)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1153055654153191432) (lf 3825655861) (lf 3825655861)) (lf 5973401673) (lf 3178765)) (node (node (lf 10330573028832560988180) (lf 1130533258372415502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 6789140491931134230550) (lf 12684992669) (lf 12684992669)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 57727112241189) (lf 1130522266074546232) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 135254426697816) (lf 57730333745221) (lf 57730333745221)) (lf 7047258185) (lf 112160789856286))) (node (node (node (lf 9740205152082650513412) (lf 7084261378811794538524) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 130851011411976) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8707836094666878156880) (lf 16309215443) (lf 16309215443)) (lf 7986913385)) (node (node (lf 86321931657349) (lf 109964048269376) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974313) (lf 114358739402766) (lf 101717107974313) (lf 101717107974313)) (lf 123709622395033) (lf 3490079)) (node (node (lf 253979) (lf 1130494776001740822) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 101166076067876) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3342697)) (node (node (lf 11342749833) (lf 1130517868967493702) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035269) (lf 8707610890496253411364) (lf 128107132035269) (lf 128107132035269)) (lf 13429720636300764741676) (lf 1409068))))) (node (node (node (node (node (lf 155653) (lf 1425454) (lf 155653) (lf 155653)) (node (lf 12416524425) (lf 1130537660177088582) (lf 12416524425) (lf 12416524425)) (node (lf 119311039013001) (lf 8560172045895129923620) (lf 119311039013001) (lf 119311039013001)) (lf 15906676941)) (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 6789140484234552836104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14161584277) (lf 1153049061915164752) (lf 14161584277) (lf 14161584277)) (lf 7986683961)) (node (node (lf 12147957909) (lf 123159664394326) (lf 12147957909) (lf 12147957909)) (node (lf 106115288703129) (lf 17181032462) (lf 106115288703129) (lf 106115288703129)) (lf 761883) (lf 3309861)) (node (node (lf 1286173) (lf 1130531059885998102) (lf 1286173) (lf 1286173)) (node (lf 12953575609) (lf 134151425392676) (lf 12953575609) (lf 12953575609)) (lf 133056612319460) (lf 3482023))) (node (node (node (lf 4630618117) (lf 123158993305676) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1130538760896692312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 8707836071577133973542) (lf 44535388872717) (lf 44535388872717)) (lf 1958121)) (node (node (lf 24740957888523) (lf 7084369466302363254814) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339772796967) (lf 9076626821371245559816) (lf 31339772796967) (lf 31339772796967)) (lf 65426915254343) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 1130522262853320712) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 1153003977911222292) (lf 1548459) (lf 1548459)) (lf 6510321693) (lf 3408183)) (node (node (lf 29140078370853) (lf 16509747227) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 135252279214136) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443613413) (lf 86871619387416))) (node (node (node (lf 1543577607) (lf 9297870665461944008728) (lf 1543577607) (lf 1543577607)) (node (lf 11745452199) (lf 76974940848136) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629901) (lf 8560262128882793775160) (lf 130306960629901) (lf 130306960629901)) (lf 7986896979)) (node (node (lf 9961448981879698046982) (lf 7379562412976084877352) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 8560262102494514708488) (lf 135802102669463) (lf 135802102669463)) (lf 122609976533143) (lf 3293443)) (node (node (lf 1253401) (lf 1130533258238197772) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1153049057888632852) (lf 4094074909) (lf 4094074909)) (lf 794719) (lf 3260743)) (node (node (lf 10847144912192706764806) (lf 1130512369261789222) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259987013) (lf 17181491270) (lf 57729259987013) (lf 57729259987013)) (lf 16577798375) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 7084369463003828371480) (lf 11208417415) (lf 11208417415)) (node (lf 1581225) (lf 8707538817509052563464) (lf 1581225) (lf 1581225)) (node (lf 53331750395977) (lf 8707908145663846449220) (lf 53331750395977) (lf 53331750395977)) (lf 7986896951)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 135249326424076) (lf 3825655833) (lf 3825655833)) (lf 6510288921) (lf 3277077)) (node (node (lf 101715094446217) (lf 1130493676355878932) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 7305739397988488773654) (lf 4362592287) (lf 4362592287)) (lf 141302345490641) (lf 3490145)) (node (node (lf 57728185999397) (lf 1130538758749208632) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 135255500439656) (lf 57729796874249) (lf 57729796874249)) (lf 1049465172316979368) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 112162266251316) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 1130522267685158992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 8707908128071660404772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906480301)) (node (node (lf 900812293645844612) (lf 105563585773596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916265447589) (lf 1153011673687425032) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 1153049062452035672) (lf 14564237461) (lf 14564237461)) (lf 7047159865)) (node (node (lf 12147925125) (lf 1130484879457419272) (lf 12147925125) (lf 12147925125)) (node (lf 833265998702641304) (lf 8560036925811680657422) (lf 833265998702641304) (lf 833265998702641304)) (lf 1810635) (lf 3260711)) (node (node (lf 990878240020267148) (lf 16845668388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459221259950293061) (lf 108862791794726) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7047258181) (lf 3449251))) (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1130537662458789992) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1153029269094957112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17248919785)) (node (node (lf 112710479093899) (lf 9298023791147809767454) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258023) (lf 7969876220142187741192) (lf 65424633258023) (lf 65424633258023)) (lf 103367511432038939215151126) (lf 9445872513899808129212)) (node (node (lf 100615582834823) (lf 1130534357481406472) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 129752305074196) (lf 1564843) (lf 1564843)) (lf 1843421) (lf 3350935)) (node (node (lf 99517413531813) (lf 2097307) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 118760409858116) (lf 127008023060679) (lf 127008023060679)) (lf 16443547813) (lf 98966247473176))) (node (node (node (lf 2617368583) (lf 7084306412609045069848) (lf 2617368583) (lf 2617368583)) (node (lf 16040452263) (lf 6124958618387998687240) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 1153055657374416952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880243)) (node (node (lf 86871016292486) (lf 8265042157312772997160) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 8781695088973470040072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061571222) (lf 3547567)) (node (node (lf 31337759301641) (lf 10403037198) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 118757322850326) (lf 8389107741) (lf 8389107741)) (lf 15101321431) (lf 3457357)) (node (node (lf 819750800968704134) (lf 1130534359494672422) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535120453641) (lf 130855843250256) (lf 44535120453641) (lf 44535120453641)) (lf 16040911047) (lf 1277980))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 101164197019656) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 7969930297422576746566) (lf 15101206733) (lf 15101206733)) (lf 135805189939383)) (node (node (lf 10182836931263069331460) (lf 138550545711156) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639465) (lf 8707908114877520871436) (lf 3825639465) (lf 3825639465)) (lf 14564384921) (lf 3375389)) (node (node (lf 828746454143238280) (lf 1130512368053829652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 1153022669743390742) (lf 12953575607) (lf 12953575607)) (lf 1013431976714764496) (lf 3195235)) (node (node (lf 101716168335525) (lf 1130522266879852612) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 17181818990) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 117659019165736)))) (node (node (node (node (lf 80273610948740) (lf 1490998) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 1130537660848177232) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7969822193439333613606) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 7969741112153366380552) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 8781713156148537688168) (lf 16443285653) (lf 16443285653)) (lf 2056315)) (node (node (lf 30238247673875) (lf 1130493675550572552) (lf 30238247673875) (lf 30238247673875)) (node (lf 499755) (lf 1153029266276384782) (lf 499755) (lf 499755)) (lf 2056415) (lf 3391789)) (node (node (lf 10551960965571011592206) (lf 16845946950) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1459221259950268420) (lf 130853024677926) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7315693605) (lf 3391869))) (node (node (node (lf 10000375941) (lf 6346382606463792283672) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 1130537662727225452) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 8781541992974418231352) (lf 112713566560397) (lf 112713566560397)) (lf 2105581)) (node (node (lf 112711552966797) (lf 117658348077086) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 7674737322161552801800) (lf 101717107957927) (lf 101717107957927)) (lf 122610110881991) (lf 141304224555201)) (node (node (lf 118208171532435) (lf 1130484879725854732) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 7305793440084505690132) (lf 2056363) (lf 2056363)) (lf 1810637) (lf 3522881)) (node (node (lf 1026915284316102788) (lf 891802896575283236) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 126458200129735) (lf 17181474884) (lf 126458200129735) (lf 126458200129735)) (lf 7986815079) (lf 112160387203096))) (node (node (node (lf 4765048839) (lf 7895981166252251250712) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 81372987424776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436399631) (lf 8560181070686570725444) (lf 5436399631) (lf 5436399631)) (lf 8389566517)) (node (node (lf 1543675923) (lf 112161460944936) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9003074032256896827400) (lf 1515577) (lf 1515577)) (lf 1777753) (lf 3260681)) (node (node (lf 48929945329673) (lf 1130512367651176462) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 135249997512726) (lf 12685058221) (lf 12685058221)) (lf 53332555800657) (lf 3195219)) (node (node (lf 1384489) (lf 1130511270958104632) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 129756868477016) (lf 48933703852101) (lf 48933703852101)) (lf 15503777959) (lf 98966650126366))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308953267) (lf 118756383326216) (lf 16308953267) (lf 16308953267)) (node (lf 1761491) (lf 1153040265150922822) (lf 1761491) (lf 1761491)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 112162400469046) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 91268994875406) (lf 4362543129) (lf 4362543129)) (lf 15101272265) (lf 3359007)) (node (node (lf 972878684850667656) (lf 1130537656821645332) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 8707908120375079010326) (lf 12819226783) (lf 12819226783)) (lf 1153045214430691536) (lf 3178857)) (node (node (lf 15637749927) (lf 1130537660042870852) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906183) (lf 7305658340891777351716) (lf 128107668906183) (lf 128107668906183)) (lf 68726792478765) (lf 105564659515436)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 1130531064315183192) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 1153022670817132582) (lf 15772246155) (lf 15772246155)) (lf 131407344877742)) (node (node (lf 11476787339) (lf 9297915704756752678942) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 7305739390291907379208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070428668052) (lf 1153056760107286632) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2056427)) (node (node (lf 47832447049751) (lf 1130512367248523272) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 8707836058382994440206) (lf 1007679) (lf 1007679)) (lf 1663131) (lf 3506479)) (node (node (lf 999886538786652302) (lf 15838961772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369576645) (lf 108863999754296) (lf 15369576645) (lf 15369576645)) (lf 15906709733) (lf 3506557))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 140754334629998) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8560226100085774745656) (lf 114912724033677) (lf 114912724033677)) (lf 1908945)) (node (node (lf 918828892453707914) (lf 8264952085320225423400) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015777091735) (lf 7969930263337716285448) (lf 105015777091735) (lf 105015777091735)) (lf 135804250415255) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 1130512367516958732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 8560226080294565445652) (lf 4362575917) (lf 4362575917)) (lf 14832738461) (lf 3293509)) (node (node (lf 30239724216359) (lf 1130537657895387172) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200121478) (lf 129755660517446) (lf 126458200121478) (lf 126458200121478)) (lf 7986798663) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 6715425574329711493144) (lf 13355786375) (lf 13355786375)) (node (lf 1433769) (lf 6124994647185017716744) (lf 1433769) (lf 1433769)) (node (lf 1712209) (lf 8707800059272789360708) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 1153056753664835592) (lf 35737953558569) (lf 35737953558569)) (lf 48934106505241) (lf 3244301)) (node (node (lf 84122774184073) (lf 1130534357884059662) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 8560027923010472411158) (lf 16980091053) (lf 16980091053)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 31338833174537) (lf 1130531062167699512) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 17181638744) (lf 48933166948361) (lf 48933166948361)) (lf 7047028777) (lf 138549069316126))) (node (node (node (lf 79791760605869319544422404) (lf 9297870667660967264284) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 134149546344456) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9002983999846767853648) (lf 14430134419) (lf 14430134419)) (lf 7986913369)) (node (node (lf 99516339658901) (lf 112163071557696) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 118756785979406) (lf 101717107974297) (lf 101717107974297)) (lf 1008925627905540248) (lf 3178789)) (node (node (lf 1286299) (lf 1130504671606538262) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 108862657576996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3244397)) (node (node (lf 15637749925) (lf 1130522267014070342) (lf 15637749925) (lf 15637749925)) (node (lf 114912455598217) (lf 1153012775078117412) (lf 114912455598217) (lf 114912455598217)) (lf 16980484331) (lf 105564793733166))))) (node (node (node (node (node (lf 1161938600137375748) (lf 100067638165556) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637881001) (lf 1130538759688732742) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906121) (lf 9076680879959936892964) (lf 128107668906121) (lf 128107668906121)) (lf 15906676909)) (node (node (lf 110512261243017) (lf 9297978754052024352796) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740197) (lf 7969732104954111623176) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836805) (lf 1153055658985029712) (lf 14832836805) (lf 14832836805)) (lf 7852597337)) (node (node (lf 99516339626117) (lf 137997836312584) (lf 99516339626117) (lf 99516339626117)) (node (lf 7084382990303170461848) (lf 6125057700878335901710) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 104576584825608356753915930) (lf 3162407)) (node (node (lf 10478164998020038606868) (lf 1130534358420930582) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559289) (lf 135250937036836) (lf 17248559289) (lf 17248559289)) (lf 1876069) (lf 3211639))) (node (node (node (lf 2483200005) (lf 138552156323916) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 140754334449752) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 8707908129171172032550) (lf 59928820162573) (lf 59928820162573)) (lf 17248936145)) (node (node (lf 42334217805837) (lf 100066161770526) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 1153022668803866632) (lf 31339772698647) (lf 31339772698647)) (lf 48934106488855) (lf 9445872513900345131228)) (node (node (lf 87421443301511) (lf 1044920334828765192) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 101165002326036) (lf 1548443) (lf 1548443)) (lf 8389369933) (lf 3359035)) (node (node (lf 10773348923201055662084) (lf 16510050422) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1630279) (lf 17181376568) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 92369177608216))) (node (node (node (lf 2617319431) (lf 86871619387416) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 1152998479547695112) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 9076770962947600744504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577896691)) (node (node (lf 96217938911371) (lf 8265006128515753967656) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 8707836055084459556872) (lf 135801968320663) (lf 135801968320663)) (lf 135804116066455) (lf 3416479)) (node (node (lf 13745439023113) (lf 1130537656284774412) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 101165136543766) (lf 8389107765) (lf 8389107765)) (lf 6510338079) (lf 3293511)) (node (node (lf 10847144912193109417990) (lf 1130522264866586662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 118761215164496) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (node (lf 105564794618024) (lf 1153003977105915912) (lf 105564794618024) (lf 105564794618024)) (node (lf 1513262256791060552) (lf 1153049061109858372) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986667575)) (node (node (lf 83417800140907063963435012) (lf 105564793733166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 17181016076) (lf 35737953542169) (lf 35737953542169)) (lf 5973286937) (lf 3211543)) (node (node (lf 119307280490633) (lf 1130494775867523092) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 7969822184643240591382) (lf 4228309039) (lf 4228309039)) (lf 123709890961617) (lf 3514795)) (node (node (lf 57727112224777) (lf 140754334187576) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 17181769832) (lf 57730333745161) (lf 57730333745161)) (lf 7449976939) (lf 105564391079976)))) (node (node (node (node (lf 1138823) (lf 138550545711156) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1044949473161969744) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 1153049058962374692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590605)) (node (node (lf 7379454317793297612932) (lf 9298059818845317169180) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716973625493) (lf 6789149491433807593480) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449493) (lf 8781713147352444665944) (lf 16443449493) (lf 16443449493)) (lf 1693418338862825560)) (node (node (lf 6641530511650192507012) (lf 1130485978969063432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845495894168) (lf 7305739393590442262542) (lf 864792845495894168) (lf 864792845495894168)) (lf 2056413) (lf 3309863)) (node (node (lf 990895282651873428) (lf 16845684774) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1459208065542299652) (lf 114360350015526) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 7047258149) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 1130538761970434152) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 7674737348549831868472) (lf 114912724082885) (lf 114912724082885)) (lf 15906709713)) (node (node (lf 112711552835723) (lf 105563719991326) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170161703) (lf 8560172030501967134728) (lf 65425170161703) (lf 65425170161703)) (lf 103367511432038939215052822) (lf 9335178535360133824700)) (node (node (lf 118207768879239) (lf 1130537656016338952) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 135249863294996) (lf 2056383) (lf 2056383)) (lf 15101305037) (lf 3375425)) (node (node (lf 99517413499013) (lf 2097403) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 127556503011396) (lf 118210990497927) (lf 118210990497927)) (lf 15369543845) (lf 100065759117336))) (node (node (node (lf 4764852231) (lf 7379454317788934766616) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 7305550239107557474312) (lf 12819226767) (lf 12819226767)) (node (lf 8707854107422429315212) (lf 1153056756886061112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056519836713138)) (node (node (lf 95667109314694) (lf 9298059825442386935848) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 9076842994153359736840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 48929945346057) (lf 16845488142) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 127553416003606) (lf 12953559221) (lf 12953559221)) (lf 15101321375) (lf 3490125)) (node (node (lf 1035927981531660455) (lf 1130537658029604902) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57730333745223) (lf 135253889826896) (lf 57730333745223) (lf 57730333745223)) (lf 16040911015) (lf 92369580261406))) (node (node (node (lf 40133852209159) (lf 7896125281440327368728) (lf 40133852209159) (lf 40133852209159)) (node (lf 12148170899) (lf 107761266884616) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 8560226107782356140102) (lf 15101206729) (lf 15101206729)) (lf 135805928259798)) (node (node (lf 86321931657363) (lf 7527172402059630149686) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 8559955861018387841038) (lf 3825639449) (lf 3825639449)) (lf 123709622509769) (lf 3391773)) (node (node (lf 972861642219094152) (lf 1130522263658627092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 8707800033984021921814) (lf 12953575583) (lf 12953575583)) (lf 1153045214564942040) (lf 3228003)) (node (node (lf 92919941079177) (lf 1130531062973005892) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 135256305746036) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1130538760359821392) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 8560118003799113007142) (lf 630859) (lf 630859)) (lf 1648378493627318318)) (node (node (lf 1006739467) (lf 6715371534432717832222) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 8560036922513145774088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691524) (lf 9003074085033454960744) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1024123)) (node (node (lf 30238650343447) (lf 1130494775062216712) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 8560181040999756775438) (lf 516147) (lf 516147)) (lf 1728715) (lf 3457325)) (node (node (lf 10551960982613777399830) (lf 16846028880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758963909) (lf 135251071254566) (lf 13758963909) (lf 13758963909)) (lf 7852564549) (lf 3416479))) (node (node (node (lf 11074117765) (lf 7526974227183351070744) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 140754334613612) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 9076689898154307928120) (lf 130305886871693) (lf 130305886871693)) (lf 1941713)) (node (node (lf 774704907278172292) (lf 138549069316126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 7969885227341442498568) (lf 101717107957911) (lf 101717107957911)) (lf 122610110881943) (lf 17248821441)) (node (node (lf 100615985488007) (lf 16845471756) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 8560172037099036901396) (lf 2056347) (lf 2056347)) (lf 2072797) (lf 3178821)) (node (node (lf 1026919682362613892) (lf 1130512369127571492) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117661167575174) (lf 114362497499206) (lf 117661167575174) (lf 117661167575174)) (lf 7047274567) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 9297933715856727310360) (lf 9597689991) (lf 9597689991)) (node (lf 11745468585) (lf 8707529810309797806088) (lf 11745468585) (lf 11745468585)) (node (lf 7449747471) (lf 1153030369411907652) (lf 7449747471) (lf 7449747471)) (lf 16980549875)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1153051256106614792) (lf 35737953558581) (lf 35737953558581)) (lf 6510288983) (lf 3293449)) (node (node (lf 48932092846101) (lf 1130517865209397262) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 17181098006) (lf 12685058205) (lf 12685058205)) (lf 12986944728738600517712) (lf 3359063)) (node (node (lf 31338833174565) (lf 1130512370469748792) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 130856380121176) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266164902) (lf 105563719991326))) (node (node (node (lf 9740061028098481635332) (lf 138548666662936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482805) (lf 127552476479496) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 1153049061244076102) (lf 1990867) (lf 1990867)) (lf 135805122822326)) (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (node (lf 3825541145) (lf 101164599672846) (lf 3825541145) (lf 3825541145)) (lf 15101272217) (lf 3408159)) (node (node (lf 972878684850651272) (lf 1130538756333289492) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 1153049058022850582) (lf 1581121) (lf 1581121)) (lf 1594336947366314084) (lf 3211625)) (node (node (lf 101716168335497) (lf 1130538759554515012) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 7969741127546529169444) (lf 119310502125705) (lf 119310502125705)) (lf 68726792233005) (lf 109962706092076)))) (node (node (node (node (lf 4630585349) (lf 1572928) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 1130533263338471512) (lf 59927477723173) (lf 59927477723173)) (node (lf 128656552321162) (lf 8560181054193896308774) (lf 128656552321162) (lf 128656552321162)) (lf 16040960233)) (node (node (lf 13624270987) (lf 7084324430306089467934) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 7674674271766769500168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269451923604) (lf 1153056760912593012) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 936833943771676680) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 1153040261392826382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 9224371956932425629850) (lf 3391797)) (node (node (lf 999903581552459926) (lf 16846258284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495621) (lf 114361557975096) (lf 13490495621) (lf 13490495621)) (lf 16443580645) (lf 3539325))) (node (node (node (lf 13221798021) (lf 6346391613663047041048) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 1130538762775740532) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 8781587028970692018232) (lf 130306960629957) (lf 130306960629957)) (lf 2105553)) (node (node (lf 918828892453707908) (lf 7084369471799921393704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505339063) (lf 8560226073697495678984) (lf 135802505339063) (lf 135802505339063)) (lf 135804116164807) (lf 3195139)) (node (node (lf 7896026205551489900690) (lf 972862741059141644) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575901) (lf 8707800032884510294036) (lf 4362575901) (lf 4362575901)) (lf 16980353181) (lf 3342661)) (node (node (lf 30239724199943) (lf 1130538757407031332) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 130855172161606) (lf 1646665) (lf 1646665)) (lf 7986798631) (lf 94568469331996))) (node (node (node (lf 10134610055) (lf 7084360455804573614104) (lf 10134610055) (lf 10134610055)) (node (lf 1581231) (lf 6789077433839769534472) (lf 1581231) (lf 1581231)) (node (lf 5436448841) (lf 1153035866970128452) (lf 5436448841) (lf 5436448841)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 9298059827641410191404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 108861046964236) (lf 35737953558553) (lf 35737953558553)) (lf 5973401625) (lf 3211535)) (node (node (lf 101715094462601) (lf 1130537656418992142) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 6789149499130388987926) (lf 16980091037) (lf 16980091037)) (lf 1585320401323098192) (lf 3375457)) (node (node (lf 57728185999399) (lf 1130533261190987832) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 129757942218856) (lf 57729259970569) (lf 57729259970569)) (lf 13282128667113555558440) (lf 1294366))) (node (node (node (lf 9740205152083657170950) (lf 86871887822876) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 64325255864341) (lf 135249057988616) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564352197) (lf 1153040265822011472) (lf 14564352197) (lf 14564352197)) (lf 7986913337)) (node (node (lf 10537345173) (lf 138551351017536) (lf 10537345173) (lf 10537345173)) (node (lf 106115288719513) (lf 127552879132686) (lf 106115288719513) (lf 106115288719513)) (lf 778333) (lf 3195173)) (node (node (lf 1302683) (lf 1130511268676403222) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 114360215797796) (lf 175926223028284) (lf 175926223028284)) (lf 1925351) (lf 3309933)) (node (node (lf 101716168319113) (lf 1130531063107223622) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 7305739405685070168100) (lf 128107668906181) (lf 128107668906181)) (lf 15906726093) (lf 109962840309806))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 140754334302278) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443769540) (lf 8560181053094384680996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484301)) (node (node (lf 756688309476966532) (lf 100066027552796) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716973740181) (lf 8560027915313891016712) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 1153056758496673872) (lf 14832836757) (lf 14832836757)) (lf 7852597305)) (node (node (lf 10537312389) (lf 1130480481410842632) (lf 10537312389) (lf 10537312389)) (node (lf 864792845495992488) (lf 7305649321597894688782) (lf 864792845495992488) (lf 864792845495992488)) (lf 1827037) (lf 3211559)) (node (node (lf 10478164998020038606860) (lf 1130537656955863062) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 17181212708) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315726437) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1671244) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 1130533264412213352) (lf 11611234469) (lf 11611234469)) (node (lf 59928551661581) (lf 1153049059096592422) (lf 59928551661581) (lf 59928551661581)) (lf 2105583)) (node (node (lf 9887797121270128132100) (lf 7379562407478526738462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508519) (lf 7305793433487435923464) (lf 65424767508519) (lf 65424767508519)) (lf 65426915254295) (lf 9445872513900345131196)) (node (node (lf 100615985504407) (lf 1130531058946473992) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056381) (lf 108861583835156) (lf 2056381) (lf 2056381)) (lf 6241755165) (lf 3391803)) (node (node (lf 10773348927599102173188) (lf 16509788278) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5839069255) (lf 108864805060676) (lf 5839069255) (lf 5839069255)) (lf 15906676901) (lf 94568200896536))) (node (node (node (lf 4764803079) (lf 6641584554839210524696) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 78074452492296) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 8707908139066776682552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662515)) (node (node (lf 96217938911367) (lf 105564391079976) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 1153040260990173192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798002144061571270) (lf 3449251)) (node (node (lf 31337759301653) (lf 1130538755796418572) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 108861718052886) (lf 4094009373) (lf 4094009373)) (lf 6376054815) (lf 3342663)) (node (node (lf 100617059360903) (lf 1130531060959739942) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 127557308317776) (lf 48933703852103) (lf 48933703852103)) (lf 15638257831) (lf 112160655638556))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 90169080578056) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1153051260133146692) (lf 123709085556937) (lf 123709085556937)) (lf 13798700558169410289718)) (node (node (lf 10182836931263069331474) (lf 7084369478396991160372) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4362543157) (lf 1153035863212032012) (lf 4362543157) (lf 4362543157)) (lf 15101272279) (lf 3277079)) (node (node (lf 119309428007061) (lf 1130504671472320532) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 8560117995003019984918) (lf 4228309023) (lf 4228309023)) (lf 141302345441489) (lf 3539297)) (node (node (lf 57728185999369) (lf 1130512371275055172) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 135255768875116) (lf 114912455614661) (lf 114912455614661)) (lf 7449960491) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 1474612) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 1130531063778312272) (lf 7181017131) (lf 7181017131)) (node (lf 8560262142083443769480) (lf 7305739406784581795878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127393965)) (node (node (lf 900812294652502150) (lf 9298077833243826683932) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702591025317) (lf 7305658325498614562824) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482309) (lf 1153055659521900632) (lf 16443482309) (lf 16443482309)) (lf 1693418338862694456)) (node (node (lf 1237015) (lf 10402988040) (lf 1237015) (lf 1237015)) (node (lf 864792845361676440) (lf 7674674275065304383502) (lf 864792845361676440) (lf 864792845361676440)) (lf 1827027) (lf 3326247)) (node (node (lf 990895282651873420) (lf 16845832248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512800755716) (lf 118758396592166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852630117) (lf 3219847))) (node (node (node (lf 11074084997) (lf 2064508) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 140754334580840) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 7969885253729721565240) (lf 114912724082829) (lf 114912724082829)) (lf 1941737)) (node (node (lf 95118293049477) (lf 9298059819944828796958) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 8707745983091911983112) (lf 65424633159703) (lf 65424633159703)) (lf 119311441748167) (lf 17249050849)) (node (node (lf 118209782161559) (lf 1130538755527983112) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 17181081620) (lf 1466539) (lf 1466539)) (lf 16980386013) (lf 3408193)) (node (node (lf 810742502202318980) (lf 1130494776941264932) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007083520135) (lf 129755526299716) (lf 127007083520135) (lf 127007083520135)) (lf 1892455) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 8264898033328603856920) (lf 2617434119) (lf 2617434119)) (node (lf 16040583343) (lf 8559928836122088685576) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 7674737355146901635140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007157)) (node (node (lf 95668115988618) (lf 109962437656616) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 1153049057083326472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 48932092846103) (lf 1130494775464869902) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 129752439291926) (lf 12953559197) (lf 12953559197)) (lf 14967038111) (lf 3359055)) (node (node (lf 1035923583082487942) (lf 1130538757541249062) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964745) (lf 17181573200) (lf 48933166964745) (lf 48933166964745)) (lf 16577781959) (lf 94568603549726))) (node (node (node (lf 40133852209157) (lf 9298077831044803428376) (lf 40133852209157) (lf 40133852209157)) (node (lf 16308936883) (lf 108860778528776) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 1153035867104346182) (lf 123159329734856) (lf 123159329734856)) (lf 135805928259766)) (node (node (lf 99516071190675) (lf 7896107283534492270646) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953443865) (lf 82472901722126) (lf 35737953443865) (lf 35737953443865)) (lf 123709622509721) (lf 3473693)) (node (node (lf 972878684850667668) (lf 1130531059751780372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 1153035863883120662) (lf 12819292335) (lf 12819292335)) (lf 1153045214564942032) (lf 3309923)) (node (node (lf 12416524455) (lf 1130533261996294212) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013063) (lf 17181884534) (lf 119311039013063) (lf 119311039013063)) (lf 9224444023324234301610) (lf 138549740404776)))) (node (node (node (node (lf 872488965) (lf 112163071557696) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 140754334384208) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 8707691956389057855526) (lf 15772262603) (lf 15772262603)) (lf 16040943791)) (node (node (lf 9597722763) (lf 7084306415907579953182) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 8707610875103090622472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990910679371776148) (lf 1153051262549065832) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072827)) (node (node (lf 47830836387863) (lf 1130504670667014152) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 8560226076996030562318) (lf 516139) (lf 516139)) (lf 2056403) (lf 3506477)) (node (node (lf 10551960982613777399822) (lf 16846094424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 17181229094) (lf 125907840344261) (lf 125907840344261)) (lf 7852564517) (lf 3441021))) (node (node (node (lf 13221601413) (lf 7895909108658213191704) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1130537662861443182) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1153030368606601272) (lf 121510062301381) (lf 121510062301381)) (lf 17248886993)) (node (node (lf 918820095354028164) (lf 7379472340983537303592) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669491) (lf 8560181037701221892104) (lf 135802102669491) (lf 135802102669491)) (lf 135804250415303) (lf 141304157438144)) (node (node (lf 118208171532423) (lf 1130494775330652172) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 8560181044298291658772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1810589) (lf 3195205)) (node (node (lf 1026919682631049348) (lf 1130533259848810532) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126457260597382) (lf 118760544075846) (lf 126457260597382) (lf 126457260597382)) (lf 7047274535) (lf 1245208))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 12953444525) (lf 1153002877594271752) (lf 12953444525) (lf 12953444525)) (node (lf 7449665551) (lf 7969930296323065118788) (lf 7449665551) (lf 7449665551)) (lf 16443662517)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1153052355618258952) (lf 31339772813337) (lf 31339772813337)) (lf 53332287348761) (lf 3326217)) (node (node (lf 48932092846089) (lf 1130531059349127182) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091061) (lf 6125057705276382412822) (lf 16980091061) (lf 16980091061)) (lf 1585320401457348696) (lf 3424599)) (node (node (lf 22542605918217) (lf 1130517868027969592) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 134154915053656) (lf 44535120437257) (lf 44535120437257)) (lf 1908841) (lf 109961766567966))) (node (node (node (lf 9740205143286557491204) (lf 6346391615862070296604) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140480991253) (lf 129751499767816) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 8560262142076933308496) (lf 1728659) (lf 1728659)) (lf 1112522164304265398)) (node (node (lf 12147925139) (lf 138550679928886) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 108861181181966) (lf 106115288719541) (lf 106115288719541)) (lf 14564270233) (lf 3440927)) (node (node (lf 237595) (lf 16845553686) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 91270471270436) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892581) (lf 3309929)) (node (node (lf 12416524453) (lf 140754334285892) (lf 12416524453) (lf 12416524453)) (node (lf 119311039013061) (lf 8560036937906308562980) (lf 119311039013061) (lf 119311039013061)) (lf 13429788191944845590604) (lf 123156845821996)))) (node (node (node (node (lf 1409392645) (lf 112163608428616) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1130534362850115672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8560226090190170095654) (lf 1679437) (lf 1679437)) (lf 17248936169)) (node (node (lf 7453250302387237781643) (lf 9297933719155262193694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 8560117987306438590472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1098999269854576788) (lf 14020088513050675347516)) (node (node (lf 87421443301523) (lf 1130517864806744072) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 8707908115977032499214) (lf 1564861) (lf 1564861)) (lf 6510321741) (lf 3424565)) (node (node (lf 999903581552459918) (lf 16846274670) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369609413) (lf 118759604551736) (lf 15369609413) (lf 15369609413)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 1105927) (lf 7379409281792660979736) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 140754334679156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 9002947957855609290808) (lf 121509793800333) (lf 121509793800333)) (lf 1153052362330144976)) (node (node (lf 1171471) (lf 7379517376979811090472) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8707800026287440527368) (lf 101717107859607) (lf 101717107859607)) (lf 118211661586583) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 1130522263121756172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389140541) (lf 1153035863748902932) (lf 8389140541) (lf 8389140541)) (lf 1826911) (lf 3162439)) (node (node (lf 10847144912193109426215) (lf 1130504672680280102) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 44535120453701) (lf 134153707094086) (lf 44535120453701) (lf 44535120453701)) (lf 6912794663) (lf 98966515908636))) (node (node (node (lf 11208351879) (lf 7379508360984463310872) (lf 11208351879) (lf 11208351879)) (node (lf 1417385) (lf 7305586267904576503816) (lf 1417385) (lf 1417385)) (node (lf 6510223437) (lf 8560262135479863541828) (lf 6510223437) (lf 6510223437)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 114358605185036) (lf 4362543159) (lf 4362543159)) (lf 6510288969) (lf 3244303)) (node (node (lf 119307280507017) (lf 1130538755930636302) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 7305658333195195957270) (lf 4362592311) (lf 4362592311)) (lf 123710025179345) (lf 3408225)) (node (node (lf 57727112241161) (lf 1130534360702631992) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 130857453863016) (lf 57730333810761) (lf 57730333810761)) (lf 15638257865) (lf 94569274638376))) (node (node (node (lf 9740205152083657170948) (lf 7527028272577902870556) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 64324987297813) (lf 17180983304) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 8707908152260916215888) (lf 14564352149) (lf 14564352149)) (lf 7986815065)) (node (node (lf 99516071190661) (lf 138551887888456) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107875993) (lf 130851414065166) (lf 101717107875993) (lf 101717107875993)) (lf 761939) (lf 3227941)) (node (node (lf 1269907) (lf 1130512368188047382) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 118758262374436) (lf 175926223028280) (lf 175926223028280)) (lf 1990887) (lf 3162479)) (node (node (lf 128105521160357) (lf 1130533262130511942) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 7969822192339821985828) (lf 119310502109321) (lf 119310502109321)) (lf 15906726061) (lf 123156980039726))))))
set_option maxRecDepth 524288 in
private def p21013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17726e1c03107fe1c226e0c13f0016021a6dfc09d019936f60438dbb801203326dcc6bd0e8136de0e881cf0566090a6aec5cf1ab936d62c583909b6707bc6d44d4b997a0dda677c06719dd12462488d4a8bd716dc6c7409b8bd6026a6d8c1ef057e0c326d7c23b1a8936b600c815300f536ae25283a89b530afc6714da7813214726d2c0610775368e2e8866c8ef31b5c3bc85dc823b034c0a4811c9b33058c6cc4229898208a223fc47f0a39131603284c5077135a60278d689b4314cc24c4d9f8b8a367602d83b69acf05a46b34d9b82ca3666016808c8e4b1e7c392831c9b2f081c0474d95854a360a322c165005a022224fc6450cdd126e24d8509093d364e29b818a9b2310042de4d8f854a070a21fc037087d36362f285f89b17034c08e41f3849207ca6bbc23b019911066bb8744887f11041d14245887e10cc28e4229897a147204dc2450452026c10b45bb808e16ea3b5c78f0ed615d269fc5c507d616f62cf85e280ff01142de8d3e80fb01f4000807e9a6700741c847379a661cda6c4c01d099d361e2de82af03853616322866c9b0716fc0e14d819af20ea26bfc4bb0ae516ee2dd84a3075135f60b48d7b8406023a6bcc4a10ae535de3ad870c8b2b144422242338466110405c44b58b9219dc2c0861a896312d4258851c899f16541c844cd899a143c2674cfb80ce33ea6bac4eb1ae711cc2654d7180860474001807a9adf0abc6b546d58eb61b52384c15f00ae0232167c5cf00b60ee2166c2cd06520b3a36fc0c30e121e1c36f4d6d800e04ea6b5c5b7009e070a6b4c0d3028e0a940e1811d0f031c2c373c7810dcd359e1048405011d0a7e03083b685370a7c190829a9acb14ac6b1c54b0ad5338e0338ce29ac304a42a784ca9abf03f429b84989abb12dc1d94d5b88ce3542592c02b010e003405c414182822c940a98b9e828305440ab8b28827b0504007813c9ab335646ad8b8103c22e826adc1e503ce2de26acca7514d6078c5334d57806a06ba6aac3630a8a1d5a6a9c2f505e221726a8c52b09e615aa6a7c4670a5a113a38ac7830e2935362d681b69a97120c28e4d498c8a16a432f419f864a0c7c2a6819e99030af415b833698f70dbc1634c3f81aa04ea3bcc72b0ef130e661c8c8118ee1a2461d40218042087c0d24c39987e31ec3438c38987f1a2c3428c3e9a8f042414c4d45812e033233ac097017119c634b86b68ae719c42bf867481b705f406d851c8ae315cc283857090cb19944324d438a6e0dfa0c7c17b031d35062a6856a850f025c065410d850e043269fc2a7038534f602983a89a7709ac19b4d3982be1afa69bc0d10d9934d6192851c8dfb01e437e8d338f1e1b3a698c0d10ee51cfe39f878d0d9934be0078011019534b61f183c9123529ee53d867914f925ce4f0827912e519262c186990c92147266cccd903511e4e1b083788d8b1e4c362875f0aad34ae19e837a8f131e5c34786c78d8e1e22694c78d0e7d1a7e34a869e9a4f015c0444d258f4a348e17987e49a43162c1ea838e9a3f09e42c68025034d02f632d86a8817702ec00480bc8e670dc439947578eae155a68ec533072a111a68dc17906d203040cb4d0f86c2343a68cc6590caa160a68bc3490bea1a8a68ac5590eaf0df4355c7630eca1cc20cec17d033912ae25587570ded07f629c86aa812300bc2d5828f03fa06d2047c091000e023a35fc057011d1af600286bf0d7910be04c842f017119ce03286728dd31e2c3744673898a33c2247c58d03491206240848f0a3907ce2e381f3039d0b1616286729a2714cc2254d1184d60b22687c33f06f9343601e80129a1711cc28e4d0987d63402370c78f0dc11dfe3c6877e9a0f16b401e83a28e771d6c39d4d058f1e1bf2339c6450ce5340e13a83089a0317141db4cff89720fbc1dc4cfd896e19ca04fc181013d090e1238243066d33d604e80ca8de733d43794cfb8ba60eda67cc4670ad51b2629886c899ef0d640c64cf58f3e1d7207ac10701ea004a080c0f10202004a0c6c537031933ce299849699e3173c1dd4cef8ba60eea676c52d08ce111a675c47309391b6e3c386da99b705ec66d474f8f3e1d3a371c7810dc51dee3c3877a99d314b42234ce78d2e1aaa672c78f0e6d338e2e981d099c31dec3c387388eab1e7c3aa4cdf8dda1d7a389c7950e253376652875e8eaf1b1c3ab4cd582f6335266dc34f031d336639d875b0e051bc629d86f099ab14f466a4cd78e6e1e3c3ba4cd586ba063a669c653068a1a82668c10906fd333e1c0879a997f0d0c65f4ccd85a2332e1978252999302c40c74cc788321472662c69706b6183c3564cad8d2a32b2661c67b0cf22f42660c1d9170932fe34a85290ca61a8265ec72f0ddb1e543764cbb99660de206dc0db03391c763ca871c9973037c3278498996f09ac1088353066d32d60bb8529030932ce652872e99630d5407d837e8faf03043eb4caf85fe05ca656c5290d411da608181748e6705f4093819c8e0b1bec068c78d0e09033e067800d01a11b2e36587328d771aec3b48574995703540094ca982fa067a653c473093132963ca879299471cb4650c79f0de51be63b286f88de305ec05986c986b2063a1c0c6c90de106360bd80fd03190dfe0bd818c86230e04188837e993f05dc291833d030915760bc854506c606522adc417088913f62ae84fd0ab5) (ReplayFast.packedGroup 6 0x2941114e9d898a1e0c1644e9b81f6062274cc5a7036539de06f8e769d2f1acc6734e958b4e06c2731c52b1cc53a4e2d585a70d593a4610682229d1f0d7467347638a4a1d8a746c35d03193a2e20a842a9d13152c2b74605838e31ea2ffc6050bfe160a3cbc35b0f2d3a1e13582989d0b14442254cbb99761a82741ccb30d451c7e1a2871e9d0313bc2b847978a5e1e5a73fc5a9074539f62e681cc9cf711dc06e47978d5e39ba38fc2830e3e1e5c3504e7988e6132273bc64f053139d62a584ef0ad939ce6f1844a9ce3040c14c4e6f8c12339a736c79b0e9a1552735c54d0e6539a626a84fc9ccf173c1d940e381c60612256c1190959399665287589cc7152c273856c9cc3171c0e64e5f8d8e1e5a72ec74b0ddd396e2e78d9c99b716ac0d84b5f807206ba547c53119b5297e298818e94b701941da47a98f52297c029805114b5297e3d48a8f009e297a3d4c043008a011c5af473f808a0f3c2df807b0e7e0ea23d1c7a901821e8a72cc5a1005e06ca655c05d1955395e2df81c08e33163400d86cf0d9a3414068848f034e1c8c1a0820d048316dc0228723038609a41b286c10e32090272ac0611b991c4639287110445394e01a81b283ff00e40ff4dab8b3236aa728c54f195107462d6803d03a1393e01c85ab052606d2726c5b507a2006c2c687008bdb089c2f682169c97007403d4da983d636a2724c1f7051e06d2723c0170b621c063bc8078895f12cc257851c8dc71c040d346d38dc61b4a722c23d0e45390e0a2807a9c83167c1fc8ddd806e3772717c59f1c5d07fe0ff85a11c7f0a340da4d0980ce342271dc27b1c7538f62cc838e9c77165c0d34e3984d60b2a380c70101d138de2dc8045047a01e469b81c09c6b17141f985e29c6738c43b78577036a06cc142822704860cdc15c81ca9c6308b414581ae9c5f0fac1d14e2d8ba6073a715c227066d08d614582349a4f0164046415f82be349a714c38f19ae1772713c055012e34826c7c04f1b1d38962d581b49c47141c2654e218aee0eda70fc103194d387609180dc9c3716840d94e198a1e15aa11ac235035d07460e881cf036a32dc0d94e178b5a06d270ac03107f6022a709c5ad0365384611781b29c1f034c04a801f1b71380e02b815d010d36e66dc8d168e031b8c3804dfd806210040454dad81f60d5429d837e9b5700a41c847238b6e077c0e042778d9e1b3468280d1034e06940e081c3068209dc10683650d821c8c158444f808a077c6d644498892142c2274d7781a234846c180111bf934862df805301a235dc0e040c9802604c4064448799a61e7a23fc48708fd345e0288daa858b17441624b59894a2d62602c26b0529300e2e881ce96f72dec5784b57894a2d5a5bdcb7b0c722e1a5bdcc0516f52e0e2108d2096f7345c5c183f516f52e0e5bf8c051806345c2698389080e2e04342867f170a380c5c14c0588a62df2601c4d31a2e383c2038c0300b619fc6788c049c1f345c1f68b7a8d4b14bc3524e0d8d861c340e24e0b8dda327a15ac2b5027d17ae02785ea9c1300ac0434e078b960eea702c52b092d380e2e78d849c0314b42224dff883e0e2a6fec2a1027d03de07b80dc8f3f008c3cf4dfb863e0b426fcc59f074537de288856e9beb170c2f14dd580b237526f9c34f06fd37c61b681989bdf026405b4ded84da03726f5c5c31b0937a629d818a9bcf14cc6f2c4970a2a111a6f1c5110ad537860f880590f0d1d463a887389a2f2bc45be8db71a2d373e2a6819a9b6f016c1da4d918b8236426dac4610fd9365620c809e936726cc4da851c999b0dbc6664d1788a62dea669ccd7199121a626a84e310d133262c585dc888311046c1479f884634823cac5a507451e3e1b8878d8a9a32a23c5c53103151e1e12585cd039d001637180048f07174c1dc47718b8a0ee23b7c1ef1b6d1db602f8dd48ecb01546e7410d80a6365206bc0d702191d8e34a8d16817b1a5c05e418582ee06120cbc179032d1d6e29d8cc8830f05dc0c3419582f206520c9c17903251d6634a8cd28d431a5435046a38d2a1a8a3a9c3d91b691d363b287628e571d943a646d78e561b5a361c75b0d851d163ad87448e971e0c3a5471f8f161c7a282c7950a091b063ca86c08e931e543a447218f3e1c823a8c7870ea111c63c784708d731e3435c45758ee215d2394c76f0ae91c9e3b685748a0b1d6428244718ea611c218ec72906391b06393831c800b1b0400246b98d720012361c6c30009364e0bd8d929bbf172c1d94d6589ce35926c1c0531b0516ee1e785ba8043164c01041fd8d2e07f268dc5491a35347e0f18d1e99ff019467f46c982f61b2206ec17f01b9193634c864c831305ec0c4418b82f6062a0c8c17b032117be34d85ee8d531a5c35446a78d2e1a9a352c6970d49066e0be819a834305f40d0419982fa0662356c6970d5932b61a58cac898b173c26241f380be07ca662c5391989377621d83a29bb7002412480cc9bb311cc26346bf83e21afa6ebc11f002537560f8808a9ba701640f88249039d37461fa83b69b9f080c0434d6b80b60eea3c0c04f023a1e046b54db5804e36d26e6c5cb076d0b3e1fa84b7059d372e02c81f1010d10fe2d2843e996f0dbc65b470f8e561c3a2f5c1dd0bd50ace15983369b930ef46be4dbd80aa36f26e3c5c90cd937161508d789b83015c6e04d319a62)) (q (ReplayFast.packedGroup 6 0x3caa534c5331a15299e53a8a6903b2299a7c7c00701993e3600480869f173824015800d0169041629d835502091bde19d837c8dd3196c6a341598dee1ba40ac4f899f0e394c14a4f87852a16ac14c4f359e6a0cda7c2c5390c0e1ab2377c6b10179088e37782229f0701540434f8199660df271ec4211c792a5629984448273153c09c81a0951b173c33741cf839e0b2a540ca8d1502078c54a4f7f8a2e143424b4f659eca29ac5c481df174112ae2a384aa9efb14d43564f7b808a070a7bcc1d917113dde09586049eeb0db41c34cb5869632d27b9c3c315653dc613582c69e730d2c79c4e85869614a47424f6181423d827b7c19d00ba32a27b6c0871c1200b40c44f6b8d6e2f6a54cc02b01112a2e5458a98839f174402f81ce9ed301546a24f679ece07840ed8b769ecf29a40ea8a669ecb3d940ee81db14e93d965c881e714d13d8e0f18b769ec30e041514f5f80ae04fa7aec00b027d3c6e29b8f1a95172a2c0ec8ace9e7332d465680df1e713d6e19f86a09eb319c44d64f578e5a0c427aac2fb1de907f630381fc9ea70d5c30385390cb61ab2075c1610339039e09683ad0999000e075800301cd3d4617883109d0b1a8c66782a29baf141c7424125824a375a7a7c05501153cf60598f3c9e9b0f4461d4f4382ea05bc02b808a9abf13ac2398d5e8e2b14a41a5871503093aee0638f42820b041475d4715999e32b2377c7150ddd343e3658d0e8bf333842fc4f4b81e604140094f49872a11226a3c3551a8d3d1e65181969e8b04dc0ce4f43818a004a06dc19d01b604fa7a0c26f0c993cfe29983950e56125279ec53b03213cee11b829c9e73193c14e4f379ad6001c01883bb081d12b633284ac9e6b105c20c82169e6708541294f31978e2df40ec8b8c95e32bcc57881d915f93cbe1bf8f2f031d386e01a8e1a9e5f00cc05c4f2d831e0dfc01986749e5709bc19b4f2995fa2c0433f8afa9c570d4c1428e2a9e4f004409f4d6b882235ac2034f25872a1112791c39509ee126a790c285066d3c6e08481909e1314dc78d4eed8d960dea759c4f71d652fe638a8bf89c2300d47084cd186aa3342723c11b0a8e065249fc6cb127d1cae28a84448e2f0bbc18846198e561c5a30bc6170c32160a719c3e31c8d07ae0f58e32887314e421c4ee38b6e3bb2769c17b1da539761a38e5c9dc30114771448787aa121a2cbc5971e113ae62398eb88c03117c3004ec380323b82726c5391d85038e1a180e2889f0f942274e4583ca393215ac0451c89036606c82b4846700dc119486989be21a2293c3470a4d0a8e1a582a29c7b00a471e4e5780a6395a76ac5ab1da936261ed8d88899f009c2674cd18a6e3342162c4bb058908d601a82349c6307dc7184e9786da1e323adc17b0eb539661a7818c9c2700f47094d4d86a23a5a100c2011cb11e0e03387829a6b00f46a644398d2e10e42168d3519cd180e1b68ec48a4f149c3014f1f8a9a13d42b64cbd8a4e0dec65e86029e3b148c1a184e30aae337c7684f1b86fe063c04b80f49e33041c0c84e77869614a43768ca5030a39dc6564f178a82148c2ab493f85e60c4249ec93f127a1472255c4ab03293c561aa818c800b025400f80049e27151c08b81949e23135c27e4f0f8a9a1ad42b7431d824e0dc416342a38a52061a11fc35f041a0ddc18e82a3047d3c3601781f90df910f6218843d0a391c8e02287229b5733946d54d9f8802367a780c17f03023c02785c4b70ae53c2613f81a69e0f001c1db4f0583ee0a62781c395082134c669881c08faf1f5c3fe45a587f21692780c0350025340e0a18d029dff162c1c74efd87ce169277dc3e71df310e46834237806a08da77bc03d0df93ba6774899a9deb04bc0b74e9982b6021a11bc5a7046e06ca724c3ed01151bf61188e988dc716ac72446db8b2e09fc37146d18db61b420d2c6fd03493bce0eb80789de339240da8eef851a12623a8c751071d3bb62c381df0bb93bae651837a9dd318cc4d54e2d80ce38b26e2c3e30b1a0794723481f81a234a46c18dc50751001600280e88e7f0534252873e8feb207c3e280a50fe93a2e01c8e8a9c9b011c7264ee5808e0ea22d2c5a51dc93b9e160866e87ef16941fb8ee588720e8a771c1db02ae01ea381c703004137361f78dcc9dc3010c0a280748e071c0c76fc6d500f93b762a283129db712841508d8b808605146c54ed9896e0b2a76bc36306f502f629a8357017907462e9806703a13b5614781b08c0702940c345fd8bfa180c2c14e5d88be147c05281871cba1802769c537013a025c28e8327031d3b4629180e2826f04cc09b80129d9f11a4303853908e613a41ca8ebd092a156c68c4eb788e613a424b4e8b85263ada300c51f1d1517ee30085fb0b053b361b8854f02720672765c411081217141dd4ec986e2049c0cc4ec78a9e04a40cd4ec58a9e04a40ce4ec38c0e1132760ccdf0aad3afe66f85589d7b177c1d584069d7702c40c84313832e089637985568443089418982209d7313ac7594eaf8a8a22b22f4c5e908393a3e29e8e8e981714f47574bf986763a42544ca891816077c5fc4eb78b5606da758c53d1d613ad607e8d929d370d5474d4eb381fa125a758c0fb1d5f0d741bf4ead8a9613bc2b54e978a5e3a5a755c5d103993aa629087589d4f11ec06e4ea5805a022a751c35119cd3a8602f81ca9d3f) (q (ReplayFast.packedGroup 6 0x1a643a2900f021a40cc8188751205e19dc80584a10f520f441ee89e68f5307e481b891a821b1ea434c810d0cde24ba086c987021a25aa4c3c6990cde2622086c2a50296261c08685eb13f9261e34c870b0e1a1b9c36a8d7100f6128400e867713e925ae34c901a8e8b07e43d481fb06620cb416381d30b5e1d144e3891512f2270c4e783d112d61b346948d8092d7052c1e8807c8e8b07e40fd81d30e8a1724516892f131228141e885eb02963b7c386474583f21ea40fd8331065a0b1c2ea8745054a24344c1857312fe0f442d785130a2e128426483a90e8233943438987091225f42c58d328e8b16bc0fd81f903a6144c28b81c30e161c3437386d50e8a15cc25084c9207227f44bf891b1ad2052c4b58d7107ba122c4f3503983f2074c1d4903707a2260c3a88d69091625ba81bc1f903a6249c48683c31ad22464245890aa06b27dc1e28930a06724bc50283c513e940c648a89c3078a2702817d02f124627ec1e289eaa05f40bc48c83cf13cd40be1e083db123540b64ec83cd13a9401e80389e320571a1c51e50078d02401a814ca15204f1a044eb50258d02274a811c9e50d022902810c4b914b5407e80f83c907aa279a80fc9f9078627a280ed01d07860f344f5501d93f60f644f3501b8cde273a80cc9d500a626fa80bc56b0ce140562e5861aa0271a0433f89d8a02315dc336500f8d361a642d68582a01b1a0451c500b8b6a16dc4e150098d1619fc4f150078cf227823a8c9fd13da0f144934465884216443a88464a00b01640fa808a83db016401781ed0115400e2d48ca69aaf0a346ab4d318b6e34c25bbca6703ca077c5bb43778d560dda800c3630a8a34527ffc2df06ed3ff62a6836d0339336600e8591072116662cc8cd89bff37fc237439387261df27fdc2a101a2360a7fcc05501113bce00d8ef29c3708bc7094d3d845e386a5c4c5bf1a792de65bc8b8903ae29aa7fbc5150a1612521c9c73b07253fd6299849499b333641c94f4586da3d127f9c11506ce2a1a653c52b09ce329a738c26b05f639c27f8c7891eb53fbe29187ca83fb0d4435881fc9fa717141d947c19d9a1f0232ccfd31cd1183630686590d593c7e2a084d50aad3b461a181849d6714dc7594e0f8a563c7a2cbc0250b2d1c6e1a18ed084ef009413b424183be090211fc71b047d1c660ef87189aef01746bb4db980a236e2026c04d1c1d032602e80c89d3b019474e4d4b867a352a471c36106be238a7f6caab07aa2b0a7f5c3490d413fa61a381869a97352c0c3422581de08927f3c5450a8222ca7f2c48905313f8e2a287dc999f333c3b14fe186c63c4a7efc063187d34ae1b18d2a9fbb003400380b48de71bcc2ac4fdb8ba6160a7eccf7d031d3f5e1f187e6983f07940eb8c1e9f8b3f0c5558fc515853c86790849c9fab13f47e9c6ab06213f4629e86ac911b1484291888c9e370d5478d4fcf89be3f3a07bc47701ed3f3e27187b09f9b0f7462b4fcb8c1237527e4c15710993f1e19e81869f873f0c62f83c518e13f161e18ab49f870f441ee8c509f83169c308422588f608927a3c5d30bf932f61a38cbc9c3b38743e74f219a0e0a6a70ec7b904db149c3ec40f784da03da112c26d1c39064e2a28225032538ce290851f1049240e4818b78982b040c08580869803384c24b829309292fde6358c7707a22aea451c329063e0a7244ac8a305e20b7c44a4bf1867a0cec19f88809527016c017808a8de71bcc0ca4a878a8a08940ca4a8386c63d1a540c28b1e41212642482df109507860f08a87150607640f28a80950f07840f381dd15012a0e54181df17e107865438a9303aa07845404a93982a075c54f4a8798022fdc0ed8a86950b38cc54281d903ca2a4a542ca8503be2fd2719cc091586075c6104b8f89c6137c4264ae195c22f445e28bd5171e2f4c5398587008a38ca197c32f06460a727abcca11ead3efe09484f109913e0619f8f811eb53ef62ed86909f7715141b18fb98ab21bcc0cb4fb79dd6065a451c89705c2228a7dac5b91ad10c4e2a2836306250bbe17782dd0fc53c9e0068f269d2b384c74a8d570891137626e811702b23c4a7d9c5ab0cbd3ae629b8eb89f63017409d4f998022002c7cc4f8d80aa3e340654f8f80123e3a7d7c009000e032a0c5c02f010d03e629d80f903153d162a78f449e7b0d6479e4f198a6e0d640578f189f5b076455e4d738a9e35ca353cb8719b63a54353418b8162062a7d5c33906f919262e786489f5308341a086c09f4f100c32242d78a061a8a158c2d7056133ce6798d490931191e323865e850309a41404fa587e20222071c2e51a96038a1c0c52907010c762e2858282730dc409c41cf9d92049c0e7831c9f4716840da4f4988d23d221c0c381197d391e1b38e469f4315dc32f4e17807a385a2cec59d0cbd0e063cd838101c53e7e005800f010d3de61f884c892073de45d048f591ea19944814f059e0a0a727aecf7d1eba02e27bec00d000e02e26eac3570cb63df2015c02b1ba93e761d0810b19e53e6e299844d0a2a127274dc3551d353e267c3802f05293a6e07d8f891d353cce2e48f330025365610a80ab1b290dde1af83769f3302e40c8469f84361a7a7cbc5a10b3a0a6a7cac4e908e63e4e1ca8cf29f230d5478d81091f113e1e14a8f8703653cae23984e90a660e5424a4135826a04c40094d0b8d32) (ReplayFast.packedGroup 6 0xcc44f689c112fa40746be82a513a5059669980550bb20ef40b288c1130225ac3118e21077e255422b8a109c43254422b89f093033884683496ba03e25aa460c1650bb223042d085ad203e27f2460c5d91e1a059401783bd021a146428681b3045e112c683901f13fa18e45034165877a043404785d902ca230431d89fc918334cc02b85d912fe01644e1810d065a0cc415289d502d23bba152c2d303ba0a9416387e282cb34cc196805700b204341988efb079a0f0c7d982d3058e3f6c4608327066226040b2897c9fb70c9c19889c5138205960b28fe491830a940ee88c09f670c9c1988eef02d205947f289d29ddf17642868517205a02447774efb8c762662699c02f077a0434045497993fa25ae4f683bf141d17661de810d12d62a4c2ec496b92f23c141de8d3313da341c4b58e21821a14642868ef71c36112a4b5cd331e0a25aa699c97907c60f943a8c9eb1a661a0433c87510882284c31e8a3e9a67144c286869b0a320cd42d68649142a290631e8a4093d71a644f587271a6627d2393c6810cf2274c22089f28bb33c1449385d912f224642d6900f0b9624ac289850d0d36146419a8649125e16bc1de803d1e0a249c7d9891f1df63884494877b0bca1c9c320892d0dc61a0448b4fb387be248c24486791259388680785cb1256341c20f810d1c26086477d8d8d125125e64bc83dd077a0f54710891f1ef718f44984e21821a2a4a2bac5ab0b4e15dc2c5829f1c4200fc032806700b6243448a8923125224b448485b70c5224ac2f2823d0aea35e449745758c820abc2ba870f038925e60868f0512f2249c1de8a929e0b168418e4cfd8d32173c67e4ed999c63b643c14edf8c4a281a745c04302961ea2725c9a10d0e263a721c9e10d0a27626d1c411076d362600e8b829b031a6c34c8fda821b07a408644bb897635fe34c8da2821b07dc0864d719ae2271422089cd1af219e44e74d798d3234ca6b8c69b0a320cd4289850d0cfe273c32485ab0d0a2732546c699151935be220892c9a67173c25b866c9473162c1ee8d32940b19e45f3498987ba27a24c3c679147125d634d901488831a6434b8440903f018406644b58d9a34a46bc8b8888830a3c7d941fb8d3219b433784a105421102086c10d03f62662220c44117110c7634d8699063904364c7810d03f2207c4ba8915096a24624c1c41f0cef00d41178674896b07e425a891b0d16248c25c89870d3219da25ac5b703f2074c1e18cc90b160f0c0298681125e16dc3ba877319ca034469481c103860ea411d82a1094212d44958457121201746a2890700460e424bac81f131e04340e986990d2e1a2c3408687130616ac7d982931efe28144c48d6907ba34cc39a873d01a21b5c4ba84bb0ae619b415085af0b9e3dec4e14975939e25d402281510f5135a634d8519066a144c28689f50c92279a502c58b0b0e27dc31989ee9313207c1e885b503a617743ba8ce51a6626424c1c699144228f451f84bb1b8e19b451b85cf1406114431e8a12903f263c4c18989140a207c345896d8d0e288240fc493103e1a2c4e2481f9ad20f44023900f0b5e074c345868112da288c00c807b103e1b326b4c15702a225b2502c489064e0cc42458f0504be34d24c4c98f131212240fc8687125926260fc868b1245260e2d681f9131e1a6c28c83350a2614344c1891b0c92261e340892e9307260c4c389ff0c66281a4c3c983131e16b434d8519066a144c2868649130e18cc81149878d022f9a4c1c98f021a261c03289830a2616b4286869b0a320cd432486812012288a4c3c1d3131e403c2d7810d138601143408a05130e1dcc3bb80d10daa070c1508d7f13f60f940ab807c930f3b8c1f2868713f61224501498389720fa41da47518cf2404c24489e08cfb005c03c46778b9e19b2086c1f903a61a641968331058e07ec0868917137e276c4bd80450b6e19f44f187511306274c6648777130e1b544ea87a90b9e053433b84b713b1261e2db80450ee61ddc0688d290daa360c1d481190f51260e0fc891703f6276c3a885b7008a074c34d8519066a144c28685ad0c9227544c187730eee034469486d51b060ea408c807c930707e448b81fb13b61d440e986990d2e261c4f0898303563eca4c3c5b70b1217724c1c5130a1a1a6c28c83350b5a19244ea8e8b12ce006439f848913b11d461ee83d113a627542e7900e8cfb07e40868917137e01144bd81fb13b6074c19383311ade1c3436a825f0cfa0f941ee89d913a6122c7f28d348cfb19e44f08e8b12ce006472145eb884e0e3a086c1fb03a604342f58751138e260c022807f02961c3436a867d13da007403d897987ae283c4b5c63d145d19f60fd867d0d0628ac2448a1a8ea31a0408645eb83f607e43408926821b07ec198832d058e07e40e98699021a17ac546892e8bd71a6c28c8699066a144c28685eb138e25e44e780430296173c324900f0cee16ac4e084b7139a1ea44e287510d9d17ae02287450b9e28b44c485eb02961c3436a87a913ea01f41f28a23091240aa3d4c3dd1c951d16022869b0d32403c2c185ab0e8a40ac33b84b70d32144c28b866f09951d163a28699130628b44f68a2b029619dc00e807b096e1b3c50d875199ca36223a2c6990e8a28b44f6867707b612dc50d47458d320f941ee89f519fa27aa086c1fb06620cb416381f903a6)))) (q (q (ReplayFast.packedGroup 6 0x19e4342892f1af2248a154c07f021a179415489271232161c2d884210b0a241c243879f0e6a1ce43bd85f708aa24242ec8915049238b22ecc1dd0d76245c3288d6e8b0b01fc22d84450cee115448442a9855215dc6ce82a90b56145c286839187ea1252154c2a9005e04340d9822f02ce1c9c017810d03660864289850d0d36146419a86490b0e016c03f84211b1a1df439d879f1706251c013867f12fe24cc1fa8d9a855300bc03f85e502ca04344f6859108420aa40d98e11043217e44a042a980b615dc2d58dd1075101fe03f896b02ce0aa44fe816712f90aa603f8f05133101fe4b5807f055227c431289f6855301fc4b582a9072115d602b8e988723270c66b892b0c4a24c2154c07f12d60aa40b38edf14010aa603f896b1342059408682a9088218a41c88a3689971a1450f43918722272c771877519ca33621c8cce30582261a199c1df008a34c2154c07f12d60e4431483ef0bae0594086832d0662277c0f3833319fe3b641638985139622fc1548744872301fc4b58629143e1a2c4ef43338b9e403203fc96b0666270c3fe85b11342161c0b2810d0d2e132c2ba8ce5072201fc26983ef131e079c466863d0ea200742268eff0bea22dc117894880ff26842c3816702ca16140f385dd0ee61ddc06886d50bb227cc2d58d811ad201fc4e045d98b0e059400e844d1dfe184c51085ab0bb1184e0b2801d1dfe107c0f381570ea63b843d480410c26251433b895c8c2704342d58e4f147d161608689d313b227843a98e4f12cd0e464b58333072115d62d8858702ca1dd42ee8ee303ce26fc6c085ab13c21a1467d83ef13b1132e4d0858702ca245c26587750bba1a1c340868b125a34f449144cb923226842c38165021a339422689071c221a2c2ba433393861ff44d0858702ca04342c287750ee63394068844109960ccc48c892d089a133c483861312150cce2208ce51342161c0b2810d06660ad44e089cd089a133c49b89650c2708bc6ab43339342184c67283330b62161c0b2894f03be01140e182a11279253e4e0894f089a01846a289368667161c0b28333065a08ec12987231382113400e893713063bfa49ecce51342059449e8a8d19b227d22c2c4411342059434d8519066a144c286893d13f61a1452086491af216144e28ee30aea27aa4fdc92d147a3b8c2c289cc927b11042eb863d1279270e0b389928ffb059c66b87fd080627ec4e1868b13a9270e0b380910d0a280a3fec02f0c2605940868333065a07b47a789c312a6094c11e87fc99af04344bd44cb821a144c28b85d319c6019c6d482c1076e0eec1f784ca8aeb248c1f78574947f36044b24a35946619e46bc8be6934318d431e8a3492f70fc4549496f93de169c393c7271ad125ae0b389f91e0a283c346816713f23c14507869b0a320cd4289850d0b561924220902892d31a6c34b8fc08d1b284c33c8685142a35e450545f98bf211320b3c68d02ce2652346c68d0c4e26b2468c24b0b9a186a43fc4450c211a36228899e8c231a6c34b85a704621842318c61b13e117ae5c18cd70b6a3322226c0230bd5059e0b384d31182059c26983a98a2e143424a42c58d0a1a2c4f041679df60b140b383918c7a1a1c4f242c582ce28fc31d8165021a0cb419882c513da286c4ed8a2b145a393c4b780270752289c2c883910e6a34a42268631138e076c5c48927094234ca318c5ab0d321a6c71f444d858a18ec51586970b5628fc1d48a27021a393c4f68519064e14347088941089a064421388d110fe1a3472f8cac875318c451742c5858a162c2c389ef0c6227da162c3a90eea1ddc67286d512d626840b38165021a393c162897b13a625a446784031232011c00c815100f525ee0868e4f02ca0e4451c80271216100c6ff84f51ddd176608685190a26143428b86350bb10ea64b585b502ce059471085dd058b043472785b502ce28fc0b28d3d13c6274c4b3802707221cd46948ee7058a35fc4bd84a100a20ea2773c5b5074a0594086832d066240644df83a903be128448b8d338ae634cc1634d3d83ce07744c685ab0d361a6469e892f1c7f17442c14e2182ca27842ee81e703ba24b469e89cc82cf28fc52081671c41161634c830b8ba23b9a0b3c63d0882143428b849d0c760594086869913d20a340b38b5f0b0a15dc2d3830b0cda0b042508eef1c7e27b44938a27138e00745c4874119ca08bc1c7842712813bbe201808e9c7f24c44e881df03f538862868517088212522ecca1d1c22176251fcefb0c7618f451f4d3d880607b2699c02f08061c22696c169011d28fe330893d0882408a4f4c0391c7d25fe33c896b9182288249eca2f0cf228fa03fc1db00fd23060868e4f1efd1766213893c82cb0ef40b288c112d6341c2ec897f0c6e40d24bfc97f07960f144f4497f923e0efc48c45d982ca0ef44b58d070bb2230448d89e707ae27e44bec637140d25ae460810d12d6384c117862c92d72304222810d0a32143431a8d3d0899111608685190a1a111c11b84448c5b043428c850d12d6384c223862d089925ae28c850d0c1618ec22548c1933217640b2899307a22442152cd2d123e0f444fc41658bb20ef4086802f1a6605947d18e17118227f480e808f00b2015c4bf89c3065a0cc40b482a513a923062ec810d02ca385c0178fa31a66015c02c88c107862662460c3bd065a) (q (ReplayFast.packedGroup 6 0x2e545f4823d16011e7617b8e388efb2a2c0eb81e5184d036606c83368ea31d6426a8e6c8e8b05a40ae84cc8e7b115c57c473787920f8c553472788aa2ef238fc45712a91c2675f85268de70cfc3ab46bb9fc2328c76b46ab8a460cf4800469b8d560dea33bc45f0ab11926732875e8c830d6c737463185ce194c19f87590e3e1e7418a8eec8c5b14d435886091d4518963328c188c2732cc76b461186ba064214cc34d053117fe19f8cba8bf3153c7df429984d60bdc14c45d98a4e337c27e45d59ece2de22ddc2a9169516ae1b68e508b331534298856c8b1f141c1bf45859f860f3c1f283db18a5133e1e083cd1559131e0148598896f0f6455b43778a8a0d9c37942dd85ba0cfc1bb84fc896b0f747b9444d999e149a222c64f01be1c521c7c0a11d090ae61f1858b003a0e3c39b83fa85670ae4159444180b236621fdc04107c601e20d2c047003606921fcc58d0bb90ea632d8e70858b1644226416782ce2f445e283c9176d0aa61548b47094e2f02154c4a509462d4a153c4971cfe12620b3c167178e0f345da416787be0f1c5dc41658a5615aa086c74d0aad01fe154816702ca282c03f900f021a385c16289d7051e284c342867b054d0b16341868b054f28542e18a0e82cb043403f8e170b5a0a9c14782c502ca341c6ee863d0c5a11120b2c07f054e0b140868e17051e393c807816507f60fe41f383a900fe0fe4162863d08810ea64b389db122e275480485d1137e113c0ef83a8888b2794220c68b145d0b16154863d14490a9e154810d00fe16b42868517054e27a424c42a7855201fc15383f9058a390c4ed42c580fe0a9c1fc82a9058a0aa422042c58d0e0b145104441888228aa153c10d00fe385c19383310532040c15482a7088a12d4086808f055205947bd81e7109a055c4b644b58c7a2792153c10d00fe385c19383310532040c77c808f0552403c2d781651e0a17042e182a7122e27544ee89d913be278c2f285bb0e8227842c786410ed50a9e198832d0b86171c16482a7096a233a153c5130a2e131c48a892f1236248c15384a311dd12d62e385c303b6271434189ce888b28ac4ed84418d12286a154c2a9084718f44d642a9821a01fc709898109e60aa20b3c10d00fe3bdc0b3899c87531b347fd84b4856b114c228895a82cf059c22d807f201e260415a84011e0a170448d845112550ad603f845b1302059c15a83ff12210ad6086807f1c26098422d85f10d36144c28682b511a20ea215ac45b00fe043470982610be2403c15a85c90c7e0cd6289850d202d0ad603f82b5066a403c2ea8627204628ba19ac07f08b626040b385ad0d36146419a85130a1a19241f483ed12460ad4804892682cf17c422d807f201e043470985130a1a01ac0b3898104c2177c20785cb0753405c31f439193d2368215ac07f0b5a00f4086850d0a2e3bc20b3c16709e601fc0868e13055309847ac420194761144503416788b6260403fc10d00fe116c0b3806b13863c141008e2d0ba6019c6c085ab0f0e092467d83bb082212dc1c882a9146e11544ae42a9855211544c342a98cf2257a100c20113863c140b3806b00fe059415489ed138e00742c88421008a0e3c39a873d0dae01e40ed89db088228ac1d48a29072216e415a43a98c4e28ba1c8c95708aa28a215ac9ed0b22116c03082b51452179435d8641145a173c6bc8da2856b09444ba42a98402059c03f845b088a0594086869b0b0e0aa44e081df1dc60ccc3b9823b01a20e4421289391c2219dc2bb8951056a18c21c8c9c31e0a059c035807f08b611140b2810d1192104426989ea855301fc10089c302ce05946c48ce50eea3b8c15481e71ae226fa154c16502ce080403f8d8919ca1dd47718cc90b62274431389ca8403270c782816700fe0594086869b0d3208041d489ef144e00742118943006a0aa451885cb0b0616ac51983911392077c022822f035e01e43678ce5099e1a1c4b8828d13b90e461d489c3055228c408680670f0d0aa61d489c31e0a289c15489c91b0216ac5198685143a019c2e983bb096e2812154c3a900fe08044f784231286270c7828a2702ce007422d844502ca077c71b867712b108064e18f0500fe116c222839102ce01ac4e18f0500fe116c1008411088a043446989c302ce01fc22d844503ce18444ee8441146908064e18f0502ce01fc22d844502ca04344648611144e077c67d89c882cf0aa40b38f051236080410c89e70b4201fc22d844502ca04343088e1113fe24ec2c88421089a1ce43bd8d8d0c462802154c1670552264a265c45512a50ea603f845b10fd0aa603f845b088a0aa426583a90c2224a21d4c16712de0ea403f845b088a1a6446085850d0a19fc5198a3d12d2173c2ff45858d36146419a85130a1a287451085a70cf2192451143a9805e01fc22d844502ca0434196833107ea0b3c1d485850e12338c211897711da263415789a88b0b04344ce82371269132e154807f08b611141c8c611144d0aa615485851332264402d802f021a0cb4198839119c636042d583a90f0e132c51b43a980b60fd4167808d0e1205a41654391933e01fc210898d0d321a6c2e585830b5601fc22d844502ca04342868517075207741c888c887531a6434d85cb0b0616ac02d802f021a0ea41fa808d02d2263a2c2c2a90d361a64493892b0b96160c2d58487925a) (ReplayFast.packedGroup 6 0x3fc2041c0830102004a0e8c097006632aa0decca9063e063a03ac29b1c263e6a020c0610769005e020801700e9001665a80050545059e1cc80b1088d05862a58dd88283173412582b3039903a62c585b1084e38a2046c3b70afa1072010c0450e32008201fcd07083210cc20f8e130432385c046848b007e023413e8d07085a07ec0748141176a29bc7eb8bb8828312246838417083210b428885151c2e16b46ae90211e8203dc2c18d0d076201840cd87a50fce1f343f58117169229641f18b4c81d302340fd848901d240840b08bb9177e1a1c5cd40e99c2e02342448e1306a639c427584f5028609f42458d07083210b4219851104ea03dc68680e900c2066c3f387cd0fd61f8c6da811b169103a656e8a6f164e2d1c00b80d301d21b4c761408d8a2a341c70b808d02821da4081828f1b4105062d681411a7e2edc0468a6f02ce341c2168bb507c21ec20b3c15302ae2c9c4f48b9a82830234683842d0a36144401e8e131c2e16b40a089e9020606f45db8a6f02ce091c7e48b9a837b1444683842d02ca146c03f81d11eca1e943f387ed09c236d45e24141811a1444683842d02ca105c21884330a36145401e8e131c2e16b403f8da1051e195c3b48583028207442e58f6515c22e3c46584e5109d05065378167048e0504426408d9a0e106428a8e17007a16b413f81bd011a004c07b822502ba296c1528b9a837b06f402d82a5976e1a2c5dc427f9a0e00f40458d9f085a2ed402a8af708aa36445de427d9a0e1064219841f1c26086470b848b04fa00fe6e180f71a1a00fc02d805515ba2c9c5a38af7003e034c04a80a70d721b6213ec4891a0e105c20c842d0a36144428a8e131c2e00f42d6807f03f6091c6ae81d120423d0407b85831a1a172c030827d14f629d213ec27d03be2f7c57e8455178d09f65c98b8d08aa2bca123c07f176a29bc5dc81e703be0f8c5cd8b8b03d638ac02f8063048e066c3eb8af683f734fc31c8bc2837b016c5cd8091072103260f481d0809707e44bd4001935a000424381bd0096032431e81fb204207ec1968331058e33f413e848904fe28541ea89f484ff09fc1ea902684ff1224812427d83f60cb419882c719fa401a0fdc331054a175c476848900620cb40af82c7200e15cc13e81fb09d6023a13ecd650ae5032602581bd090e175c00089ad00fe09f410580c903f7098c33840c98192159c4ca898d131e1a044d482cf132611440fd85c9133d09f6000848704fa012e1558001037a0cb4198827f00020ad415689ad090e06f4165804b05ae12ec80342d780fe0cc4193829502d625dc42f8911028a2582165c07f06620c9c14a8cfb0bae1a6434b863d0cbe12242d18d5900fe264c4c58911132226544ce801b0bd50ad60008487037a123472542ad855626b40008487037a33ec156863d05490ab6196833104ff01640f88d3904fd0aae67d824b0492264c4cf8457129909fe60182cb039509f646780c980fe09f406489b084fb01fc0f181dd135d09ee72d84c8837b121c00081bc841f352424b41bd932e1a2c4c740c983c607644df404b80fe012c4d889bb04fa258a025c97304f609fc4b34021808a3bca000c9ad0c7a26b403f8487000216342c381bc800300044d682b5066a121c0258021131a0114150807f0192083c3ba87730eee341469486d5070a0ab415589bc855b011403f8a8d0ae612845c489b50557006c0d38d0300f5083e2db85dc8193121c15a83350002012c4c685b7019206fe3ba85dc819306fc24382b5131a16dc064876a837f0ad424380010096198c01040c9935a0ad419a84870002012c010898d05560ab416986930d2e23fc467838511f20cfc1bc872d0e5e3294064825f11bd032610785f305ae1c92025c07f03be07944d740218002121c19a89ad056a189c03f804b1372272c2db80450041012e0008487066a26b403f85b1019201140e1804b01a21dcc77181bd8c6626da064c2b51319012e2d88021838603443b983f88003132c2438335135a0ad4313807f0d26247c48a892b122624142db858d03b20fe422887750ee6246c6728d0501a21dfc02589090042028404b850d0002013c0d3848f121a131449781bd037e23c411d8633125238f40648037123106f61a081bd055a09a430a85e70bca1c42286c07f122607642db83f90eea341401080610b1a36bc698402180fe244c48380210c6624a2265c487066a0ad403f8203131a262c0ec88ce809708f40258d30890f23444cc433591a226644d68487070a0cd2243cd7d090e122426583e307aa2462265c989123d121e152848707c61a3215ac9ad0c4e234467d82b5141e28a422889fc856b234467d81ef11a601fc15a8b7d13f2284446781e5123e1db438f42b591a233ec0f788d3056a132c03f84511372391449544cb80fe1464289850d0a2e246c4d981e5119d0ad63b682b5099628023b6c0591bb61db2469c8d319f623b680f897891a733ec46980312009234e1528a0f124e0f2c4fe48d18c7226b2466c02d00ae056c04448b988e6139c24a422183460882425ca9b153e0f2454e48479172212c173884691730bb417988b89193002c6b648c189522eda45fc33d1ffd22de1b8812705f638e239ecbcb0e7a2ed2379c5210de521fe705875e85cb0ce4172837a8ffb0cfc6aa40eb81d63dd23cec36b0f391ea617b8d108f3f))) (q (ReplayFast.packedGroup 6 0xee2012cefd17ce09e45f181d9165a00940dc848f0df61bfc068877b038218a45f4879f0b0e0ff420f8577074500fe00c827917c62cb44d289a9007a16b40fb8e1103662b8c10c801f008e0ef46838485083e014453e81df07a22f0401f84af00822c04810809516a63b0c36880a680a30ef46964047803209e45f1804703be0142023c03d0b5a07dc0d989a5036a1b641c186e317da006413c8be3165a011c028ca7d07fe35f2023c589008e1de403e40478286051418682bb16a5006613c8be317b2028c5d1809304f22f8c0238bc101462e8c0728bd900a229f459680191346269c2c681e5023a2e54022844f04ee1b3c366810f1a0a03440b681a7038609d41508309070a2fba08ec27917c6014453e81e50b1a011c5e080a3174603945968bd907ca00646d98b5300861c02072c5b70b622e545f4806703de1e1a051c27911722f8a023cbd904f22f8c426827917c62cb45ec805114fa011c049cb85007a1b8c30e404785a6011c2da83a502a60f9400c89a3134e16340f2807b0d9e1b345f78d051a520e140d38ee51a2e09d41548277172a07bc15f830680a32f6413c8be3165a00c43108b850b1a1b6c3288bc10b6a1a2c5d18bef04061dcc1c287410e861d1c3708d050dce1c3c0288b5302ba36c41868b95054207646c14051804a034c0288149094a04746dc82a101260c1c13a81a901ca08640518183016a2b8a3b9c27917c616d40188d171c062d4a328c65117b11c0e67d8b948ca309e45f1803107da194236dc03104f22f8c1de83cd1782194602d884f0115188613c8be317b22134048861d8d0a2fb21fec3e7053d0cce310829188ae2fa213cc63917dd090631d8bcc843b086c53e81d7003601740308b5317821cfc5ec848b09122cb45f6814501a61b6a010c02117c6086c53e81d7043a08145d18241077a0f2c1f08bc117b21dc472a848b097212845f48b2d1f6a2d4a120c02117c6086c53e821d040a2e8c12081d70036011403d86cf1a0a38ec5f6827909262cb213cc02117c608741028ba3043629f400d804503ae090403d86cf1a0a09e40d385930c5e2f9a120c15702a22f642458b2c843b00845f1821b14fa075c022821d04820fac5e0829109422e243a3870f0dae395c33e823b1a8a2b8a148c02117c6086c53e81d7003609041fe8bd9043a011414886cd0cfa01ec3f58ae2852300845f1821b14fa075c00d824107d62f041fe8bd90e7e2d4c10e8d211aee025c0a1845115c62fa4381861d17cd0a263118be8848300845f1821b14fa075c10e87e684671224596859717d908762cf83cb07c22f0471a8bd8843701541038dfc804300845718037043629f402a821d077a0f7c0458bd9040612243288ba2843b015401b81d90b6e16342ee87750ee634140688e2717820fb4045808904062e8c68f8d8f0521086e0108ae3012e08cc5f381d90b1a02fc4d189a700360f8c77183330eea1dcc11d8d0501a2123c0d3821d043609042288bc100c23512010c0bf1346269c1448a7d008a0f8c6e2802085130a245e0845117d2189c5f74687891219463438bec851300c402a83ed011602241018ba3051222e2148cb2d02b62d4a144c3ed09d601020f8c1d303e219445f68ed519b60a441448ba31f121ca60f38a7c8ca316c42c586510e5107c67278b5f17da0a343438ba2804f37845f48ba303e2078c5c2802f1e1a2f9c45c83ff08062ec45e684210d0e2fb47278e2505220a245968f89004e08645c18ce10b0d22e63458bd887e32f642eb868b0d0a2fbc5d18bed01222e140ec8b951bc22fa44658b0111720fc422a8bcc9173175c45c48cb9ba6174c45cc63d080d217e31e8bee909f080c426c68b17451fb60e88b2c8fd7054c0a68b2d03a22d4a3c4c5210ca61e243ac47e388ce2a523d8c35d1fa110de21b842d08fa1472147c28f1c49002e0058007027d1ea638d8cdf05691dfe19e87568edb0b9c34d476b867a1cb43978ca10dda15740a481848a2714cc28941678a76059a1d8c4eb0761032603f80c8899f0f3c267471f83ce3a2a2c3c5871b1912d61ea84b48e3314ac7444575805a15d20b0c4e702c118361b587a8888314ac45c43a986ae0ea20fac1f5088114e629c860c81b73dbc06d423f8e6208fa2e8c5d11e651c467938f5c8db301fc71541eb80fe07aa369c07f1501193623084fc84e709cc326465985ce196235dc52111a91a6e34d85568d7333045ca469985e232f2349c36f05a11a3627a85708ce32ea425a8bc6852f0a5c22282948cc71484309c33f05ce184c3ac46158a4217cc308ccdd1e3d17ce2908f5a8bd7329475445e78a8a138c2e6c5210aad172e2908f808b4714f4308451788fa0912289c4691e491436193837e899714b473944c596ee299c5c881d7170112ee2518bc281c70d0c071448795060c42219c14f14e510c618f82c6856309a415843b18cb6387a1c3c45f0fb103662678aa6816f003400380b681370db42a68f6f1ffa3a5c0be869706a235343598387013603620caceeb03290e465d18b9f0cfe2e8219ac11709ae2a1a198c3630bea0aaa16bc37304fd0b3e26b8556855b0d3c2988a5f055a0dfa165cca91ede3c2215ac4d71e2d0ab67fe81d11d2d0aae19f8e8306f90a96650855c84ff15343c68cab033905660ac819484fb0bcc19f86ba848f1bb46528cb519721a820fdc65305ce) (q (ReplayFast.packedGroup 6 0xe3c68e41f38a9a14c42b741f18ab6160a0f7c4f30ae107b6236801a839b1cb417981cc83d702ac058805b0025073619f8ed6838714c42b541c18a5a33e20dfc419020106e62a78e78835f0d3469d41a984561b4a0d3c4e31fa906966ea865b1e75060e1358e87053a0be47294141872a13dc29980fd1d6601f46f2847708ea17f405580830bbe104208ec5330e2a32b406f879b1ec23792074c2df05c60b6442e40e58a9a04d40ce40c9894e128c5b140a786b2063a051c3291995024e5b18b6909462d92027c04f1b0d00f601e828e8123040c27b807d8a2614547c9407b88da15c203cc6650031017e271875680972a240258c2503ae2b22025c1e503b22a5a023c0c1160500fe5c38be503b22e5a015c77d15162fec0ef8c0c804f14c46a0863d0b3100962a58ead09de18f42b640238a56153470784f50c7a15aa010c5210555006e2768d62803300645d8827917c6006c1de83c307aa0f745e08bcd14fa008467d804b0d71008613c8be300322ec400d83dd14fa0f545e683c3178200840258b84804300845d1801b077a00645d8827917c60f0c5e0803f07ba29f402d83d917b233ec5ca8645165a347c37d80d11b1e0092010c27917c600645d8801b07ba29f41ec8dc917b1006e00c8bb104f22f8c00d8a7d008e2f3401086cf19ca3624049402184f2006400d8021008e10442058bcd176229f400e802317c60fec5808061005601145ca85d3004d00ae13c80190036011c53e802b17462ec45f1871f16a600740118bcd07f62c0403d867d02a21fb4571402b84f2008400c801b008e102c5d88a7d003a008c03e802b0eee1b5403c402b84f200640158bb1004633245f1404780322ec4011827917c6011c5e085b519a609e45f1801b14fa006451c8bb0808f008413c8be307de2f6402380e51099011e13c8be300322ec400d8a7d1472008c13c8be30032334c5d840438b1e0672013c043077612e45a9401b804600645d8827917c6162c0488be710be2f34210801b0bba1dd4672838a803709e45f185b70b62006c5ca4023808e2f9c011802714f9008e0518b9503a609e45f189a51352079c0f28ba300462e12013c04717ce00840138be904f22f8c00c83f107ea100c02f40a384f2028c5f1402784f22f8c0138b950147077c0ec8a7d1e1a2e12013c1d304f22f8c4d289a9004e008c6f08b8503ca29f2023c021003209e45f18047172a077c0ec81dd14fa2e145d183f1005e05a41fa84030eca2f045e684531601011e010801904f22f8c0238b8503ca29f41f88de107ea100c5f4805f978211445e640478042009c0e98019176209e45f1858b134a011c3c38be90bca07ac01a8ae3058a109c39c873b0ef636342fb821903e1009e13c8be31746009c394404783a609e45f189a513520034003805f00b2019c5808a7d1782079c5d18e310146089c02340a39c6206bc0d982850aee15e412181cd042e0aca011c5a704621bf40d88009000e0a2c142876f048615f410b82b3039500860108a7d00322ec413c8be30046339451c403f84f22f8c2db87028047008453e827917c626944d487070046074c0f381df03ca2e8c5ca8b8519f62f040538be9014600fc00680071cfa38c42f682b2814f269422b8b010492017c6dd81ea80fb01140218b951b662d4a011c02317dd00fe13c8be30476092c3918b94805709e401f8be280471dd400c8bb104f22f8c2c585dd0b62189c5f4402180fa09e45f18021172a00645d88de100562fa4571802301d2024e5f380918c662fba03ec27917c6074c0488b8503c62e8c03e8d2d17b101f60108b9504f22f8c0488b8503c62e8c0fa8b2d00fa2f042da801917621d4c39a8d291a2e2d4c0ae86be812300840f68b9480fb1c0c010c021170a09e45f1807d03ba2e8c0488bed1afa024a03ec021170a07e43f3402180322ec413c8be303b216dc6d587751991006e6f08be8803301f45f1801914fa006c5e0821b014d006e00c8a7d1b3e01f45f14019803201f45f1848b00362e140ff8bd91746124c3448bec803701f45f1802117820fac6848b9500360874680401b960201f45f18241003201f45f18021178234245ca81d70036122c5ec83e11c6e0a22010c07d17c600840eb80c8804301f45f1802101932e540f980a79602114c1998bcc8043006403e8be309162f641e7803b00422f3472085a515c62f9c2c9821f0349008600d801909162f6439f8b5308a62c0402e80208147074c3c3407d8032124c5f6807d01271a145ec407d89160062028c5ad13d100968108b52803300640128ba304f21a1c5f1402584f22f8c012803f8b6a03945e04025934a26a40128b9503de00fc5c2803d0b5a38c406481eb03662f0402f82271602011e0a08290807f00945ca807d04f22f8c00c81ef00a229f40f28b2d007e011c372407d804a2e540f7801900a229f413c8be303ca2cb41fc8775008f3414023405180620ffc0b48d26807f0ef40f783d1178236cc67187831db62d4a012c03f170a09e45f181d9004a1634596805117da165c68281be80a3122400c4025807e2e1400c80251b9229f2012c3bd04f22f8c0ec81b9003201141e883e317822f340128009000e373402886fb01a2070411d80cd0f3d01461198018808f165c2448bec804b00644d289a91dfa2f9c0128219043e2b8c6ee843b0aee3df42178485095e) (ReplayFast.packedGroup 6 0x61e2a886b6826f173c1a9866f093e1604137829d0936186c0d68e2f07ce08c431f410185262ecc2638b8681f70d7c45240ad80d204dc7f780ad100e1f0c1a1847309d203ec3ae875f19421bb43a48ca51da21c6c0c380df0f5e02847ca8817082a117c65f881b06b614d424c8eb707120e7421485f102021f5416d82110472095471241018a6a13a40be830a81f7150c33b881706363b3c40d40ad901e0ce405680fb0ece1b2c1738ed70fb903ee09b80691fde203c05684450a8619dc07d81011d9e209a080c7db104a0b9c1b1860b07e23d2207dc5430cee0c6c33187d8815b203c09b84e908e601a40be854f088a02b434b835b0a6a147476780fb0ebe1d9c37686cb193e1c6c1dc841301be118c04e84991d6e04a42fc8d61083a19541f685cf042619bc640817081f714d41ad817d0a863fbc33b8557083603ea056c445101e11cc0348fef026e02b43ae875f0ece1d3c37686cb193e1c6c1dc841301be118c05f8f950bf20e940808471104904062a1841508be1162056c54309d211cc33b8471104a3c7430585331f2a3d243da80f1015a17e41d6810088e30c6c413444580d21f2a20dc1290c12096420d86ac86373cac2228f9481c70d7c071413780d23fbc18d8815100e11842a185590eba1d7c6508ca51d52206c09b87d504b20b6a18dc31b08c220821bbc4610f890c6e0348fef063615141b185590ece1b2c7d586ab0f7d0c6e3ee837700d20c6c7f785430ab21d7c3b386ed0d961c6c23983b90826118c27581fe88c73b343d644138272204a1bbc069063620243e984df09fa1d9c36588bf1d9a201218dcfef0f7e1ee43e2833905ce137c2a1869b06be1f0218cc5210a46222218ac3c3178504de0be86090a6a0d6c32086ad026e13ac185c12904b2106a09bc63d026d07fe094854f03fe358209bcecd026d0c2626f881485bb15142ac83770eba0a9440842db9a361fea159c3631f550aae22f882485070d641bf41918a8a3ee209bc0e906122e72074c19101d204da0c8c0e905e60b9c42d413790c60bb447340e185c622f2034c81d00d21bc441383590b160384271818d0f6d0386159880f05ce0ce428f80e11fc61f741b1869a81c30acc407864f08e614f434b817b0942153c0c6851d0f6e104c17383390a3e150c33b869b0ebe1d8418a831906360d7c38e86c705061414347869101c2190c23885b30f0a199a07dc4e30f65039e16d87ac814f117c3d940698de201a478c80a7015304dc75c40a780d2029c37880a90272334440e85b10fb902a67e7881d0f6e20bc41388211026118c16e4069814e0d6429b8f1909d20aac75c80fd1abe16a40c880a9024601a46a4864701ce3a9c25140699e320d6429b80fd032202a40918d5f09d2089407d865701060eb40738069061605c2155c4e90a6e154435b86f11c660d645ed8cd106fe037c27187ab0f5e18c43da40fb86b203ec112858e83f7142471140a7814e01841ac8f0883273adc6a482aa814f1bc42d580a71d723c6409bce7f1abd029e0c984d30b5602fc2a886b70de238cc2398cd1014e07ec09b866109a2153c143846f00aa2f3c5e18a7f0b6b0f2c41041fb903a20bc0fd880e8b570d642748cd10b563ae429b80fd1e32357c0c88d490152048c26645b1905e198c40745ab89d2064e2a886b706b2029c0c9805d1e11064e0dc828717b62d5402a8a7f029a1eda09bc10f026e064c3ee45a584d60b4209bc0a9026d106e34b854f08e635cc0dc86550a3a173c3378d190272106c40f4599811a14722c9c39f1fe904de0578136824704b4091458f8322128e05484a28b1b016c7d2458b8c121ec20afc08902be01540cd41338a9e0dcc654819d02663aea091c1230025162622f88268b0f048c076816e8a2b051459841bf83921a4a03ecf490a2601f47ee81be894702bc0094043823e03b4021449d8686061a247c46b1bad121627a816488f714842ac8cdd0ec50cde27b811c844f089c116833688ef023c0f0413f88da354206ac13f0e2203543c541f78a6207da227c359052d10fe0a68b54885f159c5d540b38c1602cc7a442b186ca0ac2213cebb1b2910861b080e28807342c33643fd97b618f45e240a78a6e029a199c4e30a420cca0e7c26b039d072e75081cb00c637c214bc53114be0dfc01981ab86e2039404b878c81d70d4c0d5826b052d026e2a6836d06a21acc04d80eb04550fee296846b1e1d069e17981a687f30c3c166437b8e5a1d743c8837b0b9a1a242f942df85be1a6a1f8c0a11a950fbe30c8e90857f0db42a782bf0b5506862a7813703410ee619c8ffe871f02ac05880128717063418f8ec4828311a40a043838a9e11cc29b817b033632a40de8137065a369a155c53708e60aaa199c6490aad0b2e2758f6a8513123414442b388e614dc159865b1baa042478d843f09390b162a785ab06da335460582bf83a20672159c53d08e6196c08482ab89d21262079c47b026603cc6f64291896612e40ce428f86e63aec0cc428b8a4218443ac428989262eaa07ac0f51b2509e61a7836d059509de235856e84830abc3c04233882e160a115c52f0d6615b210fc52d08d615aa080c10100260e8424b421d87660ed42bb80070745086e1d1844083ff13242e7829e83ef0d6436480a906fe02bc16b41f58062016c04440798ae601e208ec395023a193c79f8ff70be2))))) (q (q (q (ReplayFast.packedGroup 6 0x135403b88288c8f0d5c323851f0cb63e142c587b28c93000c75883610c86000c414854105021f2a19dcfef05021d5c19d87bc8c871354414434184be214219fccd1105e0d8419f834109d10cfe417833f1fde0d841be85cb0e5e1cc43278ca50e9a3c7c41486431fde191e3db8543003d0d062a0833f1fde0d02321c279020611cc2758da1104d18fe449805f107513ee2a8886909f62f6a1a0c4d50ead0a06291877e84d309a41a0872f0c7e1c74140464189d63bd231fc6950e5a1cbc3928ca50d3d077e0ef8b0484671124689839f046517e609b85f88c630c846fd46298642037230dc61b0c5207740f38a968c5330940ed8ac8826f18a409b85c28c530f4c1ef83e115591886102830e8c3b2f4c53b81531655186e6238aa103be305a308cb29164205345294609957a2fdc1e68ab28bf33fb455d45ed80760e8a2f5cac51912077c611449f80ca04ea0dcc573093e13ac2e781b888630c84218427184e203c473d453d85ce17aa01cc35d0a7a3a4c01c4445888a346a1f7c26b1d3503fe1f7842a81df03bc07f80128bd70bc445d42139d2e152c34b825d0a5e084a115c5f50ec62fe43cc4213842608aa2eec52b0931091e1a58246847f346c06086f9047d1766135829c8ba316cc57245cd8032330c5eb867f17c1170e62c8c7707b62af2152c30f054a0c3206ccfc50b0a03622dfc84705d6354a2d9c7a1014a1e9a002c0d3000916c62d184ff1fe516ae3328788803f138c00f45a386ce1994255458b8442209a222cca308891606164827102750b3e2a082ce85cb0d8417242b18232199415841a584d6042478d86e905f2069222fcc1103be30ea056c45f0159155665286ed1e71100e10a85d10805145610a82a4856b0cec19c88d68443088428f81a71052150426b801f803e155a110c81d04c2069c15a851f044220a426b85410a3e155c3af8ca50dde09e2110c80f0ff2069c41484d70a82155c145875f105e1c4c29e86b119aa3a8c13180a10be208843f844fd91260a2c44142b5834e1f2c41482b50ebe1bb429382610ff111be08c811711490cd61b48334829f0cf4291854506c6053c2ab869b0b162a1a0dbc5eb0ebd069e3db8589034e06dc12e881c854b0dbc69d415580be227a0a7c33d02aa160476b86eb029e0a920aacc9f067a16040aa8ed6883711bc44542e9861e2e9442382e91aa50ff626f85548447149c0528222836f06dc41342c58a4622420dbc45f036d0a4e2718832836f06dc4014279905e1d8c3fc41b7836e106c16283fd0526153c13c42938a8614543ae8ca11a360a4a162c4d30836000c16284fd0a9e09e40db44fd89fa1d7c652875d1942346c45a87631141106e001841a8b2b137c271883e8b1f221c29388d8858b16240db858f0b2a3a3c16280cf085218d458c45958b1e000c05d859315c9106e3e587f9083617622c9c7cb014a1fe22c7c6b1036d162e0a3887e85bf00ec16f41a586ae06922c0c5230ed5145628f8676835f0dac0d740e586e20392282c3950fc5061e19c818681f70d8c07d44e9800620a20fac3ed03e908fe19d823e832b0d8c0ca405f8a42017a268c4e305e60d8c258c5210961131e17980c1090d12c619f869a89370cfc19e888e80bf0cfc02f44718a460cf434d41b78b1206da231c83b0a4e215a0dbc471036e118a238c8e5036f06dc0d38470836f06dc28f88fa836f126c0db8eaf0ab21d74251cca11a35126e0db88ac88e311c423cc51f10e111c643381b7108a03047dd402186c20082056c369015911be29388da804317d40104463834e216222cc3610ded06de76681b6888b0cec3c941b78006162440e88e30a8606dc28f8826836f34542ac833b0ece24fc3d34039836e00e401a85a28853200c06087dc8007098400144138826200a20dc4e30f6d104e68d87dc87e30b6c16e8086876314cc1cf8496875b2b045b78145167d0d6e28a8b6a862b19e4642430b8a0e1652177c47305ba0b6c04442df8f2a124c35642dd806200b424b42db80ae016c73c429389c6211211cc479047109be67d8e5b059908e633482728433240c10c81dd1ec508665c081d51721084e7c7836d0a9e05f40ce8f45013a12c20c8c5210a3e21ba0c3c3450686222209bc3e507b22aa2080c4e310cd000e001881c81cf0c545f240ad81820642048c0c11db901de29a83b080d3101c018840e8007096400140478a121caa001c0691fde000c26980770006134c034804680ef3f8c2ab825f0ece1fc43658f50803f24fc3b34003815a000c00f860b030e2f6c0488254809b040c7ca401f800602b42a880e7003d011e76688e30425007e20f827504322f6c7e78f2b072a04047ca400380d23fbc05682750942011c0a1818717b608e42398103165e097c7aa88e31d561fc45cb8255077a04dc5e185f90b7e2e2402980cf0e821d1c58186e10dae000c1788ba51a96007c026807716aa057453f425589be208211cc18717b6011c0348fef015a00642398103017a3584137823903f613340b683ed1d6d08e67f1810f025e08e4471825484df033c581855108de1f5c2308bce84ab0aac1c3833f0d06065211cc55905ba1d9c3ed8d0f0fa1039e7e586b6808f061c0738ecd019e1f74023880281cf097c1868ba505de039c6924187815a3f2c0c342139fde1f2c409833d0a860b7a108c5cf0b86103a0d6c65d0b25) (q (ReplayFast.packedGroup 6 0x684668858b0159042e08081a5021504060ac801519a20402085c159034e00547f3858b0216155c3af86ed08c621c2056c0ad10ea219c41d8363000905660ac87b683430684290887483430bdc135834d0a8a155c3af8ca510ea215c7f58e770c9e351c41d4159834215140dd84d102b220720ddccd1037606841b1814f0a8a3d4c31f41bb82b23d4c47e41a182b206840dd85430aa906ee00a87d4834300547a988b48333210442187631079014e02988728203162c08581a71fce155c2c5875d0ebe32843768199020221c4723858e8203069c0808649106d066642088310a4e20f20c2c3ff061505466978fb08217148c28f883481ef384c245829a81b33f1406c8585099e12da079cc7d16de129463740d1879631c2053c33b0375005607984a102fa09d402480a709f626b466880150b16014c65b80bb0ba21eca029c4a10ae6219400c4015894203dc150833f04b60e545d9846904b2107c66883bd06e608ec08580c70492094475d8185172e2fac00a85b9071a1cd406881c500a6011428c8bc282170e545d98bcf083e32a458185110616347431782371f162f945c38a7f03ca0ae207bc46904b2334425083730ae60064432825d04b60c345d28199018a05445aa80f7028e3aec0858b2e82a3002c6558dc1165e054453f419999520664288800b1e4e02d468e40a784ea01240d0858b04b218f40538cd101761ecc2d98ade835f016404341a184ea01242a8825d1ea61ada0c2c469072a3b2c7c58c151bcd05fe5b78c41028e2cfa0acc27504ba0122079c2750092097407941558dbe0712079c7b71052138c13a8049034e03cc0aa81330a66042c1d08ceb0c9e05620bcc5910bca0e4c2fb4159905e14840ac879b0e9a150c2ab4159995a17cc44541559ea6069a082c4731f3903ce1b980f3020a3aec6ca81a0822f3d2c0c44109868e088a024c0490f6d02b629085231071018e723811b19421d747348f1f09fe154c2d1405f89aa148400240498042017c401817709ae0d3425080ad06d2045c19a84ff09561984084836b04d60bdc024879d0c1a2324031813b02fe0a5403f822703d23e1a084c0ad19a20cd429185b1110d02b613080ad05ee09ac2c581fd069a128408481ad059e0a4c45a410985ee09ac1a6817b1e3604246a38f910156301403f81e9035e183410b857d1b0902b6250813d114a04641718b55070a2d1202fc8030042017c0568177108a055443a84d502b23d4c23c41598a82155c3b386cb08b23d441a0885682ab135425640ad90ce017e010880302ee0d94056836100be0cd4789852119421cb422c87170d76334412f817880bf0d9405683610a8233440d682cf0ece1b2c38b815500be097c44d415586ca02b422c83610a820552056c7d5066a334418c404981be0da42a084a1066a045c27f815909560b4c3308e391fbe3442010c829004206144018177015a0122189cec10a4d012637780030092107c72c81a6830b0c4c401818502ee209c1b48dad009a1f2c291842904aa3b72189c185004205dc40181a703fa20bc29083131f9e3e5418d81090f950c4e1b4862485271d7c73b887c830b05dc3ee4021804220a2080c58b10d9012645a88a1089a21f2010c02110060124056c51f015901260108293020201240c284e90936200c1b4854509461cb422c837b11c10a4e08081a7009223ec03b823f80061f0c40d844d0fe500161a585451dba2a1c2ab8cdf0009012678a81a6804305dc4018101009208fc14984e900422282149c10102ee22c211fc8b5030b01dc0d34101820220a20bcc855029e2202080c101030a200c7a984e9047e36b40bc810309d63d5211fccd1098e11cc29983130526346a0bcc1790b2a134c23985330206013424c864f0182346c7dd86f519421184652872d1eb6116446e417982f214042908523110a08fc440459597e23552149c4d30dea328439684590526053c1238854898f15142908523098e20e2189c0c1062504060c2880302ee15447a986b7020213ac02680cf0612030458e410190063344080831901230da40484185900605dc4598473115a3d4c0c2810309d601346d0864f1e2a13a40d6836117e2150c2e58d1508c222ba0d6c5210a4621ea0c2c53308e622b47a98cd1030a134c2ca81ad08d23cac1ca86571d7a07c20c2c361030a150c140418590f6150c379404982ee22b2002c049000a06122d8c11709c616c2312c4291db91556290801e8a330fd453f41f18bfa07c2256c5210ff905de0bb880286b715fc7d0417782ee203a19dc35b02a2052c59142bf9f1e3fe20e7cf691be106ee5328aa5028e295a0bbc1770676207413181ba8397199440941bb86da180c41483030fe2073c0e588130ae60b840dd862482ef05dc15f43fd83fa162a1b2cf530b150afe66887ca831f14ec6f982bf031d0c062a1846107f90a8e28c8f3480eb3294376834b054632d435180a101be17c403a417786760a647a981770533162c3db41778f6e20bc40e85430696148c27185570eba1d7c3aa86ed194a0a8c65a86a30d42028406f85f10c9e3d247cd82991042204c1b2817709d20e9c2564177869a0d2c34a81770ff2083436082671cee15541808e128ca3097c46344e189c2155a324c52710a5191e480866511e50cfe09880f68677200c407833f0c8e19243238eb106c219442a1833a8ca3) (ReplayFast.packedGroup 6 0x203a0bcc1a5100500a60148178834b0da42a281a500920a643db880f03fa0bb4378881d056a10a47db41a5807e069472c84e91f96209c40e880f0a3e02fa0d6c28b101d064e0c987aa834f33dc01f41a58de200fa03ac26700e9000e0d38003007d068e14584e8834313a401f40df800620a43d487db10021f241b48f3d05da037c26e4199836e179a0cbc1370f55064e3e9880d0a420cd20c7c261007d05ae2fe84690895056602b813a827304a441d4137851621d205fc33906c202fa094c3430a4602fa093c3611f5632cc754412582860ff2090c4d3026d047603f822682030d3c0c7401582860052024c2750091008613a8020813f107c110404d8286162a021c537032500fe3fc809f008600fc2a2804c807f0404021803f0a6a1ac475185f11cba209a021c101008600fc0fe84f708d20474417411f89ee3c8c7c984750cbd04361458828820300fc72c87ca8087208404f8125000a010c2a28523101e137c3628cbe80870484417809f0a8a0494291803f008600141a886b103fa14d4354864f09be040408685570fd2047c3b04125824a148404f8545007e396400281270ebe32943ac8882824f0ddc2ac4125824200fc72c87c9007e001472c87bf0f76068c1a886b10d4d0486131803e823f1b1c08dc2eb1f7904363e9880b0203151428f8312807f207404f85450202147c01f8005101e0acc398874d0b121562085c12f195d040601f8826817f150426a876c810723ac04188f6807f207404f803f000a03f40808f95017e041612a864d1041040604f8829007e001405f8e6908c2050441040bf8ece1b2c1b18fab101d01f60908270807f010c03e87cb007e15142c480bf0ff100fe2a185230f9e0e1c01f407d903a1f2c04f8005101e01f4331882e80fb0d8c2a2833d0a46181c03e82550ed9027e02187dc807f00fc2ac40918a463c7a041c2d50331010e02187f910520e2c3e580830b12150c05f4083808620a427584730a9e04a42648d750b9e0e2c301881d000a203c1738083027219a40ff85fd00f9020e2a1860307161f2c2a781291aea207440981b906be3cac12a84708087010c0418eb501423a343fc882704f220bc3cc85f50e960242021c0831d1a010c0a081770a8220bc410852108c21d42041c09f0106162204fc7f90a82027c04180bf8a461c24413409f813e020c05d8005112213f42c985350d622b9c31a8ea2813f001444186591115020e3fc8fef000a027c0fe85330a82203c41787510106116c40981270e660bf4287851108c2208427b8d1d02e602fc0e7409f800a027a03ec4f700f9027e7f787cb101e027c077c28b105d027e40e854101de135478f8813013e1d7c093873310061bb4138828f0a223fa41d080a11c9902fe0b982dd017d03c62e78da481df148c78f87670d960ee440e40ed8106224a05fc28f01e205ba04fc3610501010e07c8043023e109c092404386e60a3c0ce80ed0086143c31440918c02209a041c4d505b216aa03bc51f0589001613a800502ee1f7413a80050042135400a8f151fde0014048880280eb146c151400584b60012026c82f104e162423d403f8ebe1bb41364005802a046c002869706ae00fc03b80ac807f09ac17d8082800b334400a8103007e0014026882904ba0c2411f8f95102d013626a800599a200fc085804d04ba3fbc2a285570ebe32943768275002a050c3e1881b020232b4002864f06ce01d417d8810809b00547f787db0f721f3c3ea844d06061f64026875f1fc6155a026cca500ea193c026408381de3e22026ccad1fd621da01fccd106ea046c00a8551021a134c0ac8643044a040c2398083020a14cc02683b11802022c096805b00b205bc3a286b70fe237d401f408386c615147f784d317e240041be84df0e5a1cbc6508ca5032e02fc04187c90f7a1d8c3e340838dda02ec2398fef1f8e1fd404182ab042a027c285824682b30434269837502160054321810308e63d5444a81a0821b2fc47f78d5502161f3417883110e623f8c086411b802a046c03b8cd102d6134c08d801502b20c0c16981a50a8a040c0b6810f035a08fc184804d102d06b65f88194834b05ac08d801502b20c0c08584df034a22ac44e8879114e113402688a8834b05ac2698015021605641698103023611cc0d0c3110e5e1bb465287db0be6193c6d08e1c82d7046c00a815906061544165411b823602f43198dd4823700540ac830305f60b4c0858643105215040b58cd10342046c18c85570eba32847238810823715045f88363032a12c4238811b110906860d685570ece1b2c7a887d48333046c0ca4191806e39fa0b5c6bb10523f9c2ab875d0ece32843658311117a391c44b4159802a05643b440ef84d63ddc0b580ee82b300540ac84eb0159056612e8015075205620b5c1810a29056600a83ef04d60dbc269810b0aa21adc53f8ba5020613ac27b80f702d63f9c74e8bb3021e2f0c1e2888d0aae1d74650815903b6079c5cb8be503923e5c2f140f7891203da0acc8990aba230a085c373002a042c1358127116e0bec7bb8c7b03923b143998ec90a1e0314077816b01ba0a3c0178d850535042e1b980151d8a02b605688288203106c40b40ad8ae6072c00c4015802a09d412c8048802b056400a858b09aa069c439401582b2069c00a8fe70b1609d4080810b0322155c3af8ca50332))) (q (ReplayFast.packedGroup 6 0x8e011801481fb212c07e81791859063e1b9818d8f1a0052070c0e105ea0bc4170886281c30384424407380e62082068c40f01a220820c3c0651c0d03b620580ed1041036606c882082f30f8c1e58c3082ef1394410416f88a62ef2084ccbd062e0422075c2f901d5055e0b78c9902ae32720b7c16f0cf21a14648416f993619ec64541578cfe323a077c0ef0f6d026e109809a82a7400c1d1414f810e023c02d8406825714c43c5837f153201540cf41278d6a008204ec09d08fd0496237886481a3049409380d102562ad20a4c57b202105061ad8d848273086c220803b194d04de0e98476826b2dd45678145168504b60968a4f1616075c584412d825a292c0ec8a48825b07940ef412b824e0f24561412996fa307c7d68a90824f049406883df078e2ada068c3e307c20342092c60917ee0f941e78c6c82472f5453c814d16a104862848e18823f0bd469140e185e6038208dc5a507f104361a985d8820b0a74135830c8203117c54e40fd87963d32064c0c9186903b60768671096a1cda07dcb4f14ee051459540f982ae2d2a077c61101de05140a98b4a81df29cc0a48a5881db19c407683d7077e2ada076caad0796314a071c50b1bed037e2858de2817f07ec75640b38206190200fc01f189902a601b8df8813f0f2c1eb8c371a7e30aa048c54b0d6a14b413b40838a0a14446ad407d855a0052001c3d70006119203dc07b00fa020c0ec8b67094a30c2042c06500ae102a041cc0f094a2d7203ecc4303b2304a03dcbff16b22ff203bc0c5026901d60a28b2e80c729fc21f8bda804b14c4658802480bf13b42a581c0808715343c68ed304fd00fe15488c1003100a6178872f1a55009e00288291d8e00a47624025804e001441485310049009e00288291d1a009c01f804302ba05a40b185371abe11cc0c68eb51d720b7419085a91a920e8c75381eb0999010e01f8005105203f46af8eb509d63ae40c880f902da37a40558122807f009c7468cf7000a20a407e8eb51d720e6c021811f014200fc1f68744807f13c40b6812f060e096c001882b007e1ffa026c0990171009e002882900be009c29b80fd08e63ad427582dd0152161c0b7812d071d009e02f8085004e01345d2405f800a20a427580fd02e9013674686b6809317e409080490b860f5c62f404987c63f32013c0030a7a23a417588c4800b3344002880e804313e403d40059cb2001400a881d0042009c32982e719ee008c07d88a500922282013c0151d1a13d401388b4804320742508015000a15cc746804d0a8e0b9c19c84a10c2600640ca8525021e129c254864701fa13d40b68bb7028236da002c81d002a3a34735800500421f743098525104d008627a80fd0a62087c010850f19e5013619c8547010501261a283790bfe140c134403f80062064411822b0fed00e66e7819d00530c7c79640219d6a063407e807d071e04ac0b680590c61007e00188f4802b000c41640059d1a20ba001c015000609640024015901e005427180150f6e13540d040158052007c00a80490042005601f800304ae00540d08f170ece1b2c14588fd077223da00ac1a1002a03b4443401f8052007c01c8049905e0e043db4039803e00a4010c0151126005401c883a803f063c0148021003e0122010c015030e224c445852100423b340864029803e0134014805f003e207429187b701c6204a02fc029003e0124026c1250f6d012640e804910523b343db814f0fb901263d487b6805300543e540219aaa21f200ac021005200544074029804200a401cc543066500a64178021002a000c026825900720d747c286070d3a050c04f85390caa185c2718c0b091a0a245bf8bd300522f5200fc00304b200fa001c803003e05dc024800300be148402685430f961ea438d88290dda0c6c3af84e11041017e00f81770092000c026805f0202043202fc049003e05dc093881c809301240018125105d0126001801f02ee017c7f7804880bf000c026801f02ee20bc40e82e50e621d3402f88291d9e041202fc01f02ee000c17287310e9a1cb4390872f06c20d7402682cf1e22140428184610c0e2084059851305621fe44098fa906e201d2024c7cb08422072001c05f0092000c010883b003e05dc290869d04ea04dc09488730f360c6c3a6809080bf007c0bb8049034600fa001c00300930084024805f10ea018c433836100ed0246180886a80ef219c41d8523003e05dc09c8fab10e61cc476785430e9a3f3c2ab40638042012402f81fd10e9017e01f805f09d2007c0bb8fef017d017e01f8261007e13a400f8177111623f4291860f198a193c04884d50ebe1d8437686c7093a02847a488f902361942024c021003e05dc03b87b7007e13a405f87b7007e2074316882e8007007c0bb8003021900860d387b6803f1f740108049003e037a010c8030042007c1b4803f09d2050c41787cb0516017a010c803003e018c01084e901dd04a643a8ea910c103be01f80df905e1edc0cc880e80c7018c01f8005003e03bc0c9406380c63964024801f0326065c026828b01bd018e00f86f105320d64417881d035a1854031864f1ce2204a00fc80302f20694094801f03fa000c414401f8a8a00fc7f7881d003e1eda094c179034a001401f829903fa04a20d2c17909d218b47e5812986d204a2048c091111504a63e5881d0252) (q (ReplayFast.packedGroup 6 0x56c04b40ab80c233d203ec06b0136052c07c402980ba18f4014405d9cc60052014c0291d020052014c4eb025e0174266807d01a219ac01484731cf2141c24a859f0216178a052c1d9036e0644553407d825e084c00a405d825e017413782ff010101760978cfb00ba0b3417e863103f602fc0b6823b00521adc7c282de80bb00040148239025e19ac26084bd076e003400386390092015c0b6805d087a0914119405d87460884248405780ae017450681a1123901760ec81171249015e1348920805300542a580290c7a1212014c12f00520bfc04084eb02da124c106404384a2058a014c12f09d600a467d84cd1cf219a433585070a22015c68c80430bf60c8c2f78de102e500a60978431059a19a433584eb005239e4283804300af13ac33480b31a92167410d40438bf6339a014c12f09d609bc0b9402586ea005401287cb0a52184c407835305f609ac0758e7700521fc201cc7df014a1eea013c52b09e6122c23e84891e41002e00a80270de201f429d800b06fe1d6c52f80ab05ae0992005c0270a9a0c7c0cf8f6f007202c40d5800a8073009c23580271bd20c7c021827f03e5009e01c801519ee14c4013403999a2017403e80150a62015c01c8009015e00d4797819f061e01f413282490baa1fc201cc01500ae017403e81ab060a03147be80390cea0e0c06a40c5802a1fc40fb822f02b9017600a86c90072153429881bd00ba01f413280c501e900e6298854d0071010e241804284ff18cc224405784fe015c2ba8e090f1509fe2a68dcf033a015418f8f6c82c7058c62e427b84f6315c55481c9189d09ee13d81ff035a31aa13dcab3034a2aea13cc4b3076508a61148e6684ef29b42da8ba684eb11542288af684e317b4248826d8aee088400683b6820b041418742699412066450c426784ce2a9462085b5033230dc69f8c4884cf2a9461581df188109861798f571fc109763398cef0591095e7338ddf14b6333212ac6390ae1094612881a30b6a2ac2128cab903be3152123cc7f03be2b2211fc1db03d62afa00bcd37002d08ee31c80488457089c5628aaf03d22b22113c22718c20684631422783d607fc64442238c720342110c579073e107207fc0ff14e1085e53981bb14dd083e645819918f9050653a814114e508365d98bdb03fe29fa0fecbb3179e068c5e141ef97662f940ed8bce83cb2e6c5cc81a71741058e56081ad18dd033622884531621032e2368014812f3e9c7bc400b812e033400580ca828307a4536412580320e44341868117a10016002882881ff2f1c0f58ba881db192c33640e3806e03b2064c54b14d1028609280188127024c0508c2f09523112050c4a50191026e5358b9f029a2d12048c25d01360244401409b83de005412e82630fe220bc6a6809b03fa18bc31a80cf0852209c08381e7162d02460f7826101c61fe4050882701fe005412e83fb0852033c13187f10c7607bc35a80910ae220a47e98083149a01cc0bc40e383de005435a826104ba098c3fc87f10142209c1fd846b019e10a407180ff01da384c04888290106293458a81e5160d03fe00a846b0d6a098c346808e81c7005429680e3011e39d46db40e39c5a1fc400a812d01c605a2050c20d0692005429281e7082a17d40a087cb151e028407f41418bea14940b186190281053e0a7804883df005423686b503dd05a67098e01046e33a20b1c3471d3d05762ea8e611ab1050605285f5085504fe2958014810300540b481630102083c09f854b043e088209fc081041e00c4045805b002a05740b48163105200fc111821f08d6143c0a0813e841f058c0b48015010214ac702850f024211cc2b68db70c6e086a09fc8291b6e15cc01f4081827e05a400a846d02420084357808102ba058c1f68217105200fc2b9852b05f6083c2ee413f82c605a400a846d024204fc2838496844b0b6c70a421b84362ee45e881a5175905062b882fb0d5e05046d0422382920e8a110c03102a5086e10d81bb03d22e9a10dcbb7034e2eaa10bc54b1c2a0fb409084c8842b14ac15342138a96048413d80be80df01bc41041ff87b620820f5c3dd104107a61ec882080e301c441041e788ba20820efc3d71041076e1ea882080db01b441041d987c220820ebc4db1041074626c8820839f0f4441041c9879e20820ddc3cd104106e61e48820836f0f1c41041ad878a20820d3c3c3104106961e0882083470efc41041a187ca20820ccc3e31041045e1ef8820820f176c41040bf89de02fa021c107008500761aa81168007007400141979b6e3f4c02441938b3e17b20c8c3d3104100fe01f85ba82f313d43db4133897e130c21e40678ba6019c2a583ba81fb049452e40ef80ae3d7c3c7813a81cf05b4077404980921044410407f80fe341c2168a6881b720840738bb281070e9c410401f839620a2005c09f0106110c00f882108d2002c019cd410029002e0198083086a110c305801f10420dcc00a84f91952067406d800b03a21432019c01f104204cc0198f94813f153400a4083803e20840418014804713b400a400b9e4e002c05a401f818e008c00f80150a9e0dcc29682910ad5008e12d825d00460c3407083bd011e027c063c46b0029007e12d825d00460c340708573018e11ac31e801e818f097412d8023077a023c0c780c7076a0384186809f81fa18e4552809f1881) (ReplayFast.packedGroup 6 0x8e4119808f063e0114036c071032a01b42da8ace80e3320c63781cf1581011606282330f06357452d85a48073012c062848b091208e41198d07008a0c3c1868105017a04341aa87b700a202ec0478827007200ac5678ac10f0601b60dc8194807300e4522405180e61fbc41387f9089a1eea022c2390466023c022404b818a122c24482390466023c2cf85e31bea171c0258d071bf20144022c0270089014609f830d020a18c4464809f03e5012e119859f0bc617046fa85c7018a122c2448239074218bc0258621061a013c08288a3065e0434318826504a601dc0a8404f827e386c15881f2809708cc11c84890916023c025804f04ce08b470b8e8701c1013e047829b0089012e1198239011e03dc022c5bf04cd00f613b81a303be29ba00bc017007a29dc2da8bc8802f005c5dd403d802e29dc31d8bbb039e2f7200bc017071200f4115804502ba2b540f5815d192d011601e8017047e091a01ec63900ba3f4a00bc08d002e01fc0368cfb175e030c6128045009e074c038804b0c3600f40288e1b05222d0457583b314b601046ef8e670b5e2dcc58f81bb17ce0abc06980951c19013e0648d5d17ce33ec612902116e6013c38686d509163b0c5a040c999f6309407c899b1912076463f842d01f62f9c0648a5b1052129c5b940c993361284134851d097e2dcc157804f0e161b9c6c5867b1682124c64a40c3975e023400b807f13363f4c064842d0511023600b807f13362ebc10e826904e2054c0048007076e02342bb8481027101fe51389ef0b3e0c72037c7050b2d01b600b8aaf1592167c2e2806d1e0e0e8a036c0f90b8a24a44cd8fd3053e09a452880c5019210b455f81630c3e115456840179336175c00b8aaf125201b45628117157e01bc569849314aa051407c842d01f633ec5f38a9701861284134807f0a3a012c25f824114c505162d483a30012001c10e808d057103ee07c842d0451030e4148a5b094e298a037c06d0d0a2b12036c48903fe2b4a00bc1990392005c036806f043a266c0d3848b167a05148108b6c80df005c25c848b01f501b60e481a1002e01b4037819918f2030c1348a1d1336089c138861c844f06840cc80c718f1030e3c18c230b6e296c10e80411bbe2dc421d8b1b191a2ba411e80950185005e0cc81a10bae05e463c82270f0617ac3c18c2314b6399c10e804116e22f9c21d8b1b009e005c5744227834206640bc8c79143a266c134813f08e61474216826d07460024003808c83ff357450241a7885a069a0e4c1990bae089c62d815d18cd07161d2808f040e2cec0e280311ff2114c57641c5838a06e40ed8b32838b2cdc0d18b34836f045c0ec8acc832b31d40cc8ab882ab2f440dc8bc4822b0cf40ca4113861e1694186405780ae37e406841118222044c55c81b71581044e0ec81c918dd044663e8ac70b6a31ca061c0c30222044c0aa40c38d861af438686dd038a045406141a7827e08ec23e81ac828305040ff81eb03422eaa09ac13518ea31540f58ab8826b04d40d381cf156106b6211851c826b2b3c0d68c6481eb01ac1d68199026902de05b83b4813b364c04e80f4859305f4145819d00c201041b98dbf095d07fe0ff8140858b232407342a3856a034210bc14103fe06840f582a283ff2f440ff8bac842b085c0d081cf176d02be0c88d970149015e02b80af1a01015e10e800108e609a409f80570a3a09b41d185ed000e08520f3c1e7104d0ace134813f05dd09ee0eb808318d506460c882b283d303e422484470c5614440b140a584f6029413d81e91556068c55a42b5851208740cb40eb81d60ad2112c13f0379088631c863b03ed07a613d85b503be31420ddcc25163e08f46494097837609a4110813f051211cc16d82dd055a025c04541bb84d208841128288834b00c402d8e48813302d405d8099152906460c88117037506460d281b70322314a0d2cc59034a31b20ddc2b3037607a46274215827e085402b80090b31060607c8181198d0ae61348480856b2eac5db81a317890ace1598c5718a206e462f42b3856631ac0d38c768567068c0ed8c70802b1a9400a425584aa0052013c027002905a60b48014824f049c00a42b1891e005210ac21500290ab670280148193032400a42ab889e0052033c067002905e60bc801480bf017c00a40ef81de0052154cce90029054e0a98014827304e400a412b82560052153ce890029070e0e180148243048400a40df81be0052010c021002907b60f68014854710bc00a421f843e005214bc2970029039607280148383070400a401b8036005214cc4cb00290a4e38c801482c3058400a416582ca0052148cca700290a3e3cb80148517373c00a42899aca00520cfc19f00290a066a7801484ff354400a426f99da0052134c54b002909162b080148477157c00a423989ea0052119c4f300290886277801484271abc00a420d8d6a00520fdc467002907de2b8801483e715bc00a41bd8ada00520d5c56b0029058e2b4801482bb159c00a415b8aca00520a5c563002904be2988014821714bc00a40f98a5a0052075c0eb176a06945d440eb836e06445d340d9976a045c5dc40d5836e06ec5e340c589ce005205fc05b1c0d024e414813d0ae6024a059c1cb08de2da204dc40d01b101f603e809a816301ec0f181d516c102be0038df881372964219809a812f)))) (q (q (ReplayFast.packedGroup 6 0x7c2017c02907d617140fd80f903e20fcc1f581fb0b360c2c0e04013804633bc262400383a6000c70d800300520fa40fd829903a63bda001c1d30052012c001802f03a615dc1d583af002608dc137851103f6034a009c9e903f603e4140830b152a011c01a81ab1e0210640da81b30472004c14281a901ba0aec027830c805f00a40e980f903f6012c001802f0b06169c140830b0356008c1dd8235007a3a541468d431fb900be07c802e809707ec07c85c507d616842c1802f882e156c11b82a8800700a40e9800300b60fb4017818b012e0eec2bb803d0365000e001802903f6074c02483970732384437e82988007024401481fb03a608e41fa83e9004633bc01e882900960a0430d802b1c22002c2bb81490776021416680e102020134001801f1851013607e8aa2809700a40fd81d307d200f40b48511046e034a015c1fb00560a0201ec231045e0a02015c035013100a60e980810052000400a8196805300a401e808103a62a4c0264029807a33ec0e980ff020608e46ae90210056012c09b830d022600a41b880cf025a1e8c0838073002a04a422a80f7159500ae081803d01fe08e41348cfb01f2074c025813701f633ec0ae802a820700f407f81d30096020401e80ff009209a407c8217037900a6014836f022503fe0e98001000a1edc6db8cfb02ee2a1201ec63b1fa609a407c803c8103074c69f808081f70e140f940f78c4e00aa040c01503a6020407b85ad1c22000414c40f799f6074c0d284c4810303ac0e981a519f63bdc09485f11dd22a1408b81d9124e03dc07d8e67010220a207dc633052503de0998a5a81d7074c00040e9897204f2052c4090149039609f800102c5032e07c81aa818f006425d8bda817700540fb406b98e601460dc8c8a804f064c0c44015818e032c028882700d603940ae80270c7618d400b813509120054000825f0175009e072815b0846009c04f80cb20420b22072c027013e18f411240d9825600b44668ff90515014606580050c76024431e80d9011e35ec0fc825b057e0144013809f04490146013809f000a032c028819b031a067c81088cd06520dc414a80e903c9036631e8a7e804f009c07580d8804f009c07280cb0c760502075c25b000101761488d4902c1009e00280cb018e03943db80eb004e000407b863d00b903de414821d03ae08545e84027818e032c0028637032637e4013805d058903ae12d80d881cb036400280cb04b6023a06cc7dd000a1edc048881d01b21fe440182f30889036614780050f6e104c4178ca10399035606282b28193115458640b788a2115c58740ad81821f82046c06707760194168403b8a521494448402581e23e0c0684021819602b2002c08d016e209c0108095000a1f2c226825f0ff10086010882f019202dc413803b019602543f880250fba02b604f827e804b00143e580ad06c61a6401287f8819300ec093881c816f023401d8095000a032c19b87ca811b20bc010c03b0426008201dc239007618ec04a803b011a031c10e8db70281023610d803b018e02540468031074616a40a485cc811b025441481d101060854638408183b206dc08b84a714c100ee01d823903ee0234111808104120322046c23903ee02dc04682b4807708e401d80d501b202543c18fd31b6e296c12f820b02e2040c69a40d98472032411c825481ab00ec04a8239032e064410380a4807708e404a803b032e03ac01dc03b03ce035411c80c901ca00c406c40e5847202dc06a80d1022218ac14c40d5847202547338d3f024900ee04a8239024200ec06a80e5055903ae11c80ea81cb3a9402d80ea81ab0294024817300ca1dc201dc23901aa124c01d8c3901b308e406f81f7016e37e43158d1281ab05d40188f4281a703e4224863303e502de11c80b70442032606480d502a9032606c8bb681870c2c0d540bd84aa0342054c0a50152034205bc095000a02dc7ee83b4816f025400280b70c16087c1858e671fa636dc52d816d0926173205dc7f90bea20ba04ac05d0c7a0a22046c6330531022e2b985c90cda192c163407f825e07b203bcab103323192038c2830172364a028c03102bd013e1b6813c809b031402481fb018a0502025c473018a04fc13482dd05b6022a022c00103ed00e6134802302c500de13587831d3a3dc2000c239046600e411980c50472023c000804514da08ec01b4045847208cc047800114da011453a81db009603fa022c2390466023c0228a710097057453f4045827e116c01ec63903e500de538803d03b63f4c53a4001847208cc062847d004e09144148001041a084c01b83a103021edc05680e5103a20bc13e87dc807300e43db4037846608e43db8037007301cc3f84037847208cc047890f08fa122c01382450466000401b80390466009c4138239011e18cc00b8045084a290a01bc13f02f6364c141851d006e013201cc0370071011611c8233011e009c0ae8a70807311f409f851d0a2e37ba013c0910916122411c8233011e03144148039008a012c3db8d07004e0c3c1868cd1021a014410e808314dd012e01c8423047626ac21b402784721edc01382e8808b08ec23e8489027e10e400a86a907ee0c9400485e9035900e611c823300720c3c2df808f04cd00e611c8233011e00e418680e104cd00e601c804b091612241358045053a384c305804e808b) (q (ReplayFast.packedGroup 6 0x23c0978001001d002e023812f1fb2002a007c007002a0a8c02b80a5032e09a431c816280170014004808f008e005400082a31a0202bc054802680130024002800f061e0d5401a8259008e04bc7ec4009800a003c186830f04d60d5401a82590012011c005812f00fe0eec67881bf0096127a007c009001604bc00781ed003b00d41b7800519de00740a881870146097200eccef006a0dbc002811b18f6173c076400f801200143db800b01c2003c0118f0b01d202cc414400f8012338c00e800f001604bc01a8015000a3e3402d8f6d0646094c3138039017d00760048005063e003c02d8f6c801f00143db800b00fe010a004c07f007a00c40078055001600d400a800504b2013c004830f0b7e00b4311824b003a052404581b11192021c028401d8b02046a004c03504b200f40188047001604bc00a800506aa3db4004801d0276012e61f8f98803b09ac1aa800502f600d400a811b0496012c121400986aa05ec0a480091e9600740c180b91bd6038a004c0090022100a027c07f007a00c4007800b006a00147c6824902a20a1c08d804f006a005463d80ed0002084201ec00b000200f2018c17b006a0054002831f06560cb41b782a501c20934127802c801f001c03f8047001600d400a800504b23df400780011e3600f418785bf038e046c302808b005a03b42ef8024801f011c01a82591efa003c03f8005001605440ac8001002a001406886231e360c3c0184055802a0154000822280ab000431c807f000a005403481af0c4e015201ec0050079015600580051f3e05647c68047006a0154051825906de0b1c592804f9e360c3a026c0050f4a1f3413087e4808f000400a81f7009e011c02c803504b21fc400280150c660c2c0fa80670a2205a4262404780b20004027803504b200542888169009a0014068808f02ce06bc0fb8627008d01660008220808f011c3f84055802a001418680e10059013e000804e80a307843f8404f802a070a026c00b025e00540028f8d009a00040fb863901a202ac03082870895013600580051f1a3ebc00a86330c5e01341348001029e03441ca8040809b0054072404b8402285a019c829000a00ca00bc633002d010e09e807c807b0c340708092807704fc23983f0806b00d4000809f002a059201ac001002a07dc31c801503ee00d4002820d00761f74067803d0086012c4a58af51e520c3416082b7057a0474578404b81821fea021c5490852121a01ec549118e02b4243403b800a1edc106811e806b00540fb820d04c900ce18680e10ae604f405940318b7e00b60168c2d016e30f2016c0cd019230ca00dc0050f6e00cc0a18d7b028600ec01a801b006600c4016858d01b500c60188b54807700cc0028d96806b00143db803300362d540fb81fd03de016c6b3864500632e940a38b2e80370014019808f04060054149803d006600c404480591ff207d401d8015006a2d545bd80bb091220a43db817f0232006c59c81b90389006e0a38c371896006c60d403d806600c40fa8015007a03543db8df909162f0c41481d700a203ca01ec01501f20a9c01e803303ea0054414848b01e61edc0eb806a807b365c019403b806600140fc808e806b074c002808e8067005401980350bae01b414983b2806b00cc2eb806d006a173c01d81eb033231746438489062900ee2eb806d0b9e2b0456d81db1562122433c8ad8806700cc5608acf007600cc01e81e7158100f60198acf006a00f4560804304a2122c2de8205014d010e01a80f9009500f60bc8034807717042e28ad708a22ae2019c03b190600cc6378293005100ee01d803d008617140ef829f162611543118c68807b00d411c803d0f6d012e13c81f2807b2d5401a848b00e900ee0ef8077006a08e424580f50f6d00d600a8111006600d401d8c8303b22b3a01dc1a1022e2b0201ac1110066083c563403385263f4a017c065187d00a60418828803701bc6c140138026224c43e803b0661004e65e810906c617d445a4003802603ac00180150179004e07c800503a600bc014808f1f3e004c6de801b01de0a2a014c1d3000a00cc0478013005e000c07c8f9f02b220a404882650c1600a46e38627007e06140f9402983a600140178013011e00a46de809104ca182c0018035007a0a0402380591c1100d60e98005005e004c04780291b7a0244132860b000600c41ff81af0532386c0234029805e00a42ef85e1006900ce019800503a6008c047403384d2074c002802f0195004e0e98005005e03e4047801b0026063c009800503a6023c01780f900961014019404b83a6001402a818b0492012c10c401383a6000400281d3005e004c01480f90c5e030a009c003009600140e98f9f02b200bc047840700d2372c1cb882900263c3470882988097074c002808f005e000c075804b04b218e4313840700d2384c6e58765008d012e0e98005005e03ac0fb40479e622bc42298726805f07ec04740298802023a009c07b0026078c0ee8bf516ae2fca009c0130162075461084a51839004e6048c07094a2d6a001c013005207ec00183eb07e607a2001c013005200bc1cb80470ba6000a023c0f90b06105c0b5400383a600bc0d28003098900be014801300060a047a384c504de07ec1fa80de8027074c0028047005200bc0fd8f03005200bc0018012808f016c704403581f2) (ReplayFast.packedGroup 4 0x40840364009813e09a4464810f05a614fc283800902960344032849f187e0044038881d0f9604543ee40098016027c134813d058600240ab400b84d2027c283850f092e00bc04d4009813e09a409e82c31052031c134809f119216a41d183e703ed001e119801a8007024400a8045002a0a240038003001e016400a8009003a00040684009800a003c0198052800f000c002800f002a3e340038009003a189c0064009801e00147cf800702b220a400180e10ae602845a24007800a001c13480230075000e01a8259000e0024007800b00be20a402c8035002a01340018245002618cc3138021098a384c0154021849233bc00640138012001400380151f160ffc06940038016003c003800500be20a402680030afe0c3c186826b006a0dbc02c801501be087c79b81690026023401f8e0301a1004e00380050016017c001857f00b200546b58f37061a00941608f3115e2131422a845307da189c5de400b85a6002400782130016209c3fc80131039003e0108006801b1cf413a816f15fd001e0008005011e002401a801503ee037c02c80d10546087c13483b5001a001c12c8633016a344a005c2590069002601a800904b2002a004c0470012079c002808f0f6e00541ae8355001e00041518d01015e09ec0c9805d1051003e0238009000a))) (q (ReplayFast.packedGroup 3 0x4179825b013e033c2148af4800300041018002800300040048245000d0026004814b0002002a004c00d00120004134809f01a20124033800f073a0e6c07380190926004c3188011019e01846d281bf1e12035a008c01904d220a404f801108522bec2538aee802709a400f401180ce143c66682730c2d003e068806704d220a404f80410f6e075c00c8afb0852095c0e5400d80120004134801501a203c43db81f70c4e048c006845515de2bec0a68a46801b2f145a4814d14e1002e03187b68013081400140018012002c102800080170884004c26900120034005839514b60054068400980120036122823b0466) (q (ReplayFast.packedGroup 2 0x1c00a800502fa0dc47b7819d031a04c409f81f30356002c15582970ff20c9c13f809d01b20e3c41385f5002d002e0008ecd000a1edc0018263103a0bcc1b88007002a1f2c1c0827f101e00a417c80371735001e003882e80130a8404a80791051001e00080150216084c0f940018122001440e80030f6e) (ReplayFast.packedGroup 1 0x91026000400580050006098c003801502ca1edc40e87dd04fa0314414400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21013 : (runProg 6 (evenMask 217) (s21013,get4 s21013 0) p21013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s21013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4824 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z6588,Z1031,Z1031⟩,⟨Z1860,Z7516,Z1860,Z1860⟩,(R u120 Z2771 120)⟩,⟨⟨Z176,Z5100,Z176,Z176⟩,⟨Z1329,Z6793,Z1329,Z1329⟩,⟨(R u106 Z2170 106),Z7805,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u106 Z500 106),(R (R Z5806 u63 63) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1450,(R (R Z7080 u16 16) u80 80),Z1450,Z1450⟩,(R u45 Z2300 45),Z3493⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6268,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7405 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2515 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),Z6644,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1936,Z7612,Z1936,Z1936⟩,(R u120 Z2872 120)⟩,⟨⟨Z247,(R (R Z5221 u63 63) u127 127),Z247,Z247⟩,⟨Z1360,Z6834,Z1360,Z1360⟩,Z2189,(R Z3181 u64 64)⟩,⟨⟨Z541,Z6002,Z541,Z541⟩,⟨(R u93 Z1485 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2332 45),Z3572⟩,⟨⟨Z776,(R (R Z6340 u16 16) u80 80),Z776,Z776⟩,⟨(R u106 Z1756 106),(R (R Z7438 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2552 113),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4928,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R Z6712 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,(R Z7711 u64 64),Z1969,Z1969⟩,(R u49 Z2895 49)⟩,⟨⟨(R u39 Z320 39),(R (R Z5362 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,(R Z6862 u64 64),Z1395,Z1395⟩,Z2232,Z3323⟩,⟨⟨Z563,Z6080,Z563,Z563⟩,⟨(R u29 Z1505 29),Z7278,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2383 45),Z3644⟩,⟨⟨(R Z959 u17 17),Z6412,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1820,(R (R Z7459 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2602 113),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4990 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6773,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u39 Z2035 39),Z7749,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2999⟩,⟨⟨Z462,Z5479,Z462,Z462⟩,⟨(R u60 Z1422 60),(R (R Z6939 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2260,Z3413⟩,⟨⟨Z601,(R (R Z6176 u16 16) u80 80),Z601,Z601⟩,⟨(R u29 Z1555 29),Z7326,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2467,Z3760⟩,⟨⟨Z1003,Z6524,Z1003,Z1003⟩,⟨Z1836,(R (R Z7476 u16 16) u80 80),Z1836,Z1836⟩,(R u120 Z2666 120),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4828 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z6602,Z1035,Z1035⟩,⟨Z1866,Z7546,Z1866,Z1866⟩,(R u120 Z2775 120)⟩,⟨⟨(R Z189 u72 72),Z5146,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1342,Z6801,Z1342,Z1342⟩,⟨(R u106 Z2176 106),Z7818,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u106 Z504 106),Z5960,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1462 u124 124),Z7089,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2314 109),Z3501⟩,⟨⟨(R Z718 u80 80),Z6288,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R (R Z7412 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2524 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),Z6660,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1945,Z7695,Z1945,Z1945⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z281,Z5259,Z281,Z281⟩,⟨Z1370,Z6840,Z1370,Z1370⟩,Z2209,Z3207⟩,⟨⟨Z545,Z6012,Z545,Z545⟩,⟨(R u93 Z1489 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2339 45),Z3595⟩,⟨⟨(R Z908 u17 17),(R (R Z6344 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1789 u33 33),(R (R Z7445 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2556 113),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4940,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),Z6734,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1973,(R Z7722 u64 64),Z1973,Z1973⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z347 u72 72),Z5373,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,Z6869,Z1408,Z1408⟩,Z2237,Z3337⟩,⟨⟨Z569,(R Z6100 u64 64),Z569,Z569⟩,⟨(R u29 Z1509 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3672⟩,⟨⟨Z980,Z6432,Z980,Z980⟩,⟨Z1824,(R (R Z7463 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2612 113),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5015,Z139,Z139⟩,⟨(R u29 Z1255 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),(R Z7765 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3041⟩,⟨⟨(R Z483 u42 42),Z5603,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1427,Z7017,Z1427,Z1427⟩,(R u106 Z2270 106),Z3434⟩,⟨⟨Z611,Z6196,Z611,Z611⟩,⟨(R u29 Z1567 29),Z7351,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2482,Z3765⟩,⟨⟨(R u88 Z1016 88),Z6540,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1846,(R (R Z7484 u16 16) u80 80),Z1846,Z1846⟩,(R u113 Z2713 113),(R (R Z4790 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4838 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z6616,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,Z7580,Z1870,Z1870⟩,Z2785⟩,⟨⟨(R Z193 u72 72),(R (R Z5164 u63 63) u127 127),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1351,Z6810,Z1351,Z1351⟩,⟨(R u106 Z2180 106),(R Z7832 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z513,(R (R Z5972 u16 16) u80 80),Z513,Z513⟩,⟨(R u29 Z1468 29),Z7124,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2319 109),Z3527⟩,⟨⟨Z722,(R (R Z6312 u16 16) u80 80),Z722,Z722⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z7417 u16 16) u80 80),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2528 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4904,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1134 88),Z6676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,Z7699,Z1956,Z1956⟩,(R u120 Z2880 120)⟩,⟨⟨Z291,(R (R Z5284 u63 63) u127 127),Z291,Z291⟩,⟨Z1383,(R Z6847 u64 64),Z1383,Z1383⟩,Z2219,(R u120 Z3305 120)⟩,⟨⟨Z550,(R Z6028 u64 64),Z550,Z550⟩,⟨(R u93 Z1495 93),(R Z7247 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2359 109),Z3618⟩,⟨⟨(R Z931 u81 81),Z6360,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1811,(R (R Z7451 u16 16) u80 80),Z1811,Z1811⟩,(R u49 Z2576 49),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4951 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),Z6743,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1983 39),Z7734,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5388,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1412,Z6874,Z1412,Z1412⟩,Z2241,Z3353⟩,⟨⟨Z579,Z6132,Z579,Z579⟩,⟨(R u93 Z1530 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2435,Z3691⟩,⟨⟨(R Z986 u81 81),(R Z6448 u64 64),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,(R (R Z7468 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2616 113),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨Z157,(R (R Z5028 u63 63) u127 127),Z157,Z157⟩,⟨(R u93 Z1292 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7776,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z5671 u63 63) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 Z1431 60),(R (R Z7068 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2277,Z3456⟩,⟨⟨Z615,Z6216,Z615,Z615⟩,⟨(R u93 Z1591 93),Z7378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2486 u80 80),Z3774⟩,⟨⟨(R u88 Z1021 88),Z6556,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1851,Z7490,Z1851,Z1851⟩,Z2734,(R (R (R (R Z4798 u8 8) u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4854 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z6630,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z7586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z227 65),Z5198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R Z6817 u64 64),Z1356,Z1356⟩,⟨(R u106 Z2185 106),(R Z7841 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z522,Z5992,Z522,Z522⟩,⟨(R u29 Z1475 29),(R Z7151 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2325 109),Z3538⟩,⟨⟨(R Z771 u80 80),(R (R Z6328 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1751,(R (R Z7434 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2532 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4919,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z6696,Z1146,Z1146⟩,⟨Z1962,Z7705,Z1962,Z1962⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨(R Z296 u72 72),Z5341,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,(R Z6855 u64 64),Z1391,Z1391⟩,Z2224,Z3317⟩,⟨⟨Z557,Z6064,Z557,Z557⟩,⟨(R u29 Z1501 29),(R Z7264 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2363 109),Z3635⟩,⟨⟨Z936,Z6388,Z936,Z936⟩,⟨(R Z1815 u97 97),(R (R Z7455 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2588 49),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4978 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z1999 39),Z7742,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u65 Z446 65),(R (R Z5453 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1417 60),(R Z6882 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u60 Z2250 60),Z3372⟩,⟨⟨(R Z588 u16 16),Z6152,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),Z7309,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨⟨Z993,Z6508,Z993,Z993⟩,⟨Z1832,(R (R Z7472 u16 16) u80 80),Z1832,Z1832⟩,(R u60 Z2642 60),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5062,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1321,(R (R Z6789 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z7798,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z496,(R (R Z5716 u63 63) u127 127),Z496,Z496⟩,⟨Z1441,(R (R Z7074 u16 16) u80 80),Z1441,Z1441⟩,Z2286,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6244,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7400 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2507 113),Z3800⟩,⟨⟨(R u88 Z1027 88),Z6572,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1856,Z7496,Z1856,Z1856⟩,(R Z2757 u56 56),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1032 88),Z6592,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1862,Z7525,Z1862,Z1862⟩,(R u120 Z2772 120)⟩,⟨⟨Z182,(R (R Z5126 u63 63) u127 127),Z182,Z182⟩,⟨Z1330,Z6795,Z1330,Z1330⟩,⟨(R u106 Z2171 106),(R Z7807 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u106 Z501 106),(R (R Z5856 u63 63) u127 127),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1451,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u45 Z2301 45),Z3495⟩,⟨⟨Z671,Z6272,Z671,Z671⟩,⟨(R u88 Z1637 88),(R (R Z7408 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4871 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),Z6648,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1937,Z7613,Z1937,Z1937⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z255,Z5247,Z255,Z255⟩,⟨Z1362,Z6837,Z1362,Z1362⟩,Z2197,(R Z3182 u64 64)⟩,⟨⟨Z542,Z6004,Z542,Z542⟩,⟨(R u93 Z1486 93),(R Z7187 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2333 45),Z3574⟩,⟨⟨Z894,(R (R Z6341 u16 16) u80 80),Z894,Z894⟩,⟨(R Z1761 u97 97),(R (R Z7442 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2553 113),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4935,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1175 88),(R (R Z6716 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1970,Z7712,Z1970,Z1970⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z321 u8 8),Z5363,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1396,Z6863,Z1396,Z1396⟩,Z2233,Z3325⟩,⟨⟨Z565,Z6084,Z565,Z565⟩,⟨(R u29 Z1506 29),(R Z7282 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3647⟩,⟨⟨(R Z960 u17 17),Z6416,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1821,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u113 Z2603 113),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4991,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6774,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2041,Z7754,Z2041,Z2041⟩,(R u60 Z3003 60)⟩,⟨⟨Z471,(R (R Z5531 u63 63) u127 127),Z471,Z471⟩,⟨(R u60 Z1423 60),(R (R Z6944 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u60 Z2261 60),Z3417⟩,⟨⟨Z605,Z6180,Z605,Z605⟩,⟨(R u29 Z1556 29),Z7344,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2469,Z3762⟩,⟨⟨Z1004,Z6528,Z1004,Z1004⟩,⟨Z1837,(R (R Z7477 u16 16) u80 80),Z1837,Z1837⟩,(R Z2678 u124 124),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4829 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z6604,Z1039,Z1039⟩,⟨Z1867,Z7552,Z1867,Z1867⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z190 u72 72),(R (R Z5147 u63 63) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1344,(R Z6805 u64 64),Z1344,Z1344⟩,⟨(R u106 Z2177 106),(R Z7822 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u106 Z505 106),Z5964,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1463 u124 124),Z7101,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2315 109),Z3503⟩,⟨⟨(R Z719 u80 80),(R (R Z6296 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z7414 u16 16) u80 80),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2525 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4896 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z6664,Z1127,Z1127⟩,⟨Z1948,(R Z7696 u64 64),Z1948,Z1948⟩,(R u120 Z2877 120)⟩,⟨⟨Z282,Z5266,Z282,Z282⟩,⟨Z1375,Z6841,Z1375,Z1375⟩,Z2212,Z3208⟩,⟨⟨Z546,Z6016,Z546,Z546⟩,⟨(R u93 Z1490 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u106 Z2356 106) 109),Z3613⟩,⟨⟨Z920,(R (R (R Z6346 u16 16) u64 64) u80 80),Z920,Z920⟩,⟨Z1799,(R (R Z7446 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2557 113),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4941,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),Z6735,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1974,(R Z7731 u64 64),Z1974,Z1974⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5377,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,Z6870,Z1409,Z1409⟩,Z2238,Z3339⟩,⟨⟨Z573,(R (R Z6110 u16 16) u80 80),Z573,Z573⟩,⟨(R u29 Z1510 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2409 109),Z3675⟩,⟨⟨(R Z983 u81 81),Z6436,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1825,(R (R Z7464 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2613 113),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5020 u63 63) u127 127),Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2070 120),Z7769,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3045⟩,⟨⟨(R Z485 u42 42),(R (R Z5652 u63 63) u127 127),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u60 Z1428 60),Z7022,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u106 Z2272 106),Z3451⟩,⟨⟨(R Z612 u80 80),Z6200,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),(R Z7352 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2483 u80 80),Z3767⟩,⟨⟨Z1017,Z6544,Z1017,Z1017⟩,⟨Z1847,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1847,Z1847⟩,(R u113 Z2714 113),(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),Z6620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z7581,Z1871,Z1871⟩,Z2787⟩,⟨⟨Z194,(R (R Z5192 u63 63) u127 127),Z194,Z194⟩,⟨Z1353,Z6811,Z1353,Z1353⟩,⟨(R u106 Z2182 106),Z7833,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3105⟩,⟨⟨Z515,Z5976,Z515,Z515⟩,⟨(R u29 Z1470 29),(R Z7136 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2320 109),Z3528⟩,⟨⟨(R Z746 u16 16),(R (R Z6316 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z7419 u16 16) u80 80),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u49 Z2529 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4906,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),Z6680,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1957,Z7701,Z1957,Z1957⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z293,(R (R Z5302 u63 63) u127 127),Z293,Z293⟩,⟨Z1388,Z6848,Z1388,Z1388⟩,Z2220,Z3306⟩,⟨⟨Z551,Z6036,Z551,Z551⟩,⟨(R u93 Z1497 93),Z7248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 (R u106 Z2360 106) 109),Z3619⟩,⟨⟨(R Z932 u81 81),Z6366,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2577 49),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4960,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z6749 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u39 Z1984 39),Z7735,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5389 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z6875,Z1413,Z1413⟩,Z2242,Z3355⟩,⟨⟨Z580,Z6136,Z580,Z580⟩,⟨(R u93 Z1531 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2446,Z3699⟩,⟨⟨Z989,Z6496,Z989,Z989⟩,⟨Z1829,(R (R Z7469 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2617 113),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z5046 u63 63) u127 127),Z161,Z161⟩,⟨(R u93 Z1293 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7781 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z491,(R (R Z5679 u63 63) u127 127),Z491,Z491⟩,⟨(R u60 Z1432 60),(R (R Z7069 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u106 Z2279 106),Z3460⟩,⟨⟨(R Z616 u80 80),Z6224,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z7383,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2487 u80 80),Z3793⟩,⟨⟨(R u88 Z1022 88),Z6560,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1852,Z7492,Z1852,Z1852⟩,Z2743,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4857 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z6632,Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R Z7587 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z232 65),Z5206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z6830,Z1357,Z1357⟩,⟨(R u106 Z2186 106),(R Z7842 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,Z5996,Z531,Z531⟩,⟨(R u29 Z1476 29),Z7153,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2326 109),Z3542⟩,⟨⟨(R Z772 u80 80),(R (R Z6330 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u106 Z1752 106),(R (R Z7435 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2549 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4920 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R Z6700 u64 64),Z1148,Z1148⟩,⟨Z1963,Z7706,Z1963,Z1963⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨(R Z297 u72 72),Z5347,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1392,Z6856,Z1392,Z1392⟩,Z2225,Z3318⟩,⟨⟨Z560,Z6068,Z560,Z560⟩,⟨(R u29 Z1502 29),Z7266,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2364 109),Z3639⟩,⟨⟨Z941,Z6392,Z941,Z941⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7456 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2589 49),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4979,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6766,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2030,Z7743,Z2030,Z2030⟩,(R u106 Z2991 106)⟩,⟨⟨(R u65 Z447 65),(R (R Z5463 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,(R Z6883 u64 64),Z1418,Z1418⟩,Z2251,Z3375⟩,⟨⟨Z593,Z6156,Z593,Z593⟩,⟨(R u93 Z1535 93),Z7314,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨⟨Z997,Z6512,Z997,Z997⟩,⟨Z1833,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1833,Z1833⟩,(R u60 Z2648 60),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5071,Z165,Z165⟩,⟨Z1322,(R (R Z6790 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z7800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z497,(R (R Z5724 u63 63) u127 127),Z497,Z497⟩,⟨Z1442,(R (R Z7075 u16 16) u80 80),Z1442,Z1442⟩,(R Z2293 u124 124),Z3488⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6252,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3813⟩,⟨⟨(R u88 Z1028 88),Z6576,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1857,(R Z7500 u64 64),Z1857,Z1857⟩,(R u120 Z2762 120),(R (R Z4815 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4826 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1033 88),Z6596,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1864,Z7529,Z1864,Z1864⟩,(R u120 Z2773 120)⟩,⟨⟨Z187,Z5136,Z187,Z187⟩,⟨Z1335,Z6799,Z1335,Z1335⟩,⟨(R u106 Z2173 106),(R Z7816 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3066 60)⟩,⟨⟨Z502,Z5874,Z502,Z502⟩,⟨Z1460,Z7082,Z1460,Z1460⟩,(R u45 Z2312 45),Z3498⟩,⟨⟨(R Z694 u16 16),Z6280,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u88 Z1650 88),(R (R Z7409 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2522,Z3852⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4874 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R Z6652 u64 64),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1940,Z7618,Z1940,Z1940⟩,(R u120 Z2874 120)⟩,⟨⟨Z267,(R (R Z5257 u63 63) u127 127),Z267,Z267⟩,⟨Z1368,(R Z6838 u64 64),Z1368,Z1368⟩,Z2198,Z3205⟩,⟨⟨Z543,Z6006,Z543,Z543⟩,⟨(R u93 Z1487 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2337 45),Z3589⟩,⟨⟨(R Z906 u17 17),(R (R Z6342 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1765,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1765,Z1765⟩,(R u113 Z2554 113),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4936 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1177 88),(R Z6730 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,Z7716,Z1971,Z1971⟩,(R u113 Z2921 113)⟩,⟨⟨Z340,Z5368,Z340,Z340⟩,⟨Z1406,Z6864,Z1406,Z1406⟩,Z2235,Z3331⟩,⟨⟨Z567,Z6092,Z567,Z567⟩,⟨(R u29 Z1507 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2386 45),Z3649⟩,⟨⟨(R Z962 u17 17),Z6424,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1822,(R (R Z7461 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2604 113),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5001 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z6778 u64 64),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7758 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z480,(R (R Z5541 u63 63) u127 127),Z480,Z480⟩,⟨Z1425,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1425,Z1425⟩,(R u60 Z2262 60),Z3424⟩,⟨⟨Z606,Z6184,Z606,Z606⟩,⟨(R u29 Z1564 29),Z7346,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2472,Z3763⟩,⟨⟨Z1005,(R Z6532 u64 64),Z1005,Z1005⟩,⟨Z1838,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1838,Z1838⟩,(R u49 Z2682 49),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4836 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6606,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,(R Z7556 u64 64),Z1868,Z1868⟩,Z2777⟩,⟨⟨Z191,Z5155,Z191,Z191⟩,⟨Z1347,Z6807,Z1347,Z1347⟩,⟨(R u106 Z2178 106),Z7823,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z506,Z5968,Z506,Z506⟩,⟨(R Z1464 u124 124),Z7119,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2316 109),Z3505⟩,⟨⟨(R Z720 u80 80),(R (R Z6300 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R Z7415 u16 16) u80 80),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u49 Z2526 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1132 88),Z6668,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1951,Z7697,Z1951,Z1951⟩,(R u120 Z2878 120)⟩,⟨⟨Z283,(R (R Z5267 u63 63) u127 127),Z283,Z283⟩,⟨Z1378,Z6842,Z1378,Z1378⟩,Z2214,Z3209⟩,⟨⟨Z547,Z6020,Z547,Z547⟩,⟨(R u93 Z1492 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2357 109),Z3614⟩,⟨⟨Z926,(R (R (R Z6348 u16 16) u64 64) u80 80),Z926,Z926⟩,⟨Z1800,(R (R Z7447 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2558 113),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4942,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1182 88),Z6739,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1975,(R Z7732 u64 64),Z1975,Z1975⟩,Z2942⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5380,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,Z6872,Z1410,Z1410⟩,Z2239,Z3351⟩,⟨⟨Z574,(R (R Z6112 u16 16) u80 80),Z574,Z574⟩,⟨(R u93 Z1527 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2412 109),Z3677⟩,⟨⟨(R Z984 u81 81),Z6440,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1826,(R (R Z7466 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2614 113),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨Z150,Z5023,Z150,Z150⟩,⟨(R u93 Z1286 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2073 120),Z7770,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z486,Z5663,Z486,Z486⟩,⟨(R u60 Z1429 60),Z7047,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2273,Z3452⟩,⟨⟨(R Z613 u80 80),Z6208,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),Z7372,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2484 u80 80),Z3769⟩,⟨⟨Z1018,Z6548,Z1018,Z1018⟩,⟨Z1848,(R (R Z7486 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2720 113),(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4849 u8 8) u72 72),Z35,Z35⟩,⟨(R u93 Z1082 93),Z6624,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7582,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R u1 Z195 1),Z5196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,Z6812,Z1354,Z1354⟩,⟨(R u106 Z2183 106),Z7834,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z518,Z5980,Z518,Z518⟩,⟨(R u29 Z1473 29),Z7139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2322 109),Z3531⟩,⟨⟨(R Z747 u16 16),(R (R Z6320 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1749 106),(R (R Z7421 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2530 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4912,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z6688 u64 64),Z1138,Z1138⟩,⟨Z1960,Z7703,Z1960,Z1960⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨(R Z294 u72 72),(R (R Z5312 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1389,Z6849,Z1389,Z1389⟩,Z2222,(R u120 Z3310 120)⟩,⟨⟨Z555,(R (R Z6044 u16 16) u80 80),Z555,Z555⟩,⟨(R u93 Z1498 93),Z7251,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u106 Z2361 106) 109),Z3632⟩,⟨⟨(R Z933 u81 81),Z6368,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7453 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2578 49),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4964,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z6759,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z1987 39),(R Z7740 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z434 65),(R (R Z5417 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z6877 u64 64),Z1414,Z1414⟩,(R u60 Z2248 60),Z3357⟩,⟨⟨Z581,Z6140,Z581,Z581⟩,⟨(R u93 Z1532 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2456 u64 64),Z3716⟩,⟨⟨Z991,Z6500,Z991,Z991⟩,⟨Z1830,(R (R Z7470 u16 16) u80 80),Z1830,Z1830⟩,Z2626,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5056 u63 63) u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1307,(R (R Z6787 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7786 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z5701 u63 63) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 Z1433 60),(R (R Z7071 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u106 Z2281 106),Z3462⟩,⟨⟨(R Z617 u80 80),Z6228,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,(R Z7387 u64 64),Z1606,Z1606⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3794⟩,⟨⟨Z1023,Z6564,Z1023,Z1023⟩,⟨Z1853,Z7494,Z1853,Z1853⟩,Z2754,(R (R Z4803 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z6636,Z1113,Z1113⟩,⟨(R (R Z1920 u97 97) u103 103),Z7599,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z233 65),Z5211,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,Z6831,Z1358,Z1358⟩,⟨(R u106 Z2187 106),(R Z7852 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3158⟩,⟨⟨Z536,Z5998,Z536,Z536⟩,⟨(R u29 Z1483 29),(R Z7157 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2328 109),Z3564⟩,⟨⟨(R Z773 u80 80),(R (R Z6332 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u106 Z1753 106),(R (R Z7436 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2550 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4922,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z6704,Z1167,Z1167⟩,⟨Z1967,Z7708,Z1967,Z1967⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R Z299 u72 72),Z5352,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1393,Z6857,Z1393,Z1393⟩,Z2229,Z3319⟩,⟨⟨Z561,Z6074,Z561,Z561⟩,⟨(R u29 Z1503 29),Z7267,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2365 109),Z3641⟩,⟨⟨Z953,Z6396,Z953,Z953⟩,⟨Z1818,(R (R Z7457 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2590 49),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4980,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6768,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u39 Z2031 39),(R Z7747 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u106 Z2992 106)⟩,⟨⟨Z455,Z5471,Z455,Z455⟩,⟨Z1419,(R (R Z6937 u16 16) u80 80),Z1419,Z1419⟩,(R u60 Z2252 60),Z3384⟩,⟨⟨Z599,Z6160,Z599,Z599⟩,⟨(R u93 Z1536 93),Z7321,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2461 u16 16) u64 64),Z3758⟩,⟨⟨Z998,Z6516,Z998,Z998⟩,⟨Z1834,(R (R Z7474 u16 16) u80 80),Z1834,Z1834⟩,(R Z2651 u56 56),(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5072 u63 63) u127 127),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1323,(R (R Z6791 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u106 Z2164 106),(R Z7802 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u106 Z498 106),(R (R Z5752 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1445,(R (R Z7076 u16 16) u80 80),Z1445,Z1445⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6256,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7403 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3816⟩,⟨⟨Z1029,Z6580,Z1029,Z1029⟩,⟨Z1858,Z7513,Z1858,Z1858⟩,(R u120 Z2763 120),(R (R Z4816 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4827 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),(R Z6600 u64 64),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1865,Z7533,Z1865,Z1865⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z188 u72 72),(R (R Z5137 u63 63) u127 127),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1336,Z6800,Z1336,Z1336⟩,⟨(R u106 Z2175 106),(R Z7817 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u106 Z503 106),Z5956,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1461 u124 124),Z7086,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨(R Z695 u16 16),Z6284,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2523 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),Z6656,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1943,(R Z7622 u64 64),Z1943,Z1943⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨(R Z270 u8 8),Z5258,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1369,Z6839,Z1369,Z1369⟩,Z2199,Z3206⟩,⟨⟨Z544,Z6008,Z544,Z544⟩,⟨(R u93 Z1488 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2338 45),Z3591⟩,⟨⟨(R Z907 u17 17),(R (R Z6343 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u39 Z1770 39),(R (R Z7444 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2555 113),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4939,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1972,Z7718,Z1972,Z1972⟩,(R u113 Z2928 113)⟩,⟨⟨Z343,(R (R Z5372 u63 63) u127 127),Z343,Z343⟩,⟨Z1407,(R Z6868 u64 64),Z1407,Z1407⟩,Z2236,Z3333⟩,⟨⟨Z568,Z6096,Z568,Z568⟩,⟨(R u29 Z1508 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2395 45),Z3651⟩,⟨⟨Z979,Z6428,Z979,Z979⟩,⟨Z1823,(R (R Z7462 u16 16) u80 80),Z1823,Z1823⟩,(R u113 Z2605 113),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5011 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R (R Z6779 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2067,(R Z7762 u64 64),Z2067,Z2067⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z482 u42 42),Z5587,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u60 Z1426 60),(R Z7015 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u106 Z2269 106),Z3427⟩,⟨⟨Z607,Z6192,Z607,Z607⟩,⟨(R u29 Z1565 29),Z7347,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2478,Z3764⟩,⟨⟨Z1009,Z6536,Z1009,Z1009⟩,⟨Z1845,(R (R Z7481 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2694 49),(R (R Z4789 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z6608,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1869,Z7579,Z1869,Z1869⟩,Z2780⟩,⟨⟨(R Z192 u72 72),Z5163,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1348,Z6809,Z1348,Z1348⟩,⟨(R u106 Z2179 106),(R Z7831 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z512,(R (R Z5970 u16 16) u80 80),Z512,Z512⟩,⟨(R Z1465 u124 124),Z7120,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2318 109),Z3506⟩,⟨⟨(R Z721 u80 80),(R (R Z6308 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1735 u33 33),(R (R Z7416 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2527 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),(R Z6672 u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1954,Z7698,Z1954,Z1954⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z290,Z5275,Z290,Z290⟩,⟨Z1380,Z6843,Z1380,Z1380⟩,Z2217,(R u120 Z3304 120)⟩,⟨⟨Z548,Z6024,Z548,Z548⟩,⟨(R u93 Z1493 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2358 109),Z3615⟩,⟨⟨(R Z930 u81 81),Z6352,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1801,(R (R Z7448 u16 16) u80 80),Z1801,Z1801⟩,Z2575,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4947,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1183 88),Z6742,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1976,Z7733,Z1976,Z1976⟩,Z2946⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5381 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,(R Z6873 u64 64),Z1411,Z1411⟩,Z2240,Z3352⟩,⟨⟨Z575,Z6120,Z575,Z575⟩,⟨(R u93 Z1529 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2421 109),Z3680⟩,⟨⟨(R Z985 u81 81),Z6444,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1827,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R u113 Z2615 113),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨Z156,Z5027,Z156,Z156⟩,⟨(R u93 Z1287 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7775 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z488,Z5666,Z488,Z488⟩,⟨Z1430,(R (R Z7053 u16 16) u80 80),Z1430,Z1430⟩,Z2275,Z3455⟩,⟨⟨(R Z614 u80 80),Z6212,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R Z7376 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2485 u80 80),Z3773⟩,⟨⟨(R u88 Z1020 88),Z6552,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1849,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1849,Z1849⟩,Z2731,(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4850 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1091 u81 81),(R Z6628 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),Z7583,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u65 Z221 65),Z5197,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z6813,Z1355,Z1355⟩,⟨(R u106 Z2184 106),(R Z7836 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z519,Z5988,Z519,Z519⟩,⟨(R u29 Z1474 29),Z7146,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2323 109),Z3533⟩,⟨⟨(R Z748 u16 16),(R (R Z6324 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1750,Z1750⟩,(R u49 Z2531 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4915,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z6692,Z1140,Z1140⟩,⟨Z1961,(R Z7704 u64 64),Z1961,Z1961⟩,(R u120 Z2883 120)⟩,⟨⟨(R Z295 u72 72),Z5317,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1390,Z6850,Z1390,Z1390⟩,Z2223,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z556,Z6052,Z556,Z556⟩,⟨(R u93 Z1499 93),Z7259,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u106 Z2362 106) 109),Z3633⟩,⟨⟨(R Z934 u81 81),Z6384,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7454 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2579 49),(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4965 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1229 88),(R Z6763 u64 64),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1996 39),Z7741,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u65 Z440 65),(R (R Z5442 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,(R Z6880 u64 64),Z1416,Z1416⟩,Z2249,Z3359⟩,⟨⟨Z585,Z6148,Z585,Z585⟩,⟨(R u93 Z1533 93),Z7307,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2458 u16 16) u64 64),Z3719⟩,⟨⟨Z992,Z6504,Z992,Z992⟩,⟨Z1831,(R (R Z7471 u16 16) u80 80),Z1831,Z1831⟩,Z2628,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5058,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1315,(R (R Z6788 u16 16) u80 80),Z1315,Z1315⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7797,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u106 Z495 106),(R (R Z5707 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1440,(R (R Z7073 u16 16) u80 80),Z1440,Z1440⟩,(R u106 Z2283 106),Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7398 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2506 113),Z3799⟩,⟨⟨(R u88 Z1026 88),(R Z6568 u64 64),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1855,Z7495,Z1855,Z1855⟩,(R Z2755 u56 56),(R (R Z4808 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6640,Z1114,Z1114⟩,⟨Z1924,Z7606,Z1924,Z1924⟩,(R u120 Z2871 120)⟩,⟨⟨Z244,Z5220,Z244,Z244⟩,⟨Z1359,Z6833,Z1359,Z1359⟩,(R u106 Z2188 106),(R Z3180 u64 64)⟩,⟨⟨Z539,Z6000,Z539,Z539⟩,⟨(R u93 Z1484 93),Z7158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2331 45),Z3566⟩,⟨⟨(R Z774 u80 80),(R (R Z6336 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u106 Z1755 106),(R (R Z7437 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2551 113),Z3881⟩⟩,⟨⟨⟨Z88,Z4927,Z88,Z88⟩,⟨(R Z1169 u24 24),(R Z6708 u64 64),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,Z7709,Z1968,Z1968⟩,(R u120 Z2887 120)⟩,⟨⟨Z300,Z5353,Z300,Z300⟩,⟨Z1394,Z6858,Z1394,Z1394⟩,Z2230,Z3320⟩,⟨⟨Z562,Z6076,Z562,Z562⟩,⟨(R u29 Z1504 29),(R Z7271 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2382,Z3642⟩,⟨⟨(R Z958 u17 17),Z6408,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1819,(R (R Z7458 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2591 49),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4981,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6770,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u39 Z2032 39),Z7748,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,(R (R Z5472 u63 63) u127 127),Z459,Z459⟩,⟨(R u60 Z1420 60),(R (R Z6938 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u60 Z2259 60),Z3385⟩,⟨⟨Z600,Z6164,Z600,Z600⟩,⟨(R u29 Z1554 29),Z7323,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2466,Z3759⟩,⟨⟨Z999,Z6520,Z999,Z999⟩,⟨Z1835,(R (R Z7475 u16 16) u80 80),Z1835,Z1835⟩,(R u120 Z2660 120),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5079,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1327,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1327,Z1327⟩,⟨(R u106 Z2166 106),Z7803,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z499,(R (R Z5788 u63 63) u127 127),Z499,Z499⟩,⟨Z1447,(R (R Z7078 u16 16) u80 80),Z1447,Z1447⟩,(R u45 Z2298 45),Z3491⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6260,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7404 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3818⟩,⟨⟨Z1030,Z6584,Z1030,Z1030⟩,⟨Z1859,Z7515,Z1859,Z1859⟩,(R u120 Z2764 120),(R (R Z4821 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21013 ok21013)
