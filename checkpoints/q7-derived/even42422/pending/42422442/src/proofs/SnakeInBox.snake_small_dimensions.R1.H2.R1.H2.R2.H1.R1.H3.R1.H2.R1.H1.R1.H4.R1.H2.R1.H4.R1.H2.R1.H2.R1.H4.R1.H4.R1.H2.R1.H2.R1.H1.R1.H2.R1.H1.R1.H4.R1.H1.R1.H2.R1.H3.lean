import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s24967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 237595) (lf 109962437656616) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 1130537662458789992) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 17181818990) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 116560312827956) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 8707745983091911983112) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 1153051260133146692) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961376916589078724614) (lf 6715371531134182948888) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040452239) (lf 1130531058946473992) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 135249460641806) (lf 1712209) (lf 1712209)) (lf 1135041812513849524)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 16846258284) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101239449) (lf 7305649325995941199894) (lf 15101239449) (lf 15101239449)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 7379508371979579588652) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 1152999579059339272) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1153022670682914852) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 9297861653864642740240) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524453) (lf 138550679928886) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614601) (lf 1153049057083326472) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564993069) (lf 9076843033735778336848) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44531361898509) (lf 100065759117336) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717953587) (lf 1130533258238197772) (lf 7717953587) (lf 7717953587)) (node (lf 1008921229187940496) (lf 1153030365788028942) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986913385)) (node (node (lf 47830836387863) (lf 6715389548831227346974) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 1130537657895387172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 8707908120375079010326) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923201055662084) (lf 98967723868206) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 46734412161093) (lf 91268592222216) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7674737338654227218470) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 9297942718657935556624) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053937981860438154) (lf 1736788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980235) (lf 114358605185036) (lf 13758980235) (lf 13758980235)) (lf 7449927727)) (node (node (lf 1204243) (lf 6420178592157042720796) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 1130504671472320532) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 135249863294996) (lf 14295916741) (lf 14295916741)) (lf 141304224719085)) (node (node (lf 100615985488019) (lf 9297978755151535980574) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974313) (lf 1130517868027969592) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 114360350015526) (lf 6510321749) (lf 6510321749)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 138550143057966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276696404100) (lf 7305658325498614562824) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798663) (lf 9002947957855609290808) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 117657408552976) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218149) (lf 1130484879457419272) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 9076626823570268815372) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 46732801155093) (lf 9297933718055750565916) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 1130537656955863062) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650899) (lf 9002947938064399990804) (lf 16577650899) (lf 16577650899)) (lf 3219847)) (node (node (lf 31337759301641) (lf 7822194198753371848744) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 1130517868967493702) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 114362497499206) (lf 14832803997) (lf 14832803997)) (lf 3522871)))) (node (node (node (node (lf 1161938600137375748) (lf 3457357) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269907) (lf 112161460944936) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 1130534364192292972) (lf 1548461) (lf 1548461)) (node (lf 193520556818512) (lf 6789149506826970382372) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 79791760605869320014209030) (lf 6420151563962208682000) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 7527172402059630149686) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 8560181037701221892104) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542568) (lf 8781587036667273412678) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365063) (lf 6715389545532692463640) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745468585) (lf 1130538755527983112) (lf 11745468585) (lf 11745468585)) (node (lf 53331750363153) (lf 7231862345302922264590) (lf 53331750363153) (lf 53331750363153)) (lf 974963)) (node (node (lf 117110136283269) (lf 138548935098396) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 16509747227) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008923978503880856) (lf 7305658333195195957270) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3408145))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 100067101294636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564855) (lf 8559955857719852957704) (lf 1564855) (lf 1564855)) (node (lf 133056612319460) (lf 1153029267752779812) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7379454317793767399556) (lf 7379454313390888255504) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 116561655005256) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399365) (lf 1153052355618258952) (lf 14027399365) (lf 14027399365)) (node (lf 13429720636300764741676) (lf 1153052360450097232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225023080250851340) (lf 109961363914776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282388627) (lf 10403037198) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 8707908115977032499214) (lf 5704933395) (lf 5704933395)) (lf 206716105818216)) (node (node (lf 84022336846697872777953286) (lf 7527055295275178770462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813353) (lf 1130511269750145062) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 9076897045045469675542) (lf 2056413) (lf 2056413)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 7896026214343152943150) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565911115726917) (lf 114358336749576) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676933) (lf 9076734924254977064998) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 7822230214356251344912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 1835104) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 17181016076) (lf 44535388921869) (lf 44535388921869)) (lf 131407344877742)) (node (node (lf 14161191059) (lf 7822131141761518780444) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1130533258775068692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803989) (lf 8560036929110215540756) (lf 14832803989) (lf 14832803989)) (lf 9445872513900345131196)) (node (node (lf 118208171532423) (lf 7822338308443889827870) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622761) (lf 1130537659237564472) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 108863999754296) (lf 6241820749) (lf 6241820749)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229558448218118) (lf 9002758780282980319240) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577798375) (lf 9003056044246666379320) (lf 16577798375) (lf 16577798375))) (node (node (lf 7526974222789667537028) (lf 117657408552976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 738675560167014408) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1153049057351761932) (lf 130306155323589) (lf 130306155323589)) (lf 68727329415253)) (node (node (lf 83418980840614172431630340) (lf 7822203199355556839452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 11141341222) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 1153049057888632852) (lf 16577650887) (lf 16577650887)) (lf 3326211)) (node (node (lf 1261038683667202056) (lf 7379508369780556333096) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564843) (lf 1130537660177088582) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 17181491270) (lf 1826911) (lf 1826911)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 1376296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 140754334629998) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 8707610890496253411364) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261111943) (lf 83572547584016) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 112162400469046) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1153030365385375752) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108407095464) (lf 8707908146763358076998) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 6420178585566483398790) (lf 95667712540696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433745) (lf 16845471756) (lf 1433745) (lf 1433745)) (node (lf 123709085556937) (lf 6789149494732342476814) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575)) (node (node (lf 7822230218758660702340) (lf 138548935098396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 2097403) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159531028632) (lf 1153022669743390742) (lf 123159531028632) (lf 123159531028632)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 117659287601196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 8707908128071660404772) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 6641602564839673528336) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 117661435084876) (lf 15637749897) (lf 15637749897)) (node (lf 13490495625) (lf 6051198665889813790732) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598604) (lf 1153051262549065832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956877) (lf 116558433779736) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 936833944174329870) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771796639890) (lf 82473304375316) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2072827)) (node (node (lf 87421443301523) (lf 98966650126366) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655849) (lf 1130531060959739942) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 108862657576996) (lf 2056415) (lf 2056415)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 1026915284316102788) (lf 109962840309806) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953940565911115702276) (lf 17180983304) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369543845) (lf 7674728341350577111096) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 7822239221555506102288) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238057828838834188) (lf 123159530176596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 8560027917512914272268) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395)) (node (node (lf 1220629) (lf 6420223628153316507676) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 10403102742) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 7305793440084505690132) (lf 121510330671253) (lf 121510330671253)) (lf 210014640652382)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 936856485035114564) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 135252279214136) (lf 6241755165) (lf 6241755165)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 109963242962996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 8560117987306438590472) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8560181070686570725444) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 828747552714588168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 6789077437138304417806) (lf 121509793800333) (lf 121509793800333)) (lf 7852564533)) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 13154607172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 108861718052886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457285)) (node (node (lf 101715094462601) (lf 7379517376979811090472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1130531063778312272) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 135253889826896) (lf 778327) (lf 778327)) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 117659019165736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 76974940848136) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 8560118002699601379364) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 6715317483540607893520) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749927) (lf 1490998) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 9076734907762302648328) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1153052359779008582) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206245908614) (lf 9297942723055982067736) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1384593) (lf 1130512367516958732) (lf 1384593) (lf 1384593)) (node (lf 123159329734856) (lf 8560117990604973473806) (lf 123159329734856) (lf 123159329734856)) (lf 135805928128694)) (node (node (lf 17044108140563) (lf 92369580261406) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 1130504672546062372) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 8560226081394077073430) (lf 761883) (lf 761883)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 9298113870836938735660) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 9002686722688942260232) (lf 2105533) (lf 2105533)) (node (lf 7852564549) (lf 8560118003799113007142) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 94567664025616) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 9298113888429124780108) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 90169349013516) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298226494919463764140) (lf 1153056760912593012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697043081) (lf 116558433779736) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 1130533258372415502) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200348022960848916) (lf 101165002326036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1711436585663037532)) (node (node (lf 118208171548823) (lf 100066161770526) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 140748629696550) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 135250937036836) (lf 2056395) (lf 2056395)) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 9298077843139431333934) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 8560027915313891016712) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1153030368606601272) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 698134917183275016) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1153011673955860492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662547)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 1130511268676403222) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 8560181044298291658772) (lf 65426780905495) (lf 65426780905495)) (lf 17249042656)) (node (node (lf 7896026205551422750854) (lf 9298113863140357341214) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 1130533261996294212) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 127556503011396) (lf 16980386013) (lf 16980386013)) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (node (lf 126457260597382) (lf 1153022668803866632) (lf 126457260597382) (lf 126457260597382)) (node (lf 15503777959) (lf 9002947964452679057476) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 7526983234382605828120) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452267) (lf 1130512367248523272) (lf 16040452267) (lf 16040452267)) (node (lf 8707800064226900869260) (lf 101164599672846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664461493)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 16846028880) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255881) (lf 135249997512726) (lf 15101255881) (lf 15101255881)) (lf 3211529)) (node (node (lf 10268876937) (lf 9297978760649094119464) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150015983770) (lf 140751448268880) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 17181769832) (lf 15101321375) (lf 15101321375)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 253979) (lf 9298059825442386935848) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 1130538761970434152) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 135256305746036) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 9298113875234985246772) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 9002893888271801679880) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 1153055658179723332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448974183116652550) (lf 7379454317788934766616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 1130533257969762312) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 17181032462) (lf 53331750395977) (lf 53331750395977)) (lf 1103514964915290292)) (node (node (lf 99516339626117) (lf 112160655638556) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 15973179502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295834777) (lf 8560027923010472411158) (lf 14295834777) (lf 14295834777)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7527082324569524437036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 81372987424776) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 7305793448880598712356) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 6715326490739862650896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342749833) (lf 112163608428616) (lf 11342749833) (lf 11342749833)) (node (lf 15638012103) (lf 8781713103371979554824) (lf 15638012103) (lf 15638012103)) (node (lf 59930162339885) (lf 1153049061915164752) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 44531361898505) (lf 7822239225953552613400) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 1130537656284774412) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 8560226076996030562318) (lf 1728595) (lf 1728595)) (lf 7986913337)) (node (node (lf 47832447000599) (lf 7527046288075924013086) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 140748495478820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 9076843001849941131286) (lf 1827037) (lf 1827037)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599102173188) (lf 7527091332868290822190) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 46734143692805) (lf 101164197019656) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 8560226090190170095654) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 7379508356586416799760) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 128656552321162) (lf 127552744914956) (lf 128656552321162) (lf 128656552321162)) (lf 1648378493627318318)) (node (node (lf 1543675923) (lf 6641539521041959993372) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 1130512368053829652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 17181081620) (lf 14295916693) (lf 14295916693)) (lf 141304224653501)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1044936279022436408) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 127554489745446) (lf 6510321741) (lf 6510321741)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 8265096203806836424750) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276964839556) (lf 7674593206973476683784) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 9076734934150581715000) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 1179664) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992653) (lf 1130485978969063432) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 8560181039900245147660) (lf 112713566560397) (lf 112713566560397)) (lf 8389566579)) (node (node (lf 29139004465157) (lf 6641611578635998052380) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 1130538756467507222) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 1153035863748902932) (lf 14430134423) (lf 14430134423)) (lf 3227907)) (node (node (lf 31337759285257) (lf 94569274638376) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 1130531063107223622) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 127556637229126) (lf 16980353229) (lf 16980353229)) (lf 3178809)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 9298077839840896450600) (lf 1269899) (lf 1269899)) (node (lf 1548445) (lf 1130537662727225452) (lf 1548445) (lf 1548445)) (node (lf 193520556802128) (lf 7231871364596804927524) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 79791760605869320014209028) (lf 7526956208386795044880) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 109963377180726) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 8707754990291166740488) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 9002947965552190685254) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938927759) (lf 94568200896536) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433773) (lf 140747891343368) (lf 1433773) (lf 1433773)) (node (lf 1513262256791060552) (lf 7305649321597894688782) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 974951)) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 16510050422) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159665344664) (lf 9076545764274534137878) (lf 123159665344664) (lf 123159665344664)) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 105014031999119) (lf 100067101294636) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564847) (lf 9002677715489687502856) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 8560181053094384680996) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 92368640737296) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 9298113886230101524552) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 1153055654153191432) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1153055658985029712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250851336) (lf 112160387203096) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308953267) (lf 828747553117241358) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 1153049057485979662) (lf 14430150867) (lf 14430150867)) (lf 206716105818168)) (node (node (lf 84023517546408279848181778) (lf 95668115193886) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772813337) (lf 1130512369261789222) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 91270471270436) (lf 1810587) (lf 1810587)) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918762827780) (lf 127552476479496) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906676901) (lf 1153035864956862502) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 98965710602256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316684945203691532) (lf 138553498501216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710789) (lf 6125057699778824273932) (lf 59928551710789) (lf 59928551710789)) (lf 16040935598)) (node (node (lf 12013723795) (lf 7895918118056491204636) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1130537656821645332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416773) (lf 7674674278363839266836) (lf 16443416773) (lf 16443416773)) (lf 9445872513900345000124)) (node (node (lf 118209782210711) (lf 7896125284738862252062) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 1130538758749208632) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 114361557975096) (lf 8389369941) (lf 8389369941)) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 100067638165556) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504451858438) (lf 1153012773199069192) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 1153049060304551992) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 138548129792016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1130493675550572552) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 81373390077966) (lf 114912724033677) (lf 114912724033677)) (lf 64329148440629)) (node (node (lf 86321931657363) (lf 95667980976156) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 16845684774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 90170020102166) (lf 14430036119) (lf 14430036119)) (lf 3350935)) (node (node (lf 84122774184073) (lf 98967321215016) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 1130538759688732742) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 127557308317776) (lf 6510338135) (lf 6510338135)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606860) (lf 138549740404776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 1130538762775740532) (lf 16980091061) (lf 16980091061)) (node (lf 17248821457) (lf 1153012775078117412) (lf 17248821457) (lf 17248821457))) (node (node (lf 84122371432581) (lf 9297843639466133225488) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 9298077847537477845046) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 8707800026287440527368) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 9076843028238220197958) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 7822203197156533583896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1417385) (lf 1130494775330652172) (lf 1417385) (lf 1417385)) (node (lf 114912724066449) (lf 7231952417295469838350) (lf 114912724066449) (lf 114912724066449)) (lf 7986667575)) (node (node (lf 7822230220957683957892) (lf 6420223629252828135454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 747687708499165220) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 7674728322658879438870) (lf 778333) (lf 778333)) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 1409068) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 7305586267904576503816) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9076843009546522525732) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 6715389541134645952528) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 1671244) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 6789077436038792790028) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 1153052362060709992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956873) (lf 117657945423896) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864371) (lf 1130517865209397262) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 8559964871516177481748) (lf 1744981) (lf 1744981)) (lf 2056435)) (node (node (lf 118207768879251) (lf 7822230222052832739358) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 1130533259983028262) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 114360215797796) (lf 1826971) (lf 1826971)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613892) (lf 112161863598126) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 6125057697579801018376) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1153029269094957112) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 100065222246416) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 8707601870102859120652) (lf 59928820162573) (lf 59928820162573)) (lf 7986896947)) (node (node (lf 15944596496403) (lf 6641584557038233780252) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 16845553686) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 7674728321559367811092) (lf 134704470204565) (lf 134704470204565)) (lf 210014640521278)) (node (node (lf 7896026205551489900690) (lf 1294366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 1130517868833275972) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 17181376568) (lf 8389369885) (lf 8389369885)) (lf 3375413))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035927981128999046) (lf 9298059832039456702516) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007083520135) (lf 8707691939896383438856) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 9002902928456405270596) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 85772107743256) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142328850567594852366) (lf 1130504670667014152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 7674521152677973508110) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 16845930564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255893) (lf 127553416003606) (lf 15101255893) (lf 15101255893)) (lf 3514795)) (node (node (lf 10268893321) (lf 100066832859176) (lf 10268893321) (lf 10268893321)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 17181573200) (lf 6376054815) (lf 6376054815)) (lf 3195205)))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 138549740404776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 8707493781512778776584) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 8707691955289546227748) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 9298113876334496874550) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1153035862943596552) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1153055658313941062) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 7379508360984463310872) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 95669055717520) (lf 936833944040112140) (lf 95669055717520) (lf 95669055717520)) (node (lf 114912656949392) (lf 9076626824669780443150) (lf 114912656949392) (lf 114912656949392)) (lf 1112522164304265398)) (node (node (lf 30238247673875) (lf 7895963155152276619294) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 882795697320525860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 8707800033984021921814) (lf 778323) (lf 778323)) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338053) (lf 117659287601196) (lf 29140078338053) (lf 29140078338053)) (node (lf 2105529) (lf 9076473698983914684424) (lf 2105529) (lf 2105529)) (node (lf 7852564517) (lf 8707691956389057855526) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 9297933711458680799248) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234443) (lf 117661435084876) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 101164465455116) (lf 15638012041) (lf 15638012041)) (lf 1135037413527748780)) (node (node (lf 14026940557) (lf 138548666662936) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 16845537300) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 114359142055956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436585663037500)) (node (node (lf 100615582834823) (lf 7822239229252087496734) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825541145) (lf 1130511270958104632) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 17181212708) (lf 1663131) (lf 1663131)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3539315) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012546469894) (lf 116559910174766) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1026937276964864197) (lf 8707601867903835865096) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986864231) (lf 8560226100085774745656) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 1130480481410842632) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 7305739392490930634764) (lf 114912724082885) (lf 114912724082885)) (lf 16443662515)) (node (node (lf 15944596496389) (lf 6420241642551826022428) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916265447573) (lf 1130512368188047382) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1153030366190682132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162371)) (node (node (lf 1253401) (lf 117658348077086) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 1130534361507938372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 129755526299716) (lf 15101304989) (lf 15101304989)) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 7305793433487435923464) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266164902) (lf 9076734940747651481668) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 86871619387416) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226791) (lf 936833943771676680) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 108861181181966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664330421)) (node (node (lf 117108525703317) (lf 7822239228152575868956) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 15570526312) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255833) (lf 17181098006) (lf 15101255833) (lf 15101255833)) (lf 3293449)) (node (node (lf 12416393365) (lf 109962437656616) (lf 12416393365) (lf 12416393365)) (node (lf 4094074925) (lf 140754334384208) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 135255768875116) (lf 14967038111) (lf 14967038111)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 1286299) (lf 112161460944936) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 140753058881640) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 17181868148) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 117659824472116) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1153029265873731592) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1153056757691367492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196806) (lf 7895963151853741735960) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384938639) (lf 1130534357481406472) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 6125057700878335901710) (lf 44535388905489) (lf 44535388905489)) (lf 1135041811574325428)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 16846274670) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 8781388851895389683734) (lf 15101141145) (lf 15101141145)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 98967589650476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 7305577260705321746440) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 8560172045895129923620) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793297612932) (lf 86871082516496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637749925) (lf 117661166649416) (lf 15637749925) (lf 15637749925)) (node (lf 13490512009) (lf 9003074032256896827400) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 9003074071839315427408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 9297978751853001097240) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 1130538755796418572) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8707800029585975410702) (lf 5839167571) (lf 5839167571)) (lf 7986815033)) (node (node (lf 47830836371475) (lf 94568603549726) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 828753601303609382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1153049058022850582) (lf 1810643) (lf 1810643)) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 100067235512366) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55531042086981) (lf 107761266884616) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8707800042780114944038) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888517) (lf 7527082309176361648144) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403964965) (lf 1753174) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 129751768203276) (lf 1679437) (lf 1679437)) (lf 16040935654)) (node (node (lf 10134659219) (lf 7526983236581629083676) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1044920335634071572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 7231862348601457147924) (lf 117112149942421) (lf 117112149942421)) (lf 139104664527037)) (node (node (lf 118209782145171) (lf 109961766567966) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 1130531062167699512) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 135251071254566) (lf 8389402717) (lf 8389402717)) (lf 3260711))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 116559910174766) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1153035866164822072) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 138548129792016) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218125) (lf 10402988040) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 8707908114877520871436) (lf 130305886871693) (lf 130305886871693)) (lf 7852679253)) (node (node (lf 46732801187861) (lf 6715398554930970476572) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 11007123492) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 8707908119275567382548) (lf 14967038151) (lf 14967038151)) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 7379481348182792060968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056381) (lf 1130533262130511942) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 134153707094086) (lf 14832738461) (lf 14832738461)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 10478020865789331144716) (lf 116559507521576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2072765) (lf 140754334613612) (lf 2072765) (lf 2072765)) (node (lf 15101321425) (lf 7305658340891777351716) (lf 15101321425) (lf 15101321425))) (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766245) (lf 109963377180726) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874309) (lf 9002902895471056437256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 9076734941847163109446) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 94568200896536) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745468561) (lf 698136016963354636) (lf 11745468561) (lf 11745468561)) (node (lf 12396644407632368042000) (lf 8560027918612425900046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974935)) (node (node (lf 7822122132367603810436) (lf 9298113862040845713436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 16846340214) (lf 101717107859607) (lf 101717107859607)) (node (lf 117661972889752) (lf 7674674279463350894614) (lf 117661972889752) (lf 117661972889752)) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564831) (lf 1153002877594271752) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 9076689887159191650340) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 7822176171160722800656) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 138551887888456) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 1153056753664835592) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590605) (lf 1153056758496673872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250834952) (lf 112160387203096) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1089971177462849682) (lf 1130511268139532302) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 1153055654555844622) (lf 14295916691) (lf 14295916691)) (lf 206716105719864)) (node (node (lf 84023517546404981246148614) (lf 8264925058224903012382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 1130517866820010022) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 101166076067876) (lf 1827027) (lf 1827027)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 810742502202318980) (lf 9297978763947629002798) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11953940561512800755716) (lf 129751499767816) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547845) (lf 8707908129171172032550) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720907) (lf 9297969740255699828752) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856059428) (lf 2064508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 42336231399437) (lf 7231862344203410636812) (lf 42336231399437) (lf 42336231399437)) (lf 16040902830)) (node (node (lf 14161207443) (lf 86871887822876) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1130538756333289492) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295802005) (lf 8560117993903508357140) (lf 14295802005) (lf 14295802005)) (lf 9445872513899808129212)) (node (node (lf 118209782145159) (lf 112160789856286) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416524441) (lf 140754334187576) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 127555697705016) (lf 6241820701) (lf 6241820701)) (lf 3457325))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 819750800968704134) (lf 9297978767246163886132) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468229559387742214) (lf 7305739390291907379208) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257831) (lf 1153055657374416952) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582794) (lf 6346382606463792283672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34637770711055) (lf 747682759421771784) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 8559955861018387841038) (lf 130306155323533) (lf 130306155323533)) (lf 8389566549)) (node (node (lf 99516071190675) (lf 9297942725255005323292) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 12349300792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 91269531746326) (lf 16577650839) (lf 16577650839)) (lf 3416479)) (node (node (lf 101715094462613) (lf 7822230227550390878248) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 140754334302278) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 129756331606096) (lf 794719) (lf 794719)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 121506572181645) (lf 116559507521576) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 140754334679156) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 7231952429390097743908) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111941) (lf 6346382602065745772560) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524455) (lf 116560447045686) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 8781587002582412951560) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 1153049061244076102) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 7895990173451506008088) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11611218065) (lf 828747552983023628) (lf 11611218065) (lf 11611218065)) (node (lf 123709085556881) (lf 7305739393590442262542) (lf 123709085556881) (lf 123709085556881)) (lf 135805928259798)) (node (node (lf 7822230220957885309060) (lf 6641584558137745408030) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 1130494776941264932) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 7674737329858134196246) (lf 761939) (lf 761939)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564857) (lf 7674521149379438624776) (lf 1564857) (lf 1564857)) (node (lf 7315693637) (lf 1153049058962374692) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 94567664025616) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 138552156323916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638077641) (lf 8559964867118130970636) (lf 15638077641) (lf 15638077641)) (node (lf 1067481769849749676) (lf 1153055660595642472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026940559) (lf 1245208) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 1044920335231418382) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1153003977911222292) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 87421443301511) (lf 98966650126366) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638497305) (lf 1130537658029604902) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631049348) (lf 8265060175009817395246) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 6789140484234552836104) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 7674737348549831868472) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 9297978747454954586128) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234445) (lf 138552827412566) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 8781388846397831544844) (lf 59928551661581) (lf 59928551661581)) (lf 13651122103080490516530)) (node (node (lf 29139004465171) (lf 92369446043676) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 1130494776001740822) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 8560172037099036901396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 210014103650366)) (node (node (lf 7896026202252887867526) (lf 138549069316126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1044942876092203076) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 108864805060676) (lf 15101305045) (lf 15101305045)) (lf 3391797))) (node (node (node (lf 40133315338245) (lf 3473789) (lf 40133315338245) (lf 40133315338245)) (node (lf 1035927981531652230) (lf 112162266251316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126458200129735) (lf 9002839845076273135624) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 1153030369411907652) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226315) (lf 6346391613663047041048) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745452199) (lf 882790748243132424) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 8559964868217642598414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 13288824902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150857) (lf 129752439291926) (lf 14430150857) (lf 14430150857)) (lf 3547567)) (node (node (lf 12416393367) (lf 7896026211044618059816) (lf 12416393367) (lf 12416393367)) (node (lf 2056363) (lf 1130537660848177232) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 134155988795496) (lf 778271) (lf 778271)) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 6715398563727063498796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 78074452492296) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 9002839860469435924516) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 7822122127965194256400) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 8265105215404137693238) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399367) (lf 8707908112678497615880) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023324234301610) (lf 1153056757825585222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1044920335097200652) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 1153022669206519822) (lf 123159329734800) (lf 123159329734800)) (lf 135805122822326)) (node (node (lf 17044108140551) (lf 92369580261406) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925158) (lf 1044925283906158628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 9076734915458884042774) (lf 778315) (lf 778315)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 138550008840236) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750240579768) (lf 1153003977105915912) (lf 140750240579768) (lf 140750240579768)) (node (lf 6778560549) (lf 1153022670817132582) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582149) (lf 6715398548333900709904) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 123158993305676) (lf 11745452171) (lf 11745452171)) (node (lf 8560226109437932765320) (lf 107761535320076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999)) (node (node (lf 14026940553) (lf 6198817663272125448220) (lf 14026940553) (lf 14026940553)) (node (lf 64325255864357) (lf 1130493676355878932) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308434414017740820) (lf 129752305074196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436585662906428)) (node (node (lf 118207768879239) (lf 7896026205547059920926) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 1130512370469748792) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 101166210285606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 10847144907794660253702) (lf 117659421818926) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 954875284611965060) (lf 1153011673687425032) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449927751) (lf 8707800052675719594040) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 112159850332176) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 698136016694919176) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323595) (lf 7674674273965792755724) (lf 130306155323595) (lf 130306155323595)) (lf 16577880275)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1130517865746268182) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 8560226080294565445652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3187075)) (node (node (lf 13745439023113) (lf 123155906297886) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 1130537660042870852) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 135253084520516) (lf 14832804045) (lf 14832804045)) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 1474612) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200121478) (lf 7674728314962298044424) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908841) (lf 1153035866970128452) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 9297870665461944008728) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745419407) (lf 1130517864806744072) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 114358739402766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980628)) (node (node (lf 99516071190661) (lf 9297978754052024352796) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 16846225512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430052505) (lf 6125057705276382412822) (lf 14430052505) (lf 14430052505)) (lf 3326217)) (node (node (lf 12416393353) (lf 7822320299542938452008) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 1130533264412213352) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 17181802604) (lf 123160269340830) (lf 123160269340830)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 1302683) (lf 7822338313941447966760) (lf 1302683) (lf 1302683)) (node (lf 1548469) (lf 140754334580840) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348688) (lf 17181884534) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 138550545711156) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 7674737322161552801800) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 8707800060372300988486) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 6420241640352802766872) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 1130537656016338952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 6789140487533087719438) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 117110136348821) (lf 1277980) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 16846323828) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159665344712) (lf 9076536757075279380502) (lf 123159665344712) (lf 123159665344712)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 98967589650476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 7674512142180183867400) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 9076680879959936892964) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 86871082516496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 1638472) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 1153051256106614792) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590604) (lf 9076870055333542608976) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1224988445433233416) (lf 109961363914776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308936883) (lf 140754333827084) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 8781587005880947834894) (lf 7718215763) (lf 7718215763)) (lf 7852597305)) (node (node (lf 47832447049751) (lf 6715398556030482104350) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1130504672680280102) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 9076870023447705403414) (lf 1810635) (lf 1810635)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 7822239238048180518958) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412128261) (lf 108860778528776) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 9002947947960004640806) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 98965710602256) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 138552827412566) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388921925) (lf 135249326424076) (lf 44535388921925) (lf 44535388921925)) (lf 131407344877742)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1130531059751780372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804037) (lf 8560027921910960783380) (lf 14832804037) (lf 14832804037)) (lf 9445872513900345131228)) (node (node (lf 100615985488007) (lf 112160789856286) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 1130533261190987832) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 17181229094) (lf 6510321693) (lf 6510321693)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 117659421818926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468220762355195910) (lf 8707610875103090622472) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040927463) (lf 8707908139066776682552) (lf 16040927463) (lf 16040927463))) (node (node (lf 6346382602072256233604) (lf 9298113855443775946768) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 16845438984) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 9076842996352382992396) (lf 121510062301381) (lf 121510062301381)) (lf 7852679221)) (node (node (lf 46732801122309) (lf 95667980976156) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 16845668388) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 9003056024455457079316) (lf 14967038103) (lf 14967038103)) (lf 3293443)) (node (node (lf 1261038683667218452) (lf 95668786282536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564851) (lf 1130534361642156102) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 135253218738246) (lf 16980353181) (lf 16980353181)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 117659019165736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 1130537662861443182) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 8560036937906308562980) (lf 17248821471) (lf 17248821471))) (node (node (lf 92919001325703) (lf 7822104113566684741648) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 112162400469046) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 9076689871766028861448) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541313192) (lf 1153035867104346182) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938911367) (lf 6715398552731947221016) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433769) (lf 1130484879725854732) (lf 1433769) (lf 1433769)) (node (lf 1513254010118275088) (lf 9002749776382260445198) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974903)) (node (node (lf 7822230220957885309074) (lf 117658213859356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 2097307) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159665246360) (lf 9076626829067826954262) (lf 123159665246360) (lf 123159665246360)) (lf 3277077))) (node (node (node (lf 78582687194285503361908741) (lf 3375457) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 999886538786652302) (lf 116559775957036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 82472499068936) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1153030367264423972) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 92368640737296) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 116561923440716) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 78074720927756) (lf 15638012101) (lf 15638012101)) (node (lf 139104127393965) (lf 8781713156148537688168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 9298077831044803428376) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 1130512367651176462) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1153056754067488782) (lf 14430134419) (lf 14430134419)) (lf 206715971502136)) (node (node (lf 84023517546408279848181766) (lf 95668115193886) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772715033) (lf 1044926383417786406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 107763145932836) (lf 1827019) (lf 1827019)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631073957) (lf 109962840309806) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953940565910847266820) (lf 135249057988616) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547813) (lf 1153049059096592422) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059404) (lf 117661971955796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 7305649320498383061004) (lf 59928820162629) (lf 59928820162629)) (lf 131407344877742)) (node (node (lf 7748434236364146507923) (lf 9297870667660967264284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 140747891441684) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443416725) (lf 1153022669609173012) (lf 16443416725) (lf 16443416725)) (lf 9335178535360133824700)) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 833265998702641304) (lf 1130512371275055172) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 129754720993336) (lf 8389369933) (lf 8389369933)) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531660455) (lf 109963242962996) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 7674674271766769500168) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 1153056756886061112) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582788) (lf 6420169582758764707864) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 1130494775062216712) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 82472901722126) (lf 130306960629957) (lf 130306960629957)) (lf 8389566517)) (node (node (lf 117108257235091) (lf 7379508363183486566428) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 16845832248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 101165136543766) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 10268893333) (lf 9297969753449839362088) (lf 10268893333) (lf 10268893333)) (node (lf 1466539) (lf 1044949473161969744) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 134154378182736) (lf 6510338079) (lf 6510338079)) (lf 3547567)))) (node (node (node (node (lf 80273610948740) (lf 3424597) (lf 80273610948740) (lf 80273610948740)) (node (lf 846763051944411276) (lf 9298113868637915480104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 140754334695542) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 7305739405685070168100) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 6641530507245635469328) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 117659958689846) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 9002947931467330224136) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1153051260267364422) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206245908618) (lf 95667712540696) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1417361) (lf 1130504670935449612) (lf 1417361) (lf 1417361)) (node (lf 123709085524113) (lf 7674674275065304383502) (lf 123709085524113) (lf 123709085524113)) (lf 135805928259766)) (node (node (lf 1237015) (lf 7379454321087469649950) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 828752501791981604) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 9076689879462610255894) (lf 761931) (lf 761931)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 8707538817509052563464) (lf 2105535) (lf 2105535)) (node (lf 7315693605) (lf 7674674288259443916838) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 7822194185559232315408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 116561923440716) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 8707538819708075819020) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930401964) (lf 1153056760107286632) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731940489) (lf 138548666662936) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 1130531059349127182) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 90169885884436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072701)) (node (node (lf 100615985504407) (lf 9297969747952281223198) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639465) (lf 1130538757541249062) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 134151425392676) (lf 2056403) (lf 2056403)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7305649318299359805448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 8560181064089500958776) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 109960827043856) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218155) (lf 138553498501216) (lf 15906218155) (lf 15906218155)) (node (lf 100344237589254090412032012) (lf 9002749775282748817420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 46731190509587) (lf 7822176177757792567324) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 1130504671606538262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 7674737328758622568468) (lf 1761367) (lf 1761367)) (lf 17249050849)) (node (node (lf 7896026205551489900678) (lf 116558836432926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1130531062973005892) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 114362363281476) (lf 15101305037) (lf 15101305037)) (lf 3424565))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (node (lf 1384489) (lf 112162266251316) (lf 1384489) (lf 1384489)) (node (lf 117661167575174) (lf 9076626821371245559816) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577781927) (lf 8707800059272789360708) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 6420178589958019465240) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745452175) (lf 1130511267736879112) (lf 11745452175) (lf 11745452175)) (node (lf 8117504253868195217548) (lf 90169483231246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576181)) (node (node (lf 86321931657349) (lf 9297969746852769595420) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 16845946950) (lf 1499191) (lf 1499191)) (node (lf 14430150809) (lf 134150485868566) (lf 14430150809) (lf 14430150809)) (lf 3178761)) (node (node (lf 101715094446217) (lf 100066832859176) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 1130538760359821392) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 135255500439656) (lf 15101321431) (lf 15101321431)) (lf 3293509)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 95669054717996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 8707502788712033533960) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 9076626836764408348708) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 85771570872336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 9076842994153359736840) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 7527091320773662916632) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 1130531059214909452) (lf 3691421747) (lf 3691421747)) (node (lf 123159329702032) (lf 1153029266276384782) (lf 123159329702032) (lf 123159329702032)) (lf 1112522164304265398)) (node (node (lf 30238650343447) (lf 9297915704756752678942) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1130531060825522212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1153035863883120662) (lf 680011) (lf 680011)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418941878276) (lf 98967723868206) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1613893) (lf 90169080578056) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7674728331454972461094) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 95667175669776) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 117661971955796) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 108861046964236) (lf 15772262603) (lf 15772262603)) (lf 7449960495)) (node (node (lf 936828446616682632) (lf 6346391615862070296604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1130494775867523092) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 134150351650836) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 100066161770526) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 936849887965347896) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 108862791794726) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192706764806) (lf 1425454) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1026932878649892996) (lf 6789149491433807593480) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927719) (lf 8781587028970692018232) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 1130481580922486792) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 8707691942095406694412) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1130531059885998102) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 8707800032884510294036) (lf 14430134471) (lf 14430134471)) (lf 3195139)) (node (node (lf 31337759301653) (lf 138549069316126) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 1130538759554515012) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 17181474884) (lf 16980353237) (lf 16980353237)) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 138550545711156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 8560172030501967134728) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 1153049061109858372) (lf 7047274537) (lf 7047274537))) (node (node (lf 81604190059559036492267526) (lf 6641584554839210524696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16040452263) (lf 1044920334828765192) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 127552879132686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513980596)) (node (node (lf 117108257235077) (lf 109961632350236) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 15838961772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101239497) (lf 6789140491931134230550) (lf 15101239497) (lf 15101239497)) (lf 3195149)) (node (node (lf 828746454143238280) (lf 8265042157312772997160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 1130534363923857512) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 135255903092846) (lf 1843297) (lf 1843297)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p24967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6431385570d8e11ac1758ff590023f9c12e4ff383fa0ab40534ff18aae1c627f7c00b0c9a152c2304fed8a9a0632171c2e305aa0fe27f5cf1b0ff93f7e7ef87c89fd3153c1b081909fcf20b43e34fe58b5e13d23fdc7fb0fe13f8e17284f301d53f863be8fdf8fda200c23445678c4e1b3a2b1c5670ac616f27eec6b31fb7189c37e4f3580de3cd27ecc64d0a963e0a002c04b035a00140434fc586fa3f127ebc6610ab211aa7eac0870ef720b43bd4fd383e6017c05243a38cea018c23d43a187420f9c1d14fd1806204bc38e4fcf8c821a327e6c7c30f0f21743c34fcb8ad611ea7e4c00f0016073a7e3c00b03a13f1632c805704bd3f0e0a181df06f2097c42bc1ad0f8a1e5642b879485670acc25d80a686eb01a423c437186ea0f7c1b84f1980de3c627e0c56908e9075e018809f002203aa0e9c1d70026074a7dfcfbf1f8236d41428dcc9f830a241458dac9f7f312c6218287187d1c1601d824c831705140c547018e0a188438046bb802a034c76a46b78d76187c35b4fbd8a22175c27f4fbb90ea1f3642c87cc9f73194412a45458a8a16f27dbc0ad01cd3ed636b86fe9f6710bc1cd4fb1828a07427d7c61d0c3e1b1a7d6c6831f5721143fdc8690ff611a2425c7ed10953ea601282c904813e9e0a281909f4b02b408a471d815a03aa38cc7190c4a1c720b9c1731f4909d633b8274910f221c3f5c3db0fde1faa1bfc37f11021f7643287dc9f4b178475d421d840a087215dc2bb002d3e460278f909f470dec12f4fa18cca11a2362c6710d893e7e02d846a9f3b0c043654f9b86460fe2473c041031923363668776829b05342b185309193239c46686ed1191239e37786f311cd3e6604287b58f6a3e5e43587789f2b1b344224f939ef220327c8c469010a3e3e3fd88690eed21ee43d887d10253e36009801502253e2e249848715f13e265e4833b16953e1e29b8f8590e6205e43288169f0712c47c0c03708c13dfe31487330dba16f27bec4af0d0d3c2e333868890df3c2c122476d90de1db47bdc8310c09218e439872b0edf1dbc4314f7990d21fea7bbc37b13e13dd602f80a09ee70ffc39d4f718cce1a1a36cc7330db13dae32387411ed61aca7b7c631091a11327b6c2d707f13dae18586ca8db31b642de47e3867618cc01482428f7f1efc43487e29ed31bec3a540ef828a0632076c0ed001a03ba767c4311d9d3d9e2ee845309ed3d96101841f033e08923a8c70d0ea13d8e20186a50e7d08c610382308e9b1574153c8210f5506562f1874c831f063c0078194815300d4327835f054e094a053c0a90016029a7b0c04108b93d7e00a80130bf6044a3b0c7790ebf00243b0875e9e9b02c426f80ea8eab1d546e4cebf105d1e6643287989b7f190c22d4cef871a0a741394119809601340278049008e046467d8d711b7e0bf47ac8de319de19dc6f387251b920a541c6826c99df3d646f18f5f04ea37241cc87251bcd2d46319824082330474025804d0092011c7a68b5119de35b417e8679023211f479485fb086208c27a6c125009a01240238f4d19fa370417e86791eb23ca47af8deb0732372c3928df09ebf0a547aec38d04e53d6e2a7858a9eb319b414c82709eaf19043444f5586560fe27a9c32307393d4602081909e9f05140ea47e590ae1f927a6c0471e853d2e29585bc9e9313a428d485390d2214a7a3c6510086117a3fbc82d0fed3d1643587b49e8715ac24e84769e83127c79fc66b08f13cf60a383f89e7700fc1b481908f7b15a438d476b8ed61ef2799c017016f082c05b47b185f60bd41fc47758f62181c3ba883a8f4f3ccc3d34f398c961ad279bc6950d893cd633c84788f47176c3d14f3390fa20ba0c2c18502e6005a798c16f02fe005a10dc5e104353cbe33a847c9e5b3c4c3034f2b8cf211f2787c2051e1d3ca633c82749e4f175c28884f69e4b14ac2aa478190ba1e02786c2051e191e3e42b878e909f21744274f238dae1bf2790c5d709ed1f663ba87d89e3f17642098f1d8e621d3278dc86b0fe53c6633c82729e2f213c42e87f4903b21f440e4f158f3e20c23e5c8710f953c4e76288309e23207443e886c904720e441148218ede20823efc82310721f7a782c2051e093c3e2f28f0d88160872785c7f7105a1eea784c5e309f903962f280e49e0b179c7824f078fe621ac4234f0588320872781c6ef07fe1cf2780c6690d0d1a4630e87168d1f1a3c30e86909dff189431386c49dfb187430f86c49df71dcc43b4ef98cde1c5a77bc7531deb3afc4364ef390fe3b14770c3fd1dc13bc61d28eef87de0c1a776c0e104393bae3df88690fe13ba626085bc9dcf1cc420b86af0e9d3b9613e8db89dc701940894ee18ba61bbc39e479f90e21e7a3eac8710fa93b7e292853a9dbb14942ae4edb86460ae615c840f07f13b6610085d304213b5e20881791d753b5610e821908220642769c31f06fd3b462e9873c9d9f081c0db82309d9b19043434ecb8c9a118241ec7b30d9b21a43df46cb8d96188c3664117822e004408c475d8eba20f430d47d190b21f42764c5f50ea93b1e0a280168467081c1194ec590e221ba761c87d0f4d3b0644287af90721eba75fc87d10f53af630d884510d220f2072c20501ca1e8e20a821c8ee71dcc3d147898f3e21c43c4421b840a05ec10d4ebb840a086a305c4bf09e9182630585930c11) (q (ReplayFast.packedGroup 6 0x185283ac6590cca38aa46bc6690d19069684b88d7034a418483a90a585621a3a83ac03120ea04dc851c061052e028a83ac1fd1b6235ac6d68db51b560de41409086a047102c75d5021885a08b280fc431045934de1bc908694f702c407448d79b66235c8514a6b8cd2408a474ca5d034e2912469c8d3034e23a246bc1f9034a00c48308db303fa3f641b890510c8611842c090211ad634dc6d68dab1b6e0de419f8a7b14d614241d088c70cd2025c80f41a599ee32e46d9906120ea07e4851908f212e36bc6b580ab004e13440288aa511ae024c0468f33138606946d8875b0ed21fc44019032a147425c6d884811b5d1d8e3c38762a14316d427b47fb804e41dc32b87faa13f0a5c0308f7ca13b20443fa509b9b0635fc3928d86a0eb41d40fc81fd1fb20dc4537909b1b593cce11785ad1e65426e69b833f1b6d42662a98ecaa12f018c23b4f33845a08bc1f383e90b5e053c7995075a0a20ac40fe8fd9203e19a46d68db90e4636da828cdb320ea018c8285075a0ea36ca84ac4c1016d3bc62178ef0a1270de41bd8d86a12313442265033a0661132830c05f2106003c0f981d103aa10c48308232a11f33dc0908cb8a11b3c1c844508b8cae11a2844c6310d05421e7d090859fce3fe2841cfd300be07cc18c80a0a0ef13447b7507588ee41427facff51f4141b6324845ea0a336d42438db0a087033400b50319dfa3dc277fceff20b1404e0a28fb103aa3fee2188fe98bf208ca7f0c1031f9a09727bec2ff1ed719cc1384f698f1e0022776c67908f53b56335847a90fb03ec3af46c78cde1b1a3a2c6470e8921c62e3860490d70a548284869840a3b522a8c66f0aa1219632e8fe090bb1a547b5485b80ce41da42cc03120e9210e02e906c908307ec7f448398cce410a41bc63f1ff520b602d90129057016c81848298e623da23a8c5f10ea1209e3218f7c8423080410842278406089a3f7c5e51dd9084e1008212841b0804106420f8402083a114c2030451089610182248447080c11147e18fde1f823d2c7ef0f491e363f7878c8ee320e43b8480b907220da3f6c83910151da63f687688efb1fb43be4767905a1d9a400c82d10011e0e4168782805f2164017480990b220223c5c8590f151f5e43287d68ecb21c43b243db90e20f6a402c87110091fa643e87e88fb721f43ed481190ba20423bfc86b0efd1d6e434875a8dab216c36a461b9086186a412c8410c35168641485a08fd320942d04771905616823b2c8270b410f6e3f483da805f1dc401740098eca00223b1c76300111d6e3ad80088ecf1d9c00447698ed200227eec7410c8e3f72840c6270d6540961029024a0ff19c423a4f6d80aa3db2159c1fd05653fe602d8ff89f5318dc7d44fa180b63e820cac73103291f8e14387e29e8701b47a147a3840a1e8a0a7c209029d085e10282168433081410c421f840a087a34ec7350d391d2e398874a8e931cc43a447478e621d1a117c207045d08d61038234845b081c116474f8e621d3a768c4051da115be33a856e99df01ac677501780ce405a794c06f1e513b9e2f18ee6a0fb015402d8d04a0f713ac22f50798362005a83bc2970266028a83ac2ad20e704dc04f507186ae0fe2837c4a508f141b61568133013d41ae2ab8476a0d304cc7f95067802a039a832c06320c719c423c43a3894a15a41d14fdf9fbe3fe2830c5f90b1d3b6e2178edaa0bf0cbc0c8438f80c20a6c1c747c98fda1f22826c281209941761c283f8a0b701740999052a0b319bc38a4f959f2a1a0a82bc6571f55415601b84b11fa5414e04f800d022941461398271070a1ec235dc5e50d753f0633a8fc09e5720c440ac8711029159e0378f2a8aa3159c38a45458aa21512827c2ef04b9413632c901c85af1a6416b4fe19eda0bbc7fa43998cae3f8213ac06b073209d230cc6190d05412e1bb8718871f19dc1c750498dae411e33b871490971df44258682a08b1fcc043503b83ee40ea7e5c06d1f95150e2a185bc8adf01b42b7847a9f87015c7e1504385621a2a820c06308f12136435884ca07f08840e8478590d21e1242ac85d10a903fe05580fe90af013c0ee814306fa156442b8ff8a07b07e481dc03301493be6321854d1df11f9e43e87e707b540163359004a073188c3445027a04e3db281bc467010540d631f808aa067185c23444678efa1fb44018466a0630de47fc502f83f200cc050502d8cd6129c23c502b8a9e1642814c033013d409e08187870ffd40962f08218a0471a343108714a04319b414f901f896640323c8c8690f2140761bc825e86a30d4417b83f8869f0d6c1a783f8a013013c8048086a0371a4c3545019828606b27e5c66b09463f2a80bc2fd1eb140561758114a0270df47eb8ff91fcf3f9c400501189e2138c2de50058c8640127b6c65d08d10b5e17b82d7072f02cc160439387260e5c1fc483f90d620fc30d47458d621ad43a28f6ca01f19ac24c900d8c861a32805c0ad02620452804c77d0fda200c7d05007809a3e8e3318fa281171a5435a408981120004045500589321a1a1c7c38f04e53d3e010844e83db07b47a750038cce1b22800cfdb0d611ea63cf87a89f2f0afc1fc47f39f2e1fca7ffc66306fa097a7fec6d70e293be60208ef89ff70a643444ff98cca097a677c66d19dd3fc67f8846a9fef15b438c4ef9895e1182363c6651df2) (ReplayFast.packedGroup 6 0x872630c06d08ed30ce21483c708791eb63c587ac98633624619805b00b230c2619cd8918c2015c6194d89809601340278d88a18f07ac7d850c58c8a430e01a8250a183078c70587b5011133360a281ef00723332763c0651d8d42fe332825c9e77051c19647cf8a9e3cea20ec633003e1de43bb8f450d9a2d4412184ff07f60adc1794119810e046404442f38cb2013427f825f063e10741ed87cf05e542f60349062938714d44e14fdf86ee3f7a182c067060942ee1978242a173189c38150b7855e3cba278c03d09e2117a43ec03b04a106a63bb87910d9a1de41bc814304b621f40d450b5886e0fe284cc65121310aa601f82a8996318f465850b38bf608ca36dc6db065935ae32880431ad53d760358f5ca16300fc327836904a542be01e845c8f87125c3e150ad8ca2010c23150ab8cae122c00f8633109542a60108086a13b189c30f8702a02b0bf480a509b8ad6125c776509980861182849c01b0caa0494425c84b0109424626d84e7211f15942af85bc8f1f1e3c121508d83ba021a83ec54d1ec13eb632a8faca0f7190c2559074a0ef010484c5075807a41ea6bec2931af90aa6154864520e70d74129504d867a4132830c06d1e7d417e31e844c893f19ac24f504d8c76090a825c63d212140fe32e903ea09312ac345503f803604947c85033897e1a7280fc66b0d154076191839ea02b04d418d478f8f1e05a2809c65f04b93f461bc89f09f5701bc4354f6b8cbe013409182ef010a233412e4f2f896a1a3a24fc49f06e91a3633584a30d193c2e09a81149c57389c435861d04a609441a682d30f620fe41c4826c9c4f0b741ac824c9c4b19e41384e238036047c0248f6d1f1e020a173c35905cd387e03080a49c2f07cc7ba47bf8f7e0ef270ac44d1e0e1a0a706c05d025e02b44074e0b80560cec1214db780ae40722d0c8170b4136c632782529b5f187423c4d858366053a0f8c05f03e202926c1c2ab006a01846be4d818c8a09426bfc7f90ed6090a173c2e7049935f633686451ad709cc13882531db609426a2c65104a534de32882509a1b0b7c1284cd9806a093266bcf45075a090a66ac061052e027a669cf4504851ee6262851a8f1f1e3c3dc4ccf806e12cc0514ccd8a9e0642665c1790822179475d4cb9805a18cc34188471e363d142268241098a0b0c7e84cb1805a113c121853320bd13fe32c828304b913e627c85a709fd2a96366880f1ff20054552480f8cca016c366901504b90c161828f6a901b423454545438a92150a0d4c14303be06a2001c00319ed0b6e16d86990ff5198601384d10a1e203c4068f1b1ef240ca1c7c32306d5069633b827081eb053c00b4003800606946d980f5196212ec02a847f071e36e433084690ffa3c6c14d80611b6a12c40fe8daf15161b1c65c4cb18006069425d8dad1b6a1c943938db9209236da54bcfeb1ed91ffe2a984628ff702bc1604787898e1fa23b4cefd1e1518667bc8fa0800733dc0d284bb000603d46d58db5034a11fc7d088030f9201546b5904d020b36b421d8dba8203133c7b740f5834a12946d8409b9ede427428740038136069423f8db300be07cc363908f01ea015466680031c1e1fec6654003834a10fc02a8db300be1b1c847847f0cca3e843fe87ff10063c6c3c387c90ed22a5c31886190202041400182ef1ede113c66a84cf0a66334c2c59013196214d466c885d19ad333666684b11c15333602a805f0d8e11fc3328fa10ffa1ffc40187870f921da42588ccd152e343207ac0f5094a383207ac0f503e6017c02984a51c56186466740f5894a03d2686c0ab0201342e175831a99a318fc3444a979e36014c11081d103a63ec40a0837704c203ec3af8a97199a00ac6584a979516008c6a249d193a2067c54b476980be1b1c66880ab020208840e88fb10282351c01187689a1317643a34d0587c20872493c38703a920b602b904c8c3302ac54580270c321fc2363c03120e518663c2875b0202050481f409b8562026a07ac4b11c45026e0d2827708fe0ab404d80f51c1e386469b84a51c5503d604d82ad04ee069423f80f51a0a341c1bc9087094a342a07ac09b034a024407a86190ca6195c23e8e0c8c3312c4705863100a209dc23f84a51f5a383207ac2ad04ee11fc25880f5094a385c41690872096387a07ac65900a209dc23f904d0f8e1b3440088451f42129480f409b834a09dc23f809b1a0a343432c84a51a1641f47d5892681370ab413b81a508fe026c6c18d7d1afe014c32c80f51b02421c30c83770d8e424a07ac2ad01223cbc84d409b855a0694048809d013609dc23f8d091b0a38547158e0f1c32389402a8fa120ea421c3fe880306ee1f240ea825d028205146a3802b0ebe03d41d9888c9c2b09dc70a8e0d1c16015432b8e2d08d1385613b90751c4e385c70a90519f4238b67bc88452111389e029827720a2097c7d183771c5a3e847bc884521121c647134e2d8e3238b2828c7c70d9a20044228fa1203f42247114d8589620692687c5d709e9342625281a4954b0ddc0ea49278d0642243178d091fb2343a0d2d051034a41844938d6a9517009c83b49c38c72113a493c927154a068c0d08a8b203e270a42ac1a308d51f0e2a684608c33360c6be8d8500a60bbc12e87c30d9a215442286190d851d8e3b18102a0a342a43479050a1530ac482850a78b5e))) (q (ReplayFast.packedGroup 6 0x10c8d04237846e2e748e3423795e2470c57f409ba37a09dc2dd85ab16da2d94574864b23420b8401d804309ee3fb409f8e25013504fe5cb8aff15da0a04578409b96da2ba413b91a1008600ec00c803f05c208dc5b291bd1726026c09f8bbf05162fba09fc13f166a0a2c595413f95ba16ec2d584f7040a012409f8bc3163a2f545a280ab09a2123c0f18983010646ac3bc413f95ba16ec2d584f7040a0a2c58a813f1619026e56e801915f62e6c56c84d115fe2bd404d4b938c962f42574cb65237a09dc5748ba315e2470c5c98afe974709dc8de8b6515d22e8c5c991c6974709dc8de8b6515d22e745c9c63f23592ba65c98ae915da09e45784b6596da46f413b8ba517462d925d2c2770b760f8c2d5864b23420b8401d918f008613dc5d24ba38c7e1a24336843b16162e8c13d8bb8974b2e9435b4feda07246ea5d7c0411fd92d965b28ae4974b10ec3a54b6da37a2b948dc82771e5e2db41458b7a972f2ebc8e24b93972e0a1413f8b92972f2e9413d8b9696cb2d941448b7aa38f2f0c1448b96973b0a2c5ce51c597860a0c5d24baf851609fc5d751c3850e0a2c5744b9d95fe0a145ce51af8cda46ba8e0c1eb013d46fe32582e904a146f68df91bd106e2da28ded1b916da09dc13c91bca37f46e413b8b6d16f60a1c8de48378cda20da8ded1bd16c923a617788e9135546f601a91a0a37718fc35a501f8c7e407a8dcc43b171d468617091408aa7154c8d0478f8c760d043c751b78c8a0a9434548c58f6a1f8a063c8b1018e23128dac83d048146ce2428468827304e401880a29ee312647b84f999f320902044c28b03c20222712c2fd1c4946c613d80849fc30bbc32f8fe0a20f16142bd8474a12717d4113503f8c5a0a0c3414e258416081c033811a966301bc7124b1b892618cc1449092961b226c45a80c711b52b7656e8b0d023e048457d4b0d95b2048c58d4add95ba2c340928b309fdb08241028fec9d8317d48838ec11ec93da6244903e82d33da40b451af8c7e1a2a8cec6651f8512b63248037095a4672801c695200546b63368688a3573c6c3af815708950a76336829ca35319747c8429d853a1a225e8c66d17a11be601f86f897a30a4c3444af595ea12442498bd095eb2bec2468af4a34b19248d251a7895213a42a5845aa157013c85551a589d2022a8d1c04f08d546861b48192a33f19248cec4e908bd466e1778a52a32b46547d45063893a418a8ccc04b03ba02028cbc4d5092211328cac7bb0ef604625cdcb9b008600dc5744b9b95ea00d45cd516b8bde45aa80cc04b03ba40628c9c66d04e146462b4839e9053177c20988289ad719e40378d6aa31f0d7c127518d818e084a8c5c5c721d50726782803922a9070e0e181c9002d46262f682010b8e1d928c3c5710a56164237cc36922c11bde37b86f90c5146162f690d51b92181275ec07902591a8e35186a11d79460e21885fb039608c28c0c6250c3a1c0a8bfc5c722d145f621881b7045945ee2fd81b9045d45e62fd81b9046145de21881c7045945d62e391691e2a18128b9c5c722d245c678a860690771e3441d516f80fa04b28b6c0e1043d45ae11387a78f4e18128b4c401017e084a8b3c26307413af675e8682a2cb10643a551238bce448a8aac5e722a9458e62d8e31050638428b0c64f04a9455e2f39156a2bf167c263853882f705ec81251438822450a7b1c5c31e5a3d8a77bc5f31ded45763868edca2b7207c76290e2a2b3176c76b515782f2455620c8eba89db106478284ed03292aae06f82188fb71bbc3798aaa8fa71f6c3e9513d8bb244f28a9c5c51e054546297814ea29f10ac18d514d881a1d5c619514b880e0f2c21e514980ce09b28a3c0c7059d45162b78eed0739445e88b88729d93109c764417d82fa005a1a5c3fb04720edc1a5514382f2085a8a0c64b04a143de0a890f6a27f1d5c3a58f1d2173191c85c86b4a27b1d5c78e48878e1e0c7c44387528dbb1b74298513b880e10f289cc8631da144de39590db0ea544d6035826ca267192c12744d989b21674300513187b20d12897c40b087944b62e08600a257093c894c64f0c961d3a893c0df1e1d449615b82cea247106478e51218b9e3d8a88fc419043544761ea8346a23717dc30a51198fb2219a88bc8170a7544561338fb2a1fb17c487e511390f2438a888c8230ab943562f690d4a21f04cc05b510d8a4a1c3429d887b0ea5442e2f98ebf1def109c87e40d98be6109c3868ef721c5033e06c80cf002d442632484608ee31dc443b51078bea4352882c5db1d75440e296814ea203206c3ec834aa1ff1e9440d50fd8e1a1d4a87dc8730e7943e678285e705ca3c7287bc6e106dd43d60c0836ea1e7172c78150f18bf23b3a877c4270ea63b0411350ed8cea11d2875c15d042143a63118686a1cf21fc7628f02a1cb172c376873ca1c71bb47684187830e3aea870c6a51321437e77a873ca1bb1cac86dc76f110143662ed9022a1af1c4c3a950d588421c3c3a9482390462212869c64f049d202643a880909b1037606e821c8f2f1e7c3cb50d18a9e1c02867c03f0499432e0cb8707073d145e09d8319062e145428b90cf1422432486550cf8632145c34750cd8c8a093a786c5db1e19432e8658d8914662acc4c380c71985432e205840d0d6e28cc5598987159a031c3528ce4a1931a045534d898bb6) (q (ReplayFast.packedGroup 6 0x1c4c1bf8feca53719141294ef59dea43f23b9c7731dc146f61fe85cd02ca0842196c41f2379052e0a5832ca5331e7c1084d458086351294bc6410dfd1dce43b877321d5494e0078013013d492e01d8db09b9b492c6e64b2b8826494c21e4a9d8e1e2a721b9cb2b06e54a56005818ca527104c933874ea523104c37b836f007e0db2947c011001603aa946c5f5084e0892945c4130df6177c3a752898062428a849c42721254a1e2ee84fd0b6a15525ead17d05fa2f52942c03709f14a0e93c803506d54a0623f905ea4ff101c2159222a4fb0a04635527b854a0dc27ddc2bd01a64252433c6470d651f863f088668e3719dc38d473b9f761cea93cc36b24d2094293bc64b0d653e5e39a8f96a4eb18fc34492738c461aca938c1c70382005a193c733064d3d2e2ee8f4a9883312c620827d187d49be0058114a4db003404f5253a4a64312935d2310062004407341838bca10440c151698f3e45a28efc2570735079e3d5879903cd1aee0c38411040a179466587ef0d76477c8d7487da4d221f41b550cb8bea109c7618ebf219549a61b5864f06dd46fe19191bea4cf0db432591e6a4cb100c87247ada3ba0fe2093c7ad024d498e44287af1961073e03281cea4c30eec03c81e8a4bf017404f525d899e417a92dc42d0465444e0af9112a37317ec0e582349da319d438b4c658e2214940d3855c8ec31d840434c5f9da246e23c4c0bf0f11314e62f8c53050e319292cd239034a0e7a92bc79d084a3b0c8eb5227a44e310c6de82831b9949560cb81e6a4a70d848aa52518a4a1d362f9874c8f2f1e5c0f4524d8b9a4932927c04d04bd49360af8210a49709f46de524983764452923c42d087949161f3843ca48700441365241880a2efa91fc70d21dd3b662028ed8a47b16a48d74a9d8e1a2a7291dc483190d48e6191839aa46f08c40328232a46b027c9188033042d48ce2d68230a46300c404f522f81f23072906d20d18d548b63348716a227101476c87a5222548ae7e4805f013d1e265e88789024d48a6914828504fe36aa914cc4104f230fa913d227050209fc62552279b860a2c6205225884a43f2909c2592425488e3ac843ca4430d4c1fc521f864a0fe2829c05d20a5487671e8c6b050a384a90dc2871b55486612c83af18bd485e02f81d4a42b01840d25213876236f2908c5cf09a61cfa907c00b04d9483662e827d1941482e0ea9209864a05141b5469d8b761a72903c18106e148160fa8230a19740048658224a40716942da84fca40316fc76b51d78bea475a83cc1b520f147fe02e80a2a3fb06c488151fb863a1f9a8f4c423044d45b608791e88307060c8b651f9875e47e28e1c0f90846470a8fcc2591b793b4677d8ed0a3ef450c8fac233015a47428f9c06b04e147c637e836ea3df3c5c35451ed82e2060c00b51eb838608c28f4c10d002d479e1b6836f23cb00fc12851e389fa12a427d51e1864a005a8efc171002d477625f84c10581476675d91d90439476e01d8d80a3b300e40754327864e0fe28ebc0f9044d4756310861d0e35474e42787b6a3a308c411991cf80ca04528e6c03d08c5472e00a81d4a39314746f951c780c209b28e2c34d07f1470e2f98226a37f10c41fc4d0d807634320c3c411030d46f60d385f3044946ee2da84f4a373174c8b451b38dd220fa8d7c4111d753af60618ebc8353015c0d4515f8902415a330c4810cc138ae1478e2a9727121c5c94fe180a63f8281fc659207d165e2cb915ea32b00948ca51a78b8214ea7d5c6791f55409e02a90269f5b121c7d6480d891a203235dc00d0d752e6e2f58edc8c7718ec5cd4f718c863dc28cfc04f2365466600e9198a1df17d487750f9882e43e2875c3fd21d5046600d8118a093190c82450ab851242aa825c0252095249e0a589269fc700f47f150d78802435a800c5f520013fb62108fec97a310145e84b458c9e2d1282fc02d20bd463e14c91aea17f016c85f518d8c9e463a4e1c02b1385431e02f90c681bb105406e41878bc2061a3e1c0410f850b9e01d82e69c4f0a84713509b80da426a7ebc0591fad45962168fe88fdf08143f746db8816086a174c64b05d10d5e1ab86da8fff19343ff4d37808634da89ec40d227943162f3916485570aac8624eed80de3bb27dcc0431f7144c62169178a1ef44c416550d78ba24632860c5c707fa181478a918aa07308740e480eaa003109c3a94ff5880a174c3cf8ec5042243dc7684fed8be2435a7eac5cd22d12efe2e88bbe9f2b17b430248718bd621c23a6c74d0449389611387ad0255382e208821a82d302ac0118168996317cc0d0822497df18146e4875297ab06dc218839a97a3174c1094bc38bca08720cac6af03292efe060821289df00d415191a085d300ec17482548707138427785bc87030e0c1ea83808db7051c36d44ff809a13fa5dccf1b1e8a32c23ffc0410ffd2e96016863d089d2bb6104820b15d92e8e3239000973b184c3ac4b9b8682090a5cbc649234d2e4e02d8fac96db0bbc1be8a4496cb002c23c4b458542463a59acfef08f12cae150836e963b3e5412e4b1580ca076208dc06502352bfe02d8afe90cb016c4324b0d805a18f4120429385262b6257acaf503c63f543dd4aff8cca3fd257dc63d21812bd631e8e0a8f231ecc3c881ac95db00ec00b4ae98c62113256ec495233d2b6601d91be8b57) (ReplayFast.packedGroup 6 0x2d8a002c37903c20014415882d17c5001639987c50f8e1e543bd8005010e155c010871f17bd2c4e39993388cf70a8c61882a507e60fb41cd82770ca619ec5d88aef16aa2eac5db848b16261ddc7bc8ff0962707842458119010e2c4c00e82df167e1be4998467b854630c415282770cf619bc6018b0916c62fac245882d03c21f1c3bd8b258232021c3938b25003a304c16f86f9169919ee1518c31054a0fcc1f6839b0cf62d0c1bc8ae316be1c645ad848b0c3a194c39987310aae11ac3fe8f1b0e4e2d8437e854b0a662d643188f4e9687194c15282a304ee097c3e287c70f2a1dec40087190aae4d3c5f18b5b15f23f0c0f08b43000a11fc248934d179d4d3e151827708d611fc570848b16be4cac7e190990a9a2d1a570c47f054609dc5808ae309063f0c57b8ae1269b153484c4a498e1a29229a5cb0917d612145ef534995de2eac2428ba8a45b1ccc91653478a9e1bf29a1d34317964d163938c12a6871c94996534197ee2f063928bc0a67f1c945dd533d8ca21f0a5e6cbcd0e4a305a99dc56b18c12f4e5e98487091a2f3a5e9cbe109062f4a99cc717176d1b3e33886cea66f187438a53358e6a1ccc3288628a6671c8c60053318e4e2ed2997c6570cb22eaa996c72117914cae5f18bd7090a2c02994c6310c5e2f7239ec40d0e790a4603080350522028a0c9c18d2296064a993c8eb0d4a2372992c40b042d000624084cf0c6a11a4000844c8d531a4c16486a8a14317748508554963b196458e4dab98820a241418daa9f2b17047ca53238bf210b4118486f8c7a21ba925c35f24951ed63da904ca43b487413f827918b94a5602e80a0820702ac1778102a3b70a948ed51b1803e46c28f5c2df1a6d476e16f91da9f3f19947cf4dbd8cba1d726d6cdad1b7a09ec6214245805a09122f0c40b0bc128de51b86a5156d386e70d88d90a06237270dc5090a0e2a8a708ce1118b631cc13c8c669c23386c142827f1c21386e70d827b1c7521be4378450a25b004c94a50f5880e4bec21e4749881a1d22658c42d23d51ea60cf841f0f4d1cf63ab874a8e73176c10f45cfa1d61ea4658437f863e0dfa29bc323078643d21e9c6ed0b9e14942f5912d105e20c440a8ec50a6e1cf439c83d309961fa2990c66b08e94c7e2e3889aa0671aac819531d8bd6181288bd0f30dea445a98dc06723254c662128bee98cb17cc6324229883e08a2944c13725114c5e2059246a3fb05bc8fe463b805218ea14ec6410539462e1fe918aa62b007c6d942f385060bca20ec283083944fe2ec913e954b019455250f787f643da886c5f12219221e2108886a28b01b48a2523d840a0d7491e8c548eab17b43aa8604a6270db483b836aa623100c39e530f802a0632986c40104254c2e1ee839e9b0b05b46c253098a960dba983c0f925a53bee77d9120a60b01ac7d851e981f247a2981c0110016039a980c6790c514bfe24988a8997713cc65d52fd88261d3a97dc3e707ba0db297cc015001e03aa97bc4d519814bd60a4818ca5e7179c3a752f1897a115431452ef81660fe2192c00f064a05d493c52eda30a228a8dfc207237d47b68f68eba9b0b14bc6c252eb9b9637ac1458c48a073179c78280ad20713f6e791836c8d73191c7ed86b8a5d3479c31286fca5cf1904322836ca5cb190c23052e3a30a2262970c4130dee1d3a5f7c5ed17dd4b7e0cb87a6a39b108c3d3493f818224fa06dc0db002d430e32590c29b0b0c946c251c59bd637bc3938dca9b9b37346d64e39902a14da707c5c50b8e17044c64e098ffe0db267cc64908b532ee32491cc98b333e46e581211975306662c8c191982047c6244c198242048c60c4caf80c600d40514c5999fa32bc0928c1c8f4f17bc3d38224928b030c05f894498ab0d648e24c5398b2382462a827d0512314a704cc5905160a046294c5598aa0a0c7044c5998b2383c13c828518a5383e71c827b18e1316670c8e0f04fe316296ec6250a614b6e032806724714b668f083f8a5af15ac2c352d58c4a187437e4bc381be2f0a969c42322d54b4632f8fc2a59f17142e185c115714b362d2814ea4d30dbc36b91f1a4d247c2965c80b0c11472e00891caa593004c0058192845317cc0d382288fa71f4c1a352c79a6e44cc38284f8a58b06840f38cb0a58706ec13383a0a5831c148678216a57f193c37f4af580422bd22f0c5e1043949b603281d0962b192c12a411182222c520e7c111039d044e02e926d022549be006926ea57b003400581129a33494c90b4d11806a027a088c01500260442683cd111a0e09f468c52b5a2aa05ac95a917ca57709b48e3806b03fd4ade2f28177256d436e86d872ca2770f2489d51eb8bf647aa8ebc42523ad4ae611c8dbaa29f453c21e52b781c2086295ac1c922d93dfe33a8f7ea5670adc1fd83daa4c7109c93190fc8bfb17f42de46cb8d9619ea958d1550392064220bc429078a10f219bc7cb07b60cdc1664195882e0652957c5830a3d4aae2ee84fd255613ea956c64b0d61477e388872a85e30f6418e91df05e14aae229851e868b0c7c1a241af894202820d5d1790e3103a600a80e8800f06bc00381aaa55300c4074437f83460dfa953c329073d1dce2e98772a54b3afc87e52a39b9637bc19e8db28de3147466046e78dce1bc430d52a18cd618a294fc5250a7146e621891b8a53b147c6f7437f8842)))) (q (q (ReplayFast.packedGroup 6 0x142dc85a90b5647ac27d4b4d86f624043988b9d180d0dee21f84930e621b2c99a8b4d0e4a1c841bd835f17ea2e7460a4b4d8b6216a439a85b907ee19447bf873117ee2e7460b46cb8e662cfc3658bde967f1c943908bbb06be2f72571c43f15ee19442d885a90e6a16e41fb8f7f16122404580847f2132152c3908b06887f1cd41fa85b90e660fdc2d883ed0b520fcc21f8491169a2c4c7bf86290ce22cfc036806900c62b8c1d2830715be2bbc5848b6d16092cfe21f8491169a2c4c23f848d167e2bbc39a85b10b5216e41fb8f7f16122bf400283ed07e63d0c57183a506fa1a044fb4b3f800a2cfa5a6c43f092211fc5a5c64f0c96187431883751b5e011c036806f00c62b8c5778b03160e2b7c32c86c5160a1a4c177861b168f1ef4584461b8da20df430d8b438f92098221fc90108fe10fc58080631b5e0014480843f160211fc0318b3f806a32bc1fa85b907e616dc1288fd3207a053c00b80cf221d24063228042887f123c23f800517e224043de8c031e862d7c59f8f1917620df43628b4300d211dc21f800507ea16e41f685a9026a19ec28d851f09fa15ec01d82df1f6e48f41e74b43966e2ec41fa83ed17fe0c1c1778a44967f1ef41f683f31e6a0e92480c47f1e862f14002873307da1cc41f98b5f03c22cfc5d8839b04fe0de4480871d18061c8c3868c0113ea193c2bb86fc967f3c648c88eec964b012c0f0871e96472e1c3938b6e962f00840804b138e6a1ccc980484d909a46cc3534005851a0012570c56d12531ccc8234005854200123f2c35f176a1ef43908bb68f7b1ccc365471d8e663b42367c35f160d1b2e33a85690e29186631884911e9d11ae3908dfa88c71cd4367419b83361d7a1afc7330e620d7c95f43698e661c5438b855706ee0da2002c005054a2df2081c04d023e040a1b4d0851f3d091e2b6871480871cd439992a0800b2dbc00282a300860da4577824715ed0ef601d82df06e704c438e424785460dcc57c856b08d61ccc12343738cb209dc241905086d3010c5b7800504ee1ccc39887250e4e0dcc32786fd257e14cc1b48463077a13cc2488f4f0fe21fe4366877d0c3215b438c871506ee194c33a924f175518665db8b4d009a078c38f44f38e6a16e41fb85b10b522f7c7bf8bce88c718c4316867b17b10ef6245804f04ee00140218b6f0e4a1c9c1b987330e624afc1b4864f0dfa14cc1de8b3f175200740f190451e9d0ef6245804f0e4a09dc1de8657179a15b47ef8718877b14cc13b87310eb215cc1de83770e322e321decff90f823c6c7a78b7286e71ccc3989329182630545da856d20b2013438a8c0f0cea2fa47d68b9d17e9010e5b780430ca21ef499840438d960ef499a865116de1ccc39887e50cde046413b83e507e6010c1b98fb905be13cc30c892903b6078c2318f69161d24a624590088c33006c00e8b0e89e71c9c607446389161c9c5fa8b4b0952078c49440438ca2010c2a68463213212a4279872717e913ce2458619108a1c9c6078f69207e2c8c2798c0a8fcb2dbc39293450ca21ef6399873102311b2e3288b6f0e661cc408c82a30e4e2c1a2a9c0430aa50ef632882a316de1cd42dc83f70b6216a41de8af91efe11ae3928b08877b0ef4235867b17c911ae1de8b6f0ca21cd42dc83f70b6216a47bf867b0e4a37ea1dec005077a09dc5b793350ca600145d5804d0e4a2fac23588450d9a097c1bb8ff688d740fc23f87272132152c5f443bd80da15ac24b847686f71cc43908bc90a964b5218ac01b024a0212124c7311739091e33a8714800b0a8c13b873307da0fcc1cd82a5000a2bcc5d38bc516ae19641248bcb062a091c5dd908906f63b445de437b8cb2013442288490d9a3de43bd8ff908d6068c38f424785462bcc1528bc5062a013439a85b907ee16c42d486511efe2ef482b82a315e60a945e2831504ee1ccc39883bd17920dec12392be877b1964317868286f73ee41f2873107e61be42a59268862b12442458bbb177a19d499a4249854600145798ba7009a2d5c1528bc504ee0f941f98fc50f8e1dec124831508fe12442458bbb177a4cf47dc930921310c563908bc90df22d0400e908c84930a940028bc5174e09dc5ab8fc50f823c6c1518af305c20b7c5e38b1704922eec18a847f2132152c99643158c5a2e9c5ab8fc50d9a211432c86828493006c3169196800f13542264005854a0a8c13b87350e66001438387bd15c22ec45af804d06f6198c80381e10f8a1f1c3ca877b062a2f5c010808708fe4cac1de832f0d961f9412480070c511f968b093328d97002c01f8b4720d63f0a1ded0070f8a1f941bd83bc862b0a9439987310ca21c8c60081198a961bf2003c2a51762013413b82df06120c5458f801b0232020423f811f166e1b2c08b8069044211dc2ab800695c31c94002467b8e6a1cc433d46c58e6a1b123dec2a505461c94580467b85c249da002c2a507e60fb41cd82a304ee1ccc002867b1da22c2233dc7330cf63b445db467b809a19ec33a8c0316c620b40f087c70ef61c7c5ef8b2508fe42642a593448e3f1244854467b8e6a1ccc314864f0cf61ef49a2467b8e661ef46014005854a0fcc1f6839b054609dc399867b266a00149a5934926561c7c997855715c2122c2488bce95c30a8c5708af8800b30c439980050e2e2c22002cb43000a2c4a5a1c7330e2e) (q (ReplayFast.packedGroup 6 0xfdc280843f019e075c5eb8bb1004218d4267804d089a1fc43fc877d0556021413f8bc506be30043628bff08c6197c1bd4463966e2ec41fa83ed0cc22ffa1bdcbd70c6a0dec5ff86930eba1b443de8c0286f70c0423142ab965e240401383f70a0210fc0918125166e0ef458f41d783ae1b2c59741d787ee02945978027019e2c5c78d8847207e075c14587e5174d075e05283f7099e140421f8005141102965978901004e0fdc280843f019e001439a8733014a075c5ec8bfd00421344590803b0556302433886290c9e302c1bd8bb3050601341de82df1672093409180850ef23c6c4e1872716920d745e3437b83ae2cbc1558c09000a01bc7be42ab83ae2cbc4808bfd06f60aac5d9437b83ae0fdc0528bd909a22c84597890117fa009c0108501087e033c1418f6b077a2ce2052c3f70a0210fc0528b4d17b10296597890107ee140421f84f3004e00841fb8f6f0fe21b340eb80a5165e009c1bd8bb30cb2013412f83770e1e1c746fd437b965e0aae589864f16c10296597802707ee140421f828b169a2f1c1af8b60804f0294013890115f20aac1618bcf0c8a0fdc280843f019e00145a68d0d17ca2c6431a84cf000e1fd442787350e66406c5f386670c5102960138b7707ee140421f837b0d1602945a68b0283af0fdc28081d6814b009c358803507ee140421f80cf000a0fb41f984a5074602943678fd31e3213445a98a8916d60df45c646cf800a2e0456c8b108d170dec1fb8501087e13ce5a68bfc86f70dec5be8b73006a00141f683f309e63c64052c063094a0e8c0528fd303fa0e7a33bc1fd014913ce1fb84cf16d60fdc280843f000a13cc1408a0889e7018c01a8005094a02940fe8b6e86f70dec39a873316022c1433886290c9e2c1c3908b4686f70fdc06780050d2613cc5808af70c5a1954267837b15b6203454587f10fea213c40886a716ba2b7c33b8aef05fa2cc233bc2810eba2bcc37186ce86f70fdc57b84cf0d7a140421f800507ea0fb468683bd0c3a193c56f8b0706f611f40378aef0cc30c1c8cd437b8ad20dea279c6770cc200d4002825105be009c2798035000a0944161862d00c60fdc267901b10a21fdc545810100562c3c252903c8cc300d41fb8693019e00145eb8635099e19dc1288d0d0586198458f467780c6187483743f787ee1a2c33b890116f920e602f91c08cef0fdc33b868b804e1a2a33bc67707ee1b141248c108cf70a0c0268b1c8cef0fdc41c8b2f149e195406780050cee12745b7828b140119de33d862d019e2bcc57e88470d061c9c3928677160d2bf657b867b0c5a033c0028f1b000e2b6c5a58d0c90732cbc41c87bd15f920e61af867d049220e2597c02716ed293e0138b6d027a12dc01a86bd019e00141fa83ed052247fc5d58b2f060e0bbc5274b6d800a2cfa5a5c49d16952d8660587210f7a37ea33dc67b0492303259fc4a1027a32ba358cbd90c9613ce59f84f287ef009c5f0890117e21ac40138be112022fc439a85b907ee16c42d4864f1efe0d7c9a046b197ea1c843de8bf68cc347bc0034027804e23a45bc41d7887e2d3202ac05502421982013c8e9087e2acc474843f16e6119401380cf16c22d3455384bd000a16a42688b2100760b7c0eb8137049a3b5c07640278e6a1ccc32286290c8a033c00287350e661cc433686b116c22ecc7d087fd1e363434590802709a2112c22685330c721bf46054b61899e2aca5aec4d30242143a5adc05521152c260278b0896b30404783865721112d5e2bf875917f5075e16f813703ad001e0138006969b1cd439892ac96673de432b919e965b013c00e8b0983c6021a474c249172119de145828116d6193c39a873311d22c2433b862895fb092460b49f3a4a60642474c4b7027a0a4246bc03f20e520e6603872118291efe13f90068d1709245f640cf969a033a27bc6670d1513d63988758887f00142dc85a909ee2b6427a40cf819e2df21bdc7211611033e1bd80cf16ee122c57343a59f162bf42458be0819f0dec23f8005006a033c1d2929b1a8a10fc5f18bd316be018402f8b5b16ae2eaa21fc37b000a0e946a28035253610fc067805f00c204f43df848316f91efe23f83ed07e62f5c5d48b591fe627cc5dd43a587da033c02e85b100be08d4030837b08fe00141fa83f30b6e1efc5b08b63087e191446b8839074a15c41838b2d09022ccc5d68b5d11d22fca596c3f507da0c1c2d8823517522cb45ac88e917b52d8e5aa8f46887f2f4c21f4b618f7e0dec5b086450ca22f4c5f14b6186f613bc3df803508fe00142dc85a904a20b7c27d8f4717a61a3c5f147bf88fe00143df8b5f827a029a3dfc37b0f7e2d7c5a68be296bf033c02f837b16b601845d5800516af0fb41f989f303fa2ef24f9c3a705020de41cd89f28f7f033c0ed832f00be01845ab848316c20e9c5b187bf07ca0fcc5af8b5896c70f941f98ba916bf07e45af47bf86f20a043df882c96c30f941f981fd03f22eec5afcfd906dd2d5e5be8b4d88fe00143474ae397c610fe5eb848117e1033e002847f006a028c21f8015014a0f941f9903d03fa2b8c067887d04992b8e002803508fe16e41fa80a3221e10fe002803508fe0fcc2db843e86f711fc00283f50b720fcc2db837b15c600d46578063026e04cc05b843f802e3f4c81e814e86f710fc480847f06f62f5c7a38b4d16ab) (ReplayFast.packedGroup 6 0x1e2669b90c309f11c761b88d37250d029631e8b490fe6029238bc06908ed1bfe6f88d010246313a375c5c10c0905a676c816917a114562eb85150c291a5e31c8b0d04861bac351466f8ce60bfc345826e8b6f1a5c05884c28b53123c92e441d8096078404043f78cb20134142801f07ee097c20e83b3010d10763198cd70ef10fde0268633050a007c3e087c71e8a1dec12183b9010d0dce172837287eb013420e8bda87db048c7c843698a9a16321a0c03f1af90cfe1468d6a84930a8c59f41198cca016c8af83f681eb2e445e7834101ea0cfc124836926760da41f683f307361c741fa81190b522fdc2468bde8b5316a42468bc08b53046499f43f586d20fb41f9839b0e3a4d0a1d2c54d1ea10da61f983a50cfa2b8c7ec803707da420c1cd93430e661cc43ac87170e3218742b98f82867f03d41a0867d179e2e44002833f056a13d45a080050c262de45b58b6716de18cc3928b8d07462ddc5c983690cde2e1219fc33f179e0d0407a8b410b620fb41f98b6b16de08cc1fa8997110a109c2fa87af044a065c5f043f5979e0d0407a8b41067e16c41f68b6b16de08cc5e29001132d0cfe5e7834101ea2d0433e80050e620cfc15a8a0307ea27fc2e28b6b15ce2d9c5b7804d0c662f1498c8b1c87eb2f3c1a080f5168219f4002833f056a03c42d883ed16d62b9c5b78bc521de2e344cb81ab0462240c2b6872703c616345c3854f16750cfe02e807101e22f3c1a080f5168204cc817800507e60f941b585a90e622d9c5b78ebb16760cec53989e912de230c1898789144103d607a8bcf14de2f3c1fa80f517220d042db833f0dfe2b849a146ff800a0fcc1f2836b03fe2d4c48d8ae703ba2cea2dbc00507e60f941b58f350cfa1ccc39882490dfe046459143f581ea2e445e783411e6a19f4002873307ca1cc41f985b707ea0db483b82490a9e1bf4591c6471f7e00145bb8b6715ce2dcc5bc8b81003e2d622dbc061052e40f21facbcf06821cc48688b2281eb03d45c88bcf06823cd433e83f504920e921fac3ed07e6018414b81a503e641545af8ae281eb2e445e783411e6a19f41fa85b907e616dc17e82491742018414b9289207a29bc05b80f515c52e861d2867d000a3efc18789fa94df00141f283f300c20a5c81e836b14de2dbc5b3833b167503d682a803701e92e662928b958b96445a5bec03708b906960d2839f04d92d2600f804b010d2d060028b4916822e625a4c005050e0a045ca430986120c340514b41850e09f45d34b3d950e289c3528a7686832df45e7868f0532091c5a4922d170e2e343918b6e867f00141a08b9917420cfc59e43419f120cf41a08b4097c718fc359429f80c20a7c81e4be187363f425eed04b0fe60c525edc04d23612f5e002828305122e525e9c1371fe5046639987310c9a04625e7c43b17212b8e5e98ae2979b1bcc1214bcb8cd21c525e4c2ad16bd091e39983ed07e60e741cd8669048d2d26002873307ca1cc41f9864116924a5a5e3c03300be07ac0504bc587da0fcc383839d1eed083e0af820e81b702ac81340d181a2036a5dec0d72085196e6b78c4303ba34e231ac65b0c692eee0078fc6976f140c5534bb58646432a403c817100d2ece37685cb22192bd61428af4975b16a42d88614975748149234b6388522d8a5d4c3bf1ea52e766e28dff05de34024a9c5ed12a5240648090d496db10049264b63877e40725b0c0791c492d76906827b0512393a56dcadb1b75249e49383f896af45a44184b558bde45d25a6c5ed22e92d2e3ac8c328fd3121c2498c7a8b2f14940af85970fd12d269a3836a95bf2b7c8c54b37990a2cdc64847bd82161ef25a3c4d1099e33125a1cb43168e3adc3918e6a968f1c843938e6e968739b475c87251d692ce67038df90e42381259bc48319412cbe862854f22a92c9e6eb92f71bd92c865a188028c07171c3014b1f9bc2120c6f54797a49a057c3cb46038c063c548c54b19877e10f2589c5cd16231bcc76f4b0fa37a43fc29d4b098eb237f2582c419043d2bde2038af695571794555436f88260dba57ec70d1de6400257cc40707960c648a583e7062e49e257bc323077e0dba579c323077e10a41cd4adf9e2a182256dcc5104f6371a544d2291b59293e4188ec521e5254e28386069203372430048ff885a42ca466c43322f121be32f8db690ab00b443747e58eb237ca3dec43304651cf641e904c8e6b124491d46d19df6435a367c40706460efc7fa46cb89a6376a362c4050f3e3b149088bd08a6b14d422846b189721a3a345c38920b9198630e86230d69196e0b0815d12ad18d64f6895302be23fa287c061207513ce08f808088c70124091849301090dee025837a889f1b347bc885504bd10fe027801f1f310fde319868286f7007c0f08285010d0d7e055811f204d0aae00e827f0f7e233458441d78df614da0d5d0f10355033e32387411f69001e31a8006814b00b422740278bb21cf2002c8e9004e00143988b6316aa2d5c8564005800a009c2d58b81004e0294280800523d62d54856857f0e621d6459384d3156502962808b63004f033c00283f70a0210fc0138b2f120202940eb867900de2c4c315864f1efa3cd423e85690afa0aac36584cf162e1fd44088a050a1e01e449542ab97ae30045ff8c030042133c22686930cb61b443fb882483af02945978901004e))) (q (q (ReplayFast.packedGroup 6 0xb741848537238d00a64268dd1003a37dc224833f0052379c4268dd1003a37dc6a08fd90a96313c84c848b165a23146dc433f8052379c4268dd1003a37dc6a0847f0962313c145804f07322cb2014c84d1ba200746fb8497005236e484c854b08910cee99d8d78805321346e8801d1bee00a42858c4e80530cec4268dd1003a37dc19f8dc500520fda19fc4971e690cee4268dd1003a37dc6a08b8b0cae196432a8de71b8a37fc24b833f21363bb484f82ff1b7235e42ab8c4f1e521f8c02581dd02860ddc3c8425d8cae0cec6f34103858637ec7ee8e06807b07ac11f8d00805311fc00e8df704fa095c026848b0926379c6f88029001a002c01e9063198e040c3d986cd04ba0bac7858b9c8207350431d8fa91c062e5c6fd402997162e3456e8dfb00520b0c1648cc720ea13ac09d861d215e4a3c7a68547211e11ea014cadd1bf600746fb827d1a8200a412b8b8b171a2d443d987b70d9a213c12e82eb07da37fc5ce87350206131430e845e87db19c436484750c3e15945f3433b8cb219546e28dff00de0b1e14a8f7c845737c45ad8d0083533cd46e24131822a08ac9774103892a0dd2040cf351bcd0076257801d214a313a00ecd410262040c6f884af1a021a3c091801d009209dc15782a5053237446dc8dc507ea0cec040877903523d146bc82431f96185c6f3823f89120fb2081c4af1a0241ec85b8cc71ba2008c3588c4f07ea040c13b82a5053236e419d823e820741ec6638643209213dc807866d1bfe379c6e2827f020508fe6e28d01009241ec66384f30ef21ddc7a286cd047e090c7d482c30c2e37ec12e91a5173904c609880671b8a14b416342f3895e1a3a098c131058f36e425782a50d1d04c66a08131202e3712098c2c7189e09ec2558de709323b5485e849f0aae37fc6f8865f05e604c466384d31bf6407c1578dd11f8619ee2b58d7889570b1c627827b0052190c5c58b8d0cf637c409a907b0956331c3468dfb1f521ecc36690bf05d6147c08a860d001a2f9a346c4ab026a3d2233dc2c7189e09ec1798489023a04c45ed91a9198e1de46ff8f450602400c7d48dfa8a5b0b1c627827b003e190c00580651af212bc77c8fef08c23504701853303ba050c3c742f383d637dc1638c4f04f60bcc1578dd10a5a11fc2448de71daa42f477c856b0aae37fc6a092d11af114b60f58df705e60abc6e882c7189e007c026827b07ea021c3bb8f79200a13c67d08de687eb078c77c8d4085e707ac6fb84af03d637dc1638c4f04f60bcc3218b8b171a22a40928cc7007a02b4278846108be005c271852d0b7a3d7c76a8de7101e1ecc77c854b1a8218ec70142f38c8612243468de6858f017409982b1199d07ae1fa8cc7007a04c41638c4f00ba07ac23f86e283d70174098803d04fa19643198683108e21147a286cd1c1a379c24d80a301420ab46e887e31b6e07aa163c3f5198e04c40568fe31bf609f431980f11712007c249903f0cf6211c42282eb1e8a1b345a88243058e0b141798b931bce01a47d243f581e22e244088c4f009a124c0928b1b07e9204602e813309622042426c43b1c0d204601b86e381460ab46e8850b9fb211263938e0283d735040f58d7886cb09dc224850b1c064634869836506aa374494186c38516313a285c6550c621b8c4124449a162433c701835d0e4e3742000c4cf0d26195424686310a160004080905f08921ff40158db9109a35048588e028a171a4c3f887f510a6213c40886c30d4e142c21285c517dd2fee84f8dff1ba20a5c1438db9006a13bc6fd84b1096e37746f884cf0e4e380c8588db106ca0d546a0928300560b0c0808f170e692fde7038bf5887637425f9cbdd15ea2fc666387f31a812fb6005847690c7171437788631e052fae20c92f297d30f1c38c4be788be11845f2c4e709b615042de45898b7a423c30685889753003c00581d4973f00d470f46678cce46da269c4d30c6e3ea48e986a882070bbc0818fcd217d0cfe002833e841f17341074341800a0d02589c165162514d60158534964b0a2c59247358c5a406a1d5c48d0e690dfe1d5837e907300cc41c450f88522ea214fc4bb053d075e20981d685370a6c28746b185621ac25adc48716b5091631e8244844717d411145b7800a360a272c4e50b6d1286250906495d7001457543d5800a2e7a19bc3fb066d0bc61ea82f097c300ac8d54bdf881a44fa5e7c41123d92bee1428afa978b00147154bc1800a31525d3c50914012e863048b87a21620ba5c2ce0105de340a5c1cee51b892da62f6917096532da459482ef17052e066eb87351bd52bbe13e8aee96f317bc7b24b778bde1714302420d817e0832582c5e716092dce2a0901096df123470a4b6b9b5631046e1827b1b692d9e3918dd296b3047c6284b5387ba0e6a5a4c50911c52d0699388b8924f10b42fc9237264645941038731081a44f43ab843d05ae249a59fc1a7075a1c4420f8ed28b3f135c2cf85388a2b17e428a4b3b88663fa215fc2bf20652c8e2848608963b06843d34b0f8866042c1164ae38de64432095c83b02552b8620585db1b1229bc75d4a738bd61baa537d3230fe64592510c5f91fd23b1c11841e783ce08924ffc5cd02ca2c3a4cbc1a124a125be2478bdc871b0e348e3491b803e09ec02691b504bd230e33486df0c511fce05680391d8d08ce11983dd0439) (ReplayFast.packedGroup 6 0x36e400e8ddd08fe12146f3866b236d020e00f8dc504fe013400e8ddd0042020c3f887f91ef21df4043808503b6078408e80cb1af23f2c6f38f9f0aae2a92041c0831bce02947e58d78814b022c6dc801f1b8a09fc026801d1bba0de46db825b0cbe0bac6ff90031bf6001c8ed8cc68107022c6dc801f1b8a09fc026801d1bba00845c58b8d105642fc7fc8d7905d60ddc05288030efa020c04380851a82076c08e803f028a1f3c70186391e9e14cc0c8835306c60324065c08b1b72007c6e2827f009a01c437f80db096a199a064c0650262073a052c01f1f423712045c01f1b8a09fc026801d1bba008431e80a515ea350406487790eee3c6c7a28f79161a090c82682c306620ce40658df10116127c278408b9c061904161801d1bba417c2628ba51ef21b3400f8dc50c7a2e2468080db011637ec00382c50d42331c09d928f1e82379c33290bf1f3e1d7417685250fd61b5206dcdc51bfe2e7480940cb803a377482f84c5003e3714026802117ba16a46638dfb007240d41b98dff1ed63402064c01f1b8a013400e8ddd014a2bd46a0827f004201c41bd80851af204740648df117e61bfa064c01d1bba18f425a80c9048641341978e031d9a153c8c040c98f761fdc3dc905e814b007c6e2827f003a3774010847f090a123c6f38df10cd63f2c6bc8ecd1c0641343dd877b1c0e1074044c613023a147a00fc299003d020e2428b2c803f3cbc00f8d41003a37740528c4f1be2123c06d80891ba22bec6dc80cb0056405c8ed8d01198e012405584d101061de43bf8be10191036e80b86fe811302946278cef1af2012c00e8ddd091e032c00f8d410056020c3bc8f1b13860222065c0a5189e007c6a081e303ba37446778d78814b00746ee801f1a8200ac5c585b700c236e48c982eb014a331c80b8d0101561ac46f884d10242427c6ff810301960b246fd918f08fe129c06d8de68207134431e87830f0221443fa86a9209637ec23f918e814b018408190170149040e25c8138814b34040308df1014a40b46f340a5803e350433680a509763f3c70140a5803a377424089c30fe23de47b68081a13e37fa00fc01f053e313a00fcf2f1be200746ee8b8b00e20084247801f1af2012c0408db905520d048588dd100ce380c0f086ff0c72020c3bc8f1b089a133c2688dfb0526331a040c01f1af23cbc6f88bf7003a377431e848f00420784142812506f6029470187790a663c6c7a285a90206090200fc01f0aae19b4035808108fa379a040cb8b00d60d046dc8cef1ba219b48f98081028a00746ee8f2f1be2123c0108071009e25bc5f98cc70dfe00e4042877903de2ee2092c37b050a1ed200fc84d003d022614e8e02803f1a3c00f84a31bcd007e23f801d1bba0a7c62780211ba219b4027801f263647cc6bc81e1096a1bfc81b401fa02e374414f8c4f010211fc25a801e81032e2c5c682851b7200fc6c0929b05f60d4c15c401f989e013c00e8ddd00421bfc2338084803b007400f8080807b0ac4627401f807a007c2588c4e803f007400f80819df237da00fc03d0952020400e8df1003e15348568db8810307ac6e280811bce00f423f8071003a11540f88df1003e36e4092819b00ce01ac6e88d010dfe35e45ad8f8f0111007e0f58dc50102379c32b8289003e08fc6808067024907c6254803c83d72134141803d08fe00746e883f71b7207c40f58cc705be1be422441f1803a1ddc366882d0e4e35e470181450ffe1be4072855283d7013423f8315095237c20cdc28f11ad049600e80411716049414582891ba22f146dc41258102379c32b803d033637fc17f8f7d051a36e400f84a91be208fc68090ab023a04947d28cc6833702046f3804f007a00742a684a91be23eb47b4862d198e32ec6fd4081892e00f600e90771c061c9c00e803d269a36e201ecdd1007a020414a8dc48103374401e82ad189e013432c808105ba00740208b8b171a07ec2a68f61221237ec0f581f109d6136c2738149028a331c2c48d791f5246546f3844f0f65020601e801d17162e341568c4f0916124c6f38df103f615340f88f610292136c2738588807b066c627803d1b8a07dc245808083ef0b7400e90771c0601040fd854d1ec2118488489fd0c3a187c2c885d70dda1bcc50192e113d100f600e81fb007a066c627801d00822e2c5c6854d1ec2118430e81f70916124c6f38df1212211ea0fbc01d008215348848dfb1ec2066c627804d0cb20b745c58b8d120607ac0f884eb09b6139c0a48cc70b123ea46f387b3089e05146bc41eb989e013432c801f05ba007483b8e030c5e37c40f586ff109500f60cd8c4f05ba00740208013007a379c034854d074a07c47b0818d06b637c437f8bc325fd07c6020854d074a3d840c6835b09d6139c10e403d8026013432c801f05ba007483b8e030c5e122c481803d1be207c468080651af2113c3d990bb074907c64328dff03e222a408f8cc709d6146a0f8c11d027610fc66382c3059246946fd403d8cb2007c01e419b85ba0074020829b03e240ec0fb8dc51af2011c02e8063014e34046f38b5f026e37c4663848716b602ac01289030ffa066c84342dd803a09dc16e8dd1005236e4144827d189e0a6c6e240298ca2235a00ec01d1bee21346e8833f00520b7613b828b050e0a046278db91b8a00dc7ec8b9f0ca24264128825300c2)) (q (ReplayFast.packedGroup 6 0x37ec0038dc5006209dc00f8df7003a3774030803d1b720a1c6e884a5096e07f46f38df110b2331c82580550fe234047bc82fd21160e3402c8d78807b000406d4007803e37dc141827d189e13bc6dc400184ee00c400e8ddd003e37dc31880011b8a0a0c13e8281189e36e46e88035015207f425284b71086380c6f38df11a02133c5ad80550ffa331c78d82df0e0a14d41ae8d40800309dc018801d1bba007c6fb80071b720a24627909f094a12dc6ff8de7000237c2003c03100ce09dc00e8ddd003e37dc3188b8b007a3df46ff8693178a00ec663800709aa1fd43fb884f20361a9c161836480cf007c6fb8dd117f61b0a01ec277003e37dc00e8ddd17162e34008800b00ce01840378d01189e379c1458dd11c4e049416f82d3198e19bc01e8006824b389c1268251069a187430f87b104de0b0434541018c960b848d0824f001a002c1ac834d10d61ec431182c10d1609b2018c031189e00746ee801f1bee18c40928f1b0c3214cc09c8de70202040c0988e03032637ec0038cc703361a0c424877b027637445928e071af2184c96b413b820200746ee801f1bee18c40188c4f0262380c0928f1b032637ec0038cc70336008457484c50c3214cc7a281a91b722c3412182c30d4a0cbc09d8aad17be14820d4c01d1bba00c462781311c06049478d81931bf6001c663819b054228020cdc01f1bee09dc14582891ba2492c6dc41938262380c00f8df7003a37740188c4f0042049478d8ae9098a186429981cf1c0d04c6080801f1bee00c4627801d1bba049478d86190a661c9c4e18dd11c0e350430981fb0b21040e00f81031bed04060808e06820719640d441018062313c00e8ddd003e37dc01081251e362ba46f884d1198e04046fd8193098a186431881311bfe195434188490ef6118c6808103077a36e2081cf45003a377400f8df70c62090c3798e030e82040a0c9c01f1bee09dc0cd4131803a37740188c4f0042049478d801f1bee37c40808dfb0272379c30c863117162e3485e885d1a021bfc70180490e4e270c37686f31ba235045568a7102621d0c1ae884b1f562daa09cc01f1bee00746ee8031189e049478d86190a66195c09c8dc50506422432b804f108a21247bc877b23461c7c2ab81db0b1904e600f8df7003a37740188c4f0042049478d8ae9098a186429981931ba21c9c7018e07039e37ec58b8df10c26001c09c8520839f1d045d141938062313c027801f1bee00746ee8021024a3c6c5748631052a07ac6ff81931be23eb42688101039d064e0f58dff052a007c6fb8657003a37740188c4f0042049478d8ae9098a18642998f4503e207dc66382150cc2405435b8f5d1a023c146bc835f1c460bac0ee82711a82004c005843b086a064a10ac01f1bee00746ee82c305c236e41448b0c83ef0a5409d82e50a42198435b928f04e60efc5ef41f1803a37740928f1b1bf61a4c0038cc7003e37dc0188c4f003a37740928f1b0c3218c45008289107e36e4372924b1c0507ae14a8031189e013c00f8df7003a377401081251e362ba426286191e8a2e2c5c68673060a0b1c17f826f1a02004400583850712422c401877d03d637c40f88dfb000e331c09d82e301d507c600e8ddd0042007c6fb863117162e3434a91a10e8a36e47018289179907ae00e8ddd0042007c6fb84d10202118c0e7ccc71bf6066e1448ad91b7104e609d8cc6824b00c4627801f1bee00746ee87fd024a0a0c33f8dc51e6a467c6f34125824a381a098c01f04ba37da092c8470ef200746ee801f1bee18c434186570caa379c6ff801d1bba00c46278021003e37dc85e8d010092118c04280891be104663098e0682073c6c7a2905f174a2c34262853305861ae2018c0311b8a0a5c4fd81031bce00c46e2801f1bee00746ee8277024a36e41438dd12512331c0fe906916be0462092c1031bce00c46e28291006a00746ee928910b604f466381199a0201546f84103806206a2052c32922a100c600f8df7006236e401a80a504ee0a046e881031bce018c33b4103803a37740188db9003e37dc05284ef1bf6040c66380070fe23de41408dd11fe641a409e822a8207007c6fb80a505022f4c6e840a5806236e405280db89de37ea052c0311b72007c6fb8659003a37743188683108e3c6c0038cc7014a379c1518137195d029600e8ddd003e37dc32c90508063007c6fb8659003a377413e8031108e4222018c0a51bce018c00e8ddd005a007c6fb827d17162e3478d8f4515d22d4426282c30206211436681191bf61adc330847b01b637c45458cc7006204dc07580ed0162455410a908e81b7095c25083751a02014c06d4119803e37dc13e801d1bba18c40168f4504862d4478d8ba515d2196403881010d46135434b8df10a4e0c8436a813d0f1a04b446c4103803e37dc32c801d21123772065c01d1bba007c6fb827d0cb238b2064c6270d69029600e8ddd005a007c6fb827d0c6202941568dd101921ff44018f450f92090c1d68ff88193007c6fb805b2115029602d801d1bba007c6fb80a51be204f4845802d04fa1ff44018f450f922d4485f82c31a15029600e8ddd003e37dc13e8118811712ec347403d952e37fa00fc01f189e12ec347801f0079020e172831a803f2fdc00f8dc5009a00746ee802104fe022c04187c70ef6200404381e11af23f2c278408b8116) (ReplayFast.packedGroup 6 0xac2b845b58a0e295a2d4c00508120b4c85a452d8a5a37e22d2c5ff239107362d291ba81ab07340e280d48b433f24077459390aa36ea2c4d0d51529154e86a8a9a8a7b17044c2453b8bc64b8229ad1bd0f3e20c4375452d890637a2293cb49154d0aee6f08deb0906122c6eb80371891035615d80d5002d105620a8eba8a17012498a876089f742745f544f78c12181428385ef138d13ce2b891870b6a478a278c8c91c090aee15d8016876b0ed410a44e9895e12d427c412b82561822273c6ed0a75135e2838ab289ab001491044ab8c1220ec09641fb83f62cda15dc2bb212906f60de84aa835f018c0d744d38a0e24aa267c0a11c2e017411743e987d248dc15d44b98b82170c4e444ab8366005a24fc6f30657435438783ad21b906ee0dd911525860cac38a85312302127c5f540c987f20d5c79d8beb0c420322253c6270c461c5224fc4e50bf91276009800b032112568eb80f9024d119e0ee8d4e88c700cc4f94455a19620ba227c6f30e5d11361338ef0889308ec11e83dc801306b43ca8008887f1c3c54f44358e1e27d220ec5ed12010fde1c986df0e350fd63109080824b0edc09243ed879a0c6a1f3c0e11e1d0f763b38824877b179478792b72046034c0b5907905b90ed6145927c8733100c19043958e1e29221c8d25724810e362f7877523ad0e261d98d8e870b029c62943818e663d521bdd06703a1021e0438b2686e7184c6ef436f9e1e1fbc0b980d324e20b721b2c3270e290d7e507823914f10d6e75f90010e0e3b0c94681970742099c865832901c10d6607c842316c10d4e38789bc86830bf41d0433f86462f5219dcb63260a143a19cd2cb10ed0cc62fc842d081a1d5c5d589268643439478986ea862b1d5c595430987d2432a17dc3bf17690b1e2f184fa846b10b42fd82fb11fd08ce2fd81c30469086e0de8f0501c3034c07080168373190431f8bea82f7086c0bd83df07ba035c06682c681bf2aac06f85e5256e05ac1194119823245ec0bb816b05d904660dc917922f604641f383dd02123aec9668bbc860b17ec47f842d1e0a455417dc7f304610b1e8fe82ed20f208b2119c21d07ba0bb41168233036a0b1c83c42ed8212041c00b42dd886645b411642d9821245da15cc70d05710b1e2d780a8820710b4081902284b309641c0429f82c20a7a15cc3b90e550aa63ab81948543135c4038538853f1bcc120429d8df63b9a14dc47508ee1874005845e852b3d84857873885271bd47c3410186ee0402148c71900010a3e2d08538850b00dc03180a084e72fb422e42718bb610543d187f31d75097637989fe82031c6408042578eca095a0fac757081a10b4991843d03ea15e4493425b8d3e2faa12bc87f21f902de05b882111023bda0f4c079076a07a2124c4071f35090629e85950a7d08fe52f80f913a508ae1be891a842f0b645e042159cd6328413f8e4e83f707ec73f84851d2907ee248848b1ce907de191836e816f16542c9870d0ab502a65de8d05016d021e04380a8831b05ac5de40e9807203a40c641f189d233e20f5c5c521ce435209cc02d0271073e0db917d03fe041c0848f308353170c4a9419b883240e20c9c3e71ddd04f602d8b211f4104ee097923082732e9431e8d7e8263015c7ff4125847243da08cc21704320f74081c5a304610406388800081b7458c06d8e4d04f6327206dc28904fa319a065c4130e0502a65a38cbc810f2c9c5a386ca810b487471e8e2104f631e2040cdf904fa371a037cb5d241a384c1418e3480cf171479690f280b31c340004055a1be3bda01ecd0316b23322018c70d21b643f2015c39507220fe200fc4d10902417c7f58fd6803b050c028875a800f01440558762800300746ee801f1bee000423f8483091a12446f38df1189e001c79a82491705001e00f8df7003a37740008491189e12346f884831bce001c1248db8800f21346e8800108fe00746ee801f1bee12346f884831bce040c2488c4f00c63cd409e8dc5205e35043f187b30d9a36dc19d4001803a377400f8df7000e313c010803d1be221346e880010ef23c6c5748b17151613146fd8cc71c0e0b9435b87410891000600f801d000e00c401e84bd1be237746278021000237dc2318d0100d201540268dc50cf200aa02ac01f003a001c01e8c4f109a37446ee8df7164a35e401080011be2118c6808087062a078c5f8403d9c0e2fd40038c4f007a379c0278001003a37740108055010e076c00f8df70cae019c3f88f792346155c01880590a22162c59687271a82153c7014067803e37dc0038c4f003a37740108ae9098a01660038c4f007a379c0278001003a37740108055010a047408c851c80ab007c6fb803d1bce00740038ddd189e2ccc3bb403d893a00c2015c04b0cf611f2003c001003a377400f8df70c6200f46fd80071be2133c02a868316de20344228019005600b466386cd1a8236e409b82df0546336441c835d1af2374441681f919aa371202ac01f1bee196432a80811b8900f6018805509de36e401e8dff213e3714065801f1bee00c42528de716b63e74680403d803a37742778db9000200c400f8df70c62195434188451ef2001c6f8880d198e32e46808f6d094a379a003c4b7006100060008dfb000e00f46274055896e37c2003c0071b8a09dc00f8df717162e3414582891ba204046dc403d8002))))) (q (q (q (ReplayFast.packedGroup 6 0x109c58e4267a44a269a095c70d2631030e03c812a810f2acc04385b5088e12d42da808704ce027c446830301860c141368936896b16d404f808712150c0e2e18b690969021e2da83630c5e021c1828266810f16d404f85ff01da0c0c04380c30de1021e31785b5013e1cc404382670b86257c56f841d144e072c51543038b6a027c2e185ed0c0e20c43cf84f68397081c8dc81cb04920c0c579463181864384662462f8b6a17fc3ac91c88c5b225487588b08b6b099c2fd87bd010d1466324864d0e91099e133893489ab269435289de89372d046f6426789aa021c2da809f106a1e2c133849b0a0e269475e830f1339126e13385b51149099e24d85b50c5a141c41780870bfe169413385ef0a3116962ff87590a0e1692316c49b0a0e16d404f85ff01da147426b8cc0893716d41b1862d093620bc76185ef1eca021c2ff88cf04cf3afc80087071d921af4761909301e24a340cb840b061e3bc41348267040a1cc491a886b0a3a372c0f08c48893720c4762809f093518b6418879f0b6a027c27b461f885e3e6a30dc50709ed17865619121145d13562f684d48b6b0c440434173881617840b98bbc8a3320bc7618f65153113662f790c089ab170c30243b38b86202c3f684d884134554398840b040a10a4124820925610b4616880b92649079e0cf83b303cd0ce64ce8ebd13490a7e78a8b6c82531c1c0e58b6281bb2d5c30440879566021c2e18bb70b6a0a7a043c0dd0252135404380c314c209b62e1826c810f1354094808701ba0ce446044d58252021c04f8a1e82530374043812886730ce48904129813e170c2f6860710623b1424d838d07ba17ec51985c30c0e20d43c580c30251126e4759121117108fe30488310f3e08fa17dc8b31ec6235211fd0d71ec622820e1c0c3127d021e11f80dd062e1adc17d89d3085a17ec47f9237020e08c409a900b0386021c020932487bb277c89089a485f7037418b823f0bfe18b447f81350fc908fe1ee85c30bde181c4188ec501ba0c5c11f82fb224228743d48906847f10a406e83170d6e0f742e185ef0c0e20c476282210bfe1d6411f840b087a37f41df8b3d22a629a21eec0dd0bde170c303882f1d86108c112819710623b1475f90010e0e24d45668ec11e062a645b18a7c85f724643d48a4c847f18244188ec5105e10a431682fb0b86245c31e8adf1481037630d80dd1c3608fa15dc1750312005a06ec61b081a1cc42e185ff176e146423685df0a560aec49a849b040a037481183dd1e0a375c8158aa717d6198427281b9211e2c7a24dc41d1532135421483bf09350aee103842d0bf616f447f82310c6202d42b58aa709860aec30f90e8825304a4078925a8c5b170c2f6860710621e7c4d290d71299186e30d829e896b23c486b890a853f170c49a8a5f13a63b042f6842522d61e9c07e80fb15324c643028755032e0664383870b0e1220c435f8b63102a29f414f84b48c37170c2dad183230a2a6227bc89b21ae22d226bc0c10186257211fc5c309ae238c27b882f1d8616d411f862e8b6b475c4e944d7860a027c30488310f3e261c86b8a3289ab29f456f898689371824417898713a62b7c865832314f9111e283889087bb010432a405780ae0f721b1c4d711c5086e1b184d4836706cc10d413d8cca04f2124c429049104062ab8100888b027c562428589360a1209dc05d02750f76331861a866f076c31a425b8dc2096c19b429f853e111c22283dc84db3d8c89086a50b3a202212ac26d18a500fe12a803f00762c122d4c6fb0aa908ce8a482328ae32e146e344f388522c62040cadb09760202236c5ff0b21115e0c78d3e813f027c4714233a372490c11941b983721a1a115c6630455065664d8d9f03ba358a04fc4570afa115c04f846d032a0394279446788ce3642279c935159a261c88984b58aea2b0222bc5270bfe147c22b446d89ae17fc28e8457813e37ca1aac66508d90b1e3908eaa84eb4354490426f88520e02071d18513ed027e185809e81ab1bcc4ec409f81aa15f404f40d5858e027c18985ff087610dc32b80d5022e17ec91b918304da16d206ac51d09ea10ec204826f0eb216d459880d5096e178c35784b509523efc16982df1e1216bc2dd839309e50356357806b01aa09d47ac80e308ae480c78485af0ae109be28e843b0eb21abc77385e30b6a09bc8e38575096a46047df835505be16a42dd91e28ae316ec25b85708b6b12dc25a9226858f0c4c2ff8659022e17ec216913120a647448fa9183016a452421d8a110c5a2a242da82e1058e1d62333c5a31fc9196647f809f13a6297c2f791d71d8620bc2ba86eb1581195e1898a108b6b141c49685b523f22a422a4c6210d21151e8c28a44846746e49078232855743544f8409f81ea0c4c2ff843b086e1a3c28f85271b96195c08b926f0bf644c491b82312306027c8a48c491b8218c42c8856b0ada151c2a48de100022e041558d3a8caf17fc28f852711fe08fc67e4655a0da41dc3a74651a00223da31ec96d1e06258a0e2c50714e902960e280a4876b37341da828124350ed66da82791b85085610a83b518f20a0c71e46399b6618e414382791c8518e672d827d1c6d18c621685fb040e08c465880b50ac518be84989ae8c5b372c624827f1b8108261048f3c8c2f17142e1892e8b6f3b0c9464571a44e3efc598800505a6) (q (ReplayFast.packedGroup 6 0x29dc8908a868d9341e481040bf818202fc51146c5a2ea25d2084c10914f9119e23381e303c234d2361d26f25291b0661e8c7903be30b235fca1321c6283235dd1131581096638883b104b21f8439646b9927623cc49c86ed18be243235ac98b09ce264231ec8e52226237a2d5ca3322ea261a1e9c9871582444c566417d930a45d451741299b022a22084c12907a604240cb842d06320f2c203843d226217fc2f684250eb22b143868753110220845cd8ac103021bec2ef928b06e216ac0be855482130f2c8108107021204cc31e43d382520f4c8988ac50b8e04aa353c5c70d290f4e1e989868d23452c2ff875887a710b476b85a323ed0cd671c881e82531a9c0948987224e0c1607d893482531a9c19a812911e617fc0c383050b150cd64c3812901f60c1435d8ac5066a0f4a223c18704d90f4e0ce8a988253101c09483d3010e087447843d3958a23c40c386910d6a223c449888b088e0f4a35ac6170bda4894442880b09a61802348c187158a10942f291af02a224c45d98936846b08740434129880e03ec094821d158a1c3411a4335885a0efc96d9176846b4c642e28334825308d456289890b8a461498c812912f108d62128691263a17144c4421d8bca408c11a821c8d5f16e43d646a99d8a1e7c2028bd11db21cfc05c81510d3e1c72353c5c702564614562918315311a8e8c28a288d4314248b943958e320e5400046978bc61a5a21fc70d087d1a5e37d928b0a560e0c792453d8b8e14f234ad31d0d234a9441743358b820cd2346c5ff0b1d1a2e3898fed10462e6a19acac3030e2622168c3fb02a20cd416842cda3f6432a145cb3f0fc2477a141c40b2581076639d82cc801f003c00581d884ff0a0c13f82810516319a13fce4d04fe3272141ce6718e60a0c71d468380da074233fc14511cd02660ff80990b0d113e88c844e8cf707fc04b92828cef109c38689968ce70f7c5a9416f865205bc8814671877e0c8c9738689235a19a4287466f884e16d2331c1650de64404589465986460efc224858a8caf1c6454e80008cab0c64224464d82ae0022153c2bf04d21bda01fc4190bce44a401f422998ca0a9c11446498e1a4374912463d82da07fa10cc177043118d63a0926686130fbc184455d8e220ec40d38c650fbe0962291d1811ead05f6291855c82db05b40be46318bce3b5c88f91232172431212ec52504b918be2f8870d1dba3c4487240558dde0ffc02a462d8be21c348ad8edc8c3f105c18d461b8bb21d5c30a4607880a100c47644e78a4a139a264d21109921dc2301d0fd10f64a7a2dac5c915c5169649087131265165e386891481fb489407e43e187c20af48ec42578a4a095a210c3fd110d03f694690932002050c07e870f001105a60a18168833b17b42108713033a16545f740fb81f62aca224c5df0df64a4a1ecc425062226a21e0c41f0e221d320cecfed034606721c4c40716310a3e26884c9051d0d0e3ce87a1102e08042cb4339878248e2183c3bf071d0ba60d181a1114509b62ff858a848b0af430f423f87b20d0a0cccfa7254e06420b9c711071103ee07d80870bfe05cc0cc85e7047e141c0d4883510661e2c3cc826d20463c140a8851d0b1e162c7ad854d08fe14cc0c38beb1bde375c1748db3174a00b43fc876b048a0b0c75e819b209a49548104245961a07a4122426d847e0c1c0438ac50b8609b40d4882f1d7e48944d7830f035220d43c5850706710c1e11f81a9105e3afc2e18087158a48940438ac504da0c2c4d742fba44a264a11fc087158a066417d85e70e62102c10285ff089210b48118f05033647641b1928f25f24084057823f1eb607540158beb060e198479b4449810e170c562826d11490bee0438ac506c616d211fc5ed0b8611220cec713222106662d288e2820705440cb810282e703ec11f819d0bda170c30288310f3e186c25a819d03320bec0b982fb0b8617b430288350f16257475e882f1d7e48944ac8539861e25aa17dc5c30bda18144178ebf1fda20c417d889a899b20bc1eecebf24490bee3cf840d0e6217b430190d7116222cc1df8323237e0bec45b86fb25160db434c8f3885f720543cf85c30a4a057c1079189099a14e211fc0fb033a17b42e1860510623b1411f850705f6225489088a085f71e7c36290d7117508fe07d84b50b8617b4302882f1d7e3fb40ce80ed047e05cc35b82fb1ec6257217dc63112c105ce2e185ed02e6181211fc5c30c0a20c43cf82fb047e18b444a86cf1175067625a819d0a0e227c438882f1d7e0c2c1ee419d861612d40ce85b58b860c2c2f684498c0220bc75f83dda44a22fa0cec5ed0b8618044178ebf02e648944b54173905e3afc418879f02e506660438ac50b8617b430288310f3e20bc75f826d129a229c0b9cbbf07a243f207dc5b5010e03ec0b985c3153210840ce8ac482e70b642ff81730b1503ee04380fb0b862a642108199033b1c4c5f741998b861ea44ed40fb862e0c442e1808707ba3c1405c80fb04da04ac4d740fb8bda276c51d8a670406109c15b9319239a4b4c30287550e0e065c0cc819d01f620c435f86c116c61f2c54283fb25660b2c369844887bb17b42e185ff0d6e181c13686051e260f72303ca3b15aa1a9458445b5896a261c2e185eb0c0a20c43cf90d709ef0c5c51944b5810e2b12133cfed04cd0c0e38c805884db) (ReplayFast.packedGroup 6 0x4341928433040e101c5c8843d05760d441a792330aa903466cf8e6503be358a010c0210609021610a8d810109008622383250186155c197801105d6008413b868d04da11fc29984531bbe04e46dd828d054a0a8c6e38df918a2186477584fe80430cbc0088433004208b2024c4010b8e0842010c3250186155c19780110bfe072c4148021038e070407f830d01a20124289868c809301242c740ff864a0cbc008820717223b6c20383bf229d0086197801106220082024c17500da126a010c0c30aae472c5d481cb0a6613141928221065e00441758d190d1a314423f84531bbe008422587f10f0a012407382c30b2501266818c510092332401e80fe89e70d8c8e444478186155c2234325860a17fc27a80c30aae0cbc0088433040e101c19284f3021a043c17b92d9046216b42d1875904da062422c85a889e74084192c5ff09ea030c2ab832f002210cc1038311064a043408782f706a3101c96c824917510c961978011061e10ec810832f00220c2c0e585ff064a0c8c2248758864b030c2ab832f00220c2c20381cb064a0754035818726062ea490b85ff24b616bc38c92ab00024504544870f13ed072e061855704d9030e1978011062212d456285ff0396030c1a885750a4e1f921a8c407046a0f4c49a40c38396101c11a8445065e00442ff850111fe03c428f8575061e0d4430488311d8a13cc061863d113d13ce35c84f286a318244188ec506a113ce449888f0c0e43921a8c6bf12a90aee2038433040e0d4421e41cb840e17ec197801111fe043408782bb0bfe072c2c842bb8e620aec34b41cb888a101c11a832f00221cc40e5857504eb17b42d5931f04ea1812184c53b0d5a18a213ac8310f3e20bc75f82750b1217041848b6d0d45126e2298f6709f211f425f861d0d6505d6229849b1ece13e425f83f510ce1acc850861d0c7e06240ba92f124e2485a24dc2bd212900460088934853b101c2794011813e0f040849263093603ec20385ff0b7e10a41df8011053a488a008c5bf077e10a424d80fb080e155c2ff9223077e0c8c21485dd080e1cc494586fb25261aac57b836d067615441468af31f62004496d82c1165209222dfc19d137d126e1c689d684cf20bc75f82668763170434a438d8b8204aa04fc09f15890c268c28978813f0f04369809f0b86108c3d39319230a065c3838b6315310b3616683090da228ac90989e286132a849098a1a859b131435b899112be256454c86a50762373a0dec8311f29035e450838d1139027e16686d30782027c55983170aee0f2c06b853d130e108c2f78605146620c43cf882f1d861004986821101720c2206bcd8502f2450c06680d7177a06f404681fe813f1b4c16683c1013e15dc29e86d4871b0e6444a409f813e3b5c66591570b7e1adc2ff83630a3a0e3424d42cd8da61b941e08087224e0c5c16685c7130d0b362f78605105e3afc16683770f5209d2166c5ef0c0a20bc2118203130e28cc54c82b7080210a41df82cc8dcb0f0408485ff022e1b942ba85270a3e33f407c88e28dcb1b54371c5c115811b5698388e28da704244e946cf969a2532354c4050bde45ac3d386051e2a05a232ac509071917162e285c7131119462e285c7129d19362e385c11291162e04980168a8f17142e089d880471e7c01143c182a628fa184c151044d0a7e281841c82a7054c14f8109135617bc1e08309062e1b6c4b58a1f079617147bd86d10b8a3b149888a570dc20c643544309862e17bc2a3858b080a0c222c5c95b08061b522a3c7370bfe05e499280d70eb22be21e0c109053e26ac2e283c1088a2e1c98e43c18212054c14f89ab0bde0f0436d8a1f12d645d445f43c1943e100c184c32114c905a6028816904210a7e0a981091356298414f91570bde0f2c1ca84290646075c328429fa2ae15dc14f81db0782259c18b85ef0c0a20c43cf882f1d86155c0ed8427230a2fbc849928d0e0e01440cb8b630611089e1e58407044a089c0cb80f103fe19ec046809307de42548f043c1853e17bc30288310f3e20bc7618557013e109c8c28bef21264a343838051032e2d8c4b28309948e008c50e429f8b8e17044b4402388024c3405d8211004619320adc1a70781054e51f810912220c2407d9127135617bc0ad815308520c8c1df85470d9e25b20a9d127023a0c5c0a9415b81f60c5c893811d053e054c19183bf0ca9054e2f7858b0b8e181436988310802109c3cf821104261e9c8b5815302b6001a14fc5ef053e10a419183bf0ca31944367c5c708ab115430246518bde25a422a86ea853f17bc2c585c70f521814369829f148d162e76089648a8f2ddc41885c50f52101c2a344d3877e432a184c30901f612d447b888909a62e822a3ca4b06460efc7fa896a86130c244d789171d82292c2148323077e432c4178b7714d10c264d585ff0612151c04f829d0b15151e2f786cf0a8e18142e3896a8a8f109c2f7882f10623b0c75f879f16f21d4c9468707032e2d8c4b28a1d22fe22f2184c187040a26ac2f787310a8e244c375882f1d7e19443878309121d151e4d585ef0a8e1bac532454793560814398882f1d862de42a385c1148e0c261df83090491151e41789ab0dc60efc2a346e38a8e10a45da46df8b861a522c9c2df0b2504260848a5e8dab0c844b446d3a30a2872367c88911de45d448346cb944e))) (q (q (ReplayFast.packedGroup 6 0x14948118151172a055c530412b8bda04aa08cc17d023206068988ac4823345540a883bd021217040ab8a5e81bf037c43f410b8bda17040858600819310cc103873122aa179c95a841923b20af406440df902a2c42066c151172902a60be811901be02a408481810632296c0668abf036a489443f8ec50bc106d655c8a0703631c340d8418182fa02a4084811901be001c0c081b503962ac43798a31158e0fec15b83190d4a0d7c0ec41cb82fa06040da80a902121bcc912864910fe0edc76290f30632284a0e4c425156a3bd487941b58152046452e80a90212298418c870d13ce06c61db8862830305f4066d15503923c140b580cd05da1b22085cf2b162102a63de8b0f0216168c2d781b503622ef40548219002d05f60e581810bda05f20c0c1cb0302237a0ebc30311c1072e0c089870bda14d400388c70bda001c0e1d175144906f61e3834083032b04188810902f3261c0add1bd0f3e06f20abc42515c5054e00388c68257019c47241298622297a071c6f3075a192206bc1a704b1027e7f688ce8133069c3454097884e095c77b8603110a131c26583b2800f026406b832f000e042404f80970ca204a204fc0210132382c04f85c7012e0cbc00381091299027e19780070212025c010809903ae027c2f582670c09035e7058020812f008404c86db01ae171419780210796101c04c86db01ae001c0a984230302027c2f586050f4e20bc0cb81a71d8604ac071867b012e0c8c95d8137059a089c547412b865e001c04f85eb0c0a20c4762815308464c1c010840701321b6c06b853303b604ac29b86e102ae4c44472415791761aa444a412b88461e9c0d3930711aa1aa40e540d7865e008404c81d725161bec00381090796481c06b831909de07da06bc32f0042026436d81d7000e054c04f80d7042a4c7a06bc4230aae4c1c46987a681330cbc0038109013e17ac0ad80990a8e055c302409981ae0cbc010815b0386001c0a984230256027c2f586050f4e20c40cb88150bfe0cbc04f8557013205e40a881c30d69035e010815b01ae070e9008e0e81af0cbc01083cb000e054c211815b0256027c2f585570bfe4c1c3d380d7034e05e40718587013a070c467415b865e001c04f810902b604ac0a9802122ae0e344a4421581f248fa0adc007025600848ab853d065e027c0a9842302b610a41918021079617ac22a415b8d2a16542e0815b12f5072e21187a7260e069c44c41838b761aba0abc82f1d7e48940a9409987960262095c5c702530cbc003809f0256054a071d2df03fd021e070821e800f0c441878006809317bc20283210d51001e01080e303061cc42098129000e15dc04240078042060c8ab81cb0042038c0c18731082604a4043931f25da008498f8731082604a497180210e62104c09485ef0c0a0854418879f105e3b0c024930d018a461417588d102ae4a340039092842b461445941cb8042060c8ab81cb0bde09140108183082608544178ebf01c61cc409490d50bde45d44bc424592ba00840c1841301c61cc409485c70d45072e01080e303061cc42098129010e193436780870395085629e860482530c8c1e18128839746144d041c382f2104419183c32505060e2158691004104a6094928282db070c4a289a281c700841e580e282530c8c924812902d904f679191e681c7021c010813d0306455c0fb80e30bfe02142be868f0a3e149c97540e38bda072c2e080e283ef15dc0c0928b0df607fc1b8800f2281060e2ff927e827b00842ff842f0646492409e87310826075c094816d03ee0e3c93c887d1a6e2c140ff8197037e161c338843d0c6a2b142f681830a1e1c1c7fe8675097a1404304882f103a2e6c91381cb915a255c8ba89e08307104c398832304d20bfc3d882f50d3a4a4209ec42f0bfe101c911412984160912087c36720e1021e01083cb067e0084040d13101090086010832f06160042010c081010e03ec30b8021096a4c744188ec5105e3b0c087832d02520c8c1978011085e134a094c91f12124484492410f91f223f489088f4810f0204043832f002217fc1878659018612d2040c081065e0c440084081810204a41978011021e0214217838882773e34936410f8aea043a094c5ff0eb202041978011061e10ec2248323010a17fc3ac86fb065e004418785750a3e149c34791c481030204136408581862b12040c32f002210ac2038129163204a413a8183040a0cbc008830f0856020417e82f724be284409d8084810304a4236847f04ea1794102832f002210ac20382eb1f7610f45c89023179e0d3c1ae847105ea36ec6f48dc701022bfa094c32f00220c3c01085ff0eb210ec2f1812905fa0c0495e82bf24be0a9c5448a10825317fc3ac85e308760cbc008830f00420bac15d820503063eec5e7813d054a04a209ec42b080e0bfc17a826b042904a6094922b014e018c23f89351422072c6b78d6d1ae20ebc09e4129942204a491342bb8bfe1d6421d832f00220a9413a42a7a342094430e92e0854b178c187832325260a9417f82a6854b0c8c215839b0ada143a10ac327057e0c220e5c9d3033e2a620e3c4e90d1d05d694c883082772f0456d413982764a12087c5ff0a3e149c6f940ff88ce1b02061c5570605008619780110bfe0c94010810b09e6072c06185570bfe163c22985dd065e004401082f7021e) (ReplayFast.packedGroup 6 0x23c38080550a1200bc004809d136a1bcc20585ff0eb230cc75580990a42019c2f2859b019a3aea047c055005e001c04785090b8217bc30088350f1620c440a882f1d8619548aa81511e0a02e40ed80a90de63b7c0ab8241088610748498159251902a6284916f07820c3c4f5408f805e45540a88007007e015428485c1013a26d42f686011062023c40a8b111589023e2e0915502a23c1405c810102a627348aa816b1e0a142407081b3083a26741e6808f1532098c15a83a10cd206e202ac00911b20154004800711921c042ff80738eb2381202ac02f0012027400388a71196149c2f7915502a23c1405c810102d61704300882f10623afc40a81531622238446e88af01c206cc800841d079a1c1c8b38a98805f00bc0038a7102b62602017c0510b82142406e809d03b6001c02a85ef0caa18044178831106a3b0c40a80a90182155c849928d01e603dc4b58157083a06b43c9830f0ebe256411d816700e6110c05e802e818317fc2c340a98a1203744b940558b82142406e894c80a3002400385c10bda1814418879f119646f444f40498bde05d43024023884e0122004c00900aa001c2ff8023224e102c9678759063230cc141805101524ae40f589f6815315f42ff87592572282c4fc829f140501462ff87590d6e001c59e8dfc8047002402a80070bfe1d640118319078e06fc2148c3307be0c441cd81a5011a4b240ff4023800e015400485ff0eb20c6405480230bde1c04707831100a218140ad8e05105e1bbc75f855280a303044c6849f12f9008e2ab81db0045002602a8007001200fc8aa8f0502a2063405c808d0afa014418c868f018a170c0648aa9142a1a042818239076e107470c83c715310326379810106562a3450083c71f7d03168938ab71412054c5514051a24e2a0453b810114e1002606485ef00aa155c0ed80e307f614f40818605105e20c4761879f230a4a3484982130422014405d80c502aa0022081c055000e262c379832b15320f1c18c857d12b226043478239076e1a0470c90d31cd1038e06480550aae076c00380238bde14f44ba8a81084e18148c2916b0f4e20c402880228193015404e80a9224e45547828151017215f44e689d702022712054c09d00aa001c4d883190afa275c4a6899d138a05940a9409993b2127c4e0409795aa2b4c50d86f302560edc11c8a99078e387202ac0c90bde05f40bd80e30b860c4404b8f63013201545674099a24221d43e6886d0d4a080c1fd81030a4a299c21382b70fce0b4405484d12249025e2ff809702f603242058ad515a602645a58a988193025c04e80070192276a0bec007013a038c04b89b506220f0454085ef0406001c2628b3d0b862a1c3658a8508063d8c43a852509921f348924103a24221b43c38102812f038c04e800702f6455478285ed02a202e40be8097158a45540a885c303362b0204bc2030b862a1404b8a8082fb45540a885c3136a276c4eb86f31622206c3ec831906962672071c17b224e05fc55d9127000e05f455b85ff0816449c3ac83111866038a0bfc17b22aa0544893809d02fe06045589127156e17040cdcb112216204a0c0d127097227244e586f307b244320bfc00702fb449c53a417b82f605f42f7817f0b8e18140ad882f1d7e3bdc567417f82fa262c4c78427076105f60bd809d02fa0c6418889d713b61bcc0b28b131026206c75f87d906960bea0bec94b12921bcc18c8311127a25041db864882f7027400389b112e6001c0b7c5c70bde18144178ebf1dee2a12060c2031532107c4c5831f07f643cc37a886d10e61f9c3eb82b7018225420acc0f301ee00220abc6f30a5205648d341538de60edc340844f069504ae37983ad051503061fd82390181046611f82ca82070a4c89041018b86140c2208101106218042ce859b0541040640288150b3d03264ef89d7019226d206fca73155d033e29885fc8193293c53940c187520d12054c6f521e63e1429f409f95461b44556409d8302027c36d809d015203b42f585ff0a3a0d8c064898722e633040608a2c819302a4471409d813e1b6c21685570152027c10380070bfe030c0db8ecf22fa0f1c2d785b1019e0c6c084926f1f6e4aac58a80c905ae103435686ab18660fe41c086290e8209941d088c3056a027428f8527254503261e3875907ea03241ef839f208e0e6a067c3c7061e2f5406783df229d033e76785ad036e05bc8be85dd05ba06f40bf845901be033c2aa40df88b24abc33340c987da10f2054c0a9013e2a648be82d9036e0f1c083816f0b16073a054c09f0aee05ec08085ed131e08041888109084228c415b8a5c813f2b04054817d0232032404f80df0301038e07190f310da3afc7f692251485038e52c80e31525037e08480df0206141c0e48a52820717b42e0860100ce20bc1ee8a6081bf149408488e507fe18bc0818b94813f027c0be80a90232066c8bd8ac522fa45540a880c90212042c2838a5301c62a3a04fc17d015204640cd917b158a45f48aa8151019204242e080df013d032608c80a9119a2b14064812b02a6055c283830f156a06c450241578bda1704300806710661dbc187870d14261bcc1db872a82a717b42e08007038a180441788311d7e3b1487e83d121ca29fa095c15306c604aa064c17d0152046400380c8823344c408c817d077a04242f285c1158a)) (q (ReplayFast.packedGroup 6 0x43640b5817708561d5c0138841225d00be10190d902d60544786830f0db6453418583c7005e0ffc3778b991dee109c43f87d51d8a3dcc51b83e724920c741a483db068e0b141db89e0805f02e477b887f0f961f540338a39142e0fec01783b70231019e77b88810ede21fc40a84270e1a17cc379910d04821ca489b80b7076e120c2c28a028043001c01085570cad008604e80070022019c01092b513b900868aa816b1e0a0f1c2f3840b1866004427a86db0aae0814110802103760f9a010c6db0022102c1858c3304423c148aa816b0bce13d42ab820507c2476413780b1019d0046010804722b228fc0238021002243640a886db22b21094024cbb3150100460108047014a02a436d8ae122b201244db8a6d00222a0a024c049008d02a68ac914d14fd029602391590042231a04ec73708162d2a010c021010f2b840234067800e2b2a010c0470db6008456090d902a22e62010c047009229a4023804913be011c02488eb01f2080c2128021008e01240728ef710fe220444188850fba1f443d78b3f0446065c54c8a3d08520f1c17892b2809345340614047800e2b22010c021159a1d5c87c86308043001c56b80070db645540a8802114aa26b43378a628043001c55e842522aa05442da800715a1004607c822880130ae442f88611d7e1f5488e8752800f00240248006801300441888021008e01242f680090385011e00488c6804300844b9800980120c4400840098bda002402385c70c0a20c43cf918b111a17b48ba80491215011e4c38021813a008453e809d008e2a640ce8ac500ce3b044e940478022033404e8047019202a405289d3013a011c2058011010e20bc5918575154d0296066809d158a498c04e8011008e03244e940879d7e3b0c2f29093251a3b2480080f1032e1af43838fbb089a06140528086819b02a42f6809d00222b040b086eb10660c3c3cc81e914210326205836e813b24d4004c01106160022024c30b0023297c04e85ed0022042406685ff01ba1d640088109013a032408e804700922b141bf80e5262e0c6c1e28a9881bb0274008804700922b14072810901ba28ca064c09d0bda004408480c9019b43044c340c9813a011c89388e2813b24d404e811d0012111406484250d4e261a04ec935013a1094064931f01c1032606680c912690336054801100ce2b1421280cd0dbe24aa066c01100ce2b1436d84cd0352037a033d13100cd02a605488e28023274c06680e3013a004449a84d914f9038e4c380a90199038600486950889033606689d281bb0adc212922507721a5443f86490b32096a066ca5f019a238c8eb86d50dc63b0c4178609158a15d429340cd842a238a064c0e50011031618783ce8153449c054403f807e064a060c05f03a102f669182871a2d02ee1ef930a80d311dc6308069045902a604e8304813f1a6427d409d862e002204cd0790235025e3868434811f0ff43314073880e19c2035c5cb09cd00fe494803e80cf102c11a40558be24572024c40b043900860ed802080230cbc008404783b603ea01fc3ef07ed008e2548be6801328cc0048583154e011c02a803f0bde171c0ed80490b8e008a024c76d1dc100fe02385ef00aa1a840358007008e00fc02a806700e617bc35084010b8e076c024860502c620bc4188ec31d7e1e7c98680bb01fa0c3c45f40738bde1a8446540678012177c20680470bde0154350803f000e44ac465868f008e0154004806700e501ae01f88ea80ab002436d898100aa00fc02380090db6227c2848609105e3b0c8eb853880cf08e43408db4807f0c645088055007e002400385ff00ce29c411c87591b763ee48998705219e434c943809e80cf00fc2ff868f0eb21a046fc405580121b6c4bf8955007e002400385ff00aa3ee412690cd049e3364005861d0aee11ec3ac81fa80ab001c00486db12ea1a3c033403f808e0024003840d0bbe44ac02a806b007e01ce2e384270d2a15dc50c406b80aa15dc0b740678db608e41db89810d0238642bb898f0e1a2fa471940558db6261a028c06b1eb100260048a32807f08e41db810480130024560402f950608e450b400980aa17bc1cc802f0afa0154004803f000e1c04028840b0b824c1c53f8a69061e4b0404b4009801200fc475405580a200bc004809d000e01544d888a700e617ac5cc806702a2141c81185e51399015601f809d13bd014602385ef00a201540ad80470bde014402a83fb064200fc4c84055800e1b12023c09d13a500fe01785c1013a001c01f805522aa3c140a8816b14fa011c2f786eb106220545888072808f0fec05c85c10de617b40478507139a0384023857d158a1494588870d221a204c40c881b102a0f5c75f881d0f9a1f6443082cb0ea2156c0928729047a3eb2047c10b00e715f45624055807e0274003817912ea2d544da403f800e00240178051013a45540a888a5118e17043798427221a15f4470402f800e023c01787010bfe29c43ed8072805f02740478055005e0024003803f1e0a45540a885c1138a17bc98386eb105e20c43ea881514e21bcc0ab834b013202a45d34099a60e0264054c30f14a1026675f8ec30172076c2ff89e5055610ac84983c706b612ac07985210a15023e02a8009000e023c38080990bde14242ff80a90de64a72054c5090b8218044188ec524ca001c5434099800e) (ReplayFast.packedGroup 6 0x4de09b8e8b192e071473c42318d1e087a116ce9f03b23272114c1d103d2324a113cc511bbe088e0e28de88443329c74b81c51d01087e0a9819c8197189430e8661019508766d99315005a31f209bc1371ce6072c641413783b204da10cc1cf189108560948c488427057c0b0894282bb26340ae82119506057c4bb420f877e101c19192e70d1e3c0414c850e8407377c6f981bf1bd107e66ef8df903a237ca0d8caf30ade143a0cec19d036237640df8de2836307440e48dd4833b37846eb81c31bd5066e0e28e8e82eb029c0ba418380f631420bac68f023500460088ac4827b39ec74681c51931043e058810e825337ac0f48dd68237046c0944137991a06fc64b413399f6073c67f4129988a312c0e18c4681270e8c049411b823637640e28de28237073c0f48dd4822b32fc0e78cc2821f137c26141078cbe014c34987c10f921b9c66940d78bee3d2a04cc117022a019499140939dda0e82003cf93000d023e0058460811b059c09e4031811e2b3401880470a2e04a418b875702120232047c4f700622acc09482b70d4a448443a87cd03f2011c20182cf01723c344c3408d811a16042ec911b011a2cbc414820e811b176406f8bde8063023402380310af6449c0948319062e2844047842514662b144e98987056e43f438682030802432443f888101ae0f6c3b78a990e521cb48a686e106662b3453e80d9080e14dc560408f808e1614018408d808e145c018857b06320c4418b85f922ca4c8c2c2842d033a041c767808d01321a3c0348a110362024a018c08f126a043c18c8129008e284499181970212449c2128acd130e0eec3168031158215fc864410f86220c64094804722ca1454508843b026610b45628579230608cc03f92191531023e8938047011e043c49a8757158a2b344c385730d75043e49a8047224e023c08787570632498c4a689df02361c340ba857f139d046e47d83bb1339043e04780f506321a3c21d84370872449c023851702520c4418b89d31422432406b8a99023629f4191819b0306343c790820124ce04dc43e82db046e043a047d127008e175c28b812906320c5c88d808f0afe1a3c107829d0e32074c54c8ac50e22274c50881a72192368a107ca7d13a62b1408dc9350846046c4c3408f841e0a745198ac5158229f41088a11076e023a108ca7d04722842047c08f130d083e54c89d314222b142ae8ac0841b2eec981837a840334dc6878ad91e4107ee6d98003187e048c67b405180a23efa0fcc401228d024e005809304a907de313839683eb152c09741efa1922672003c47f000d07ae23f846883d31244553407d80fa2a9a03bc077154d01d603a8aa683bb141455341d9891e2a9a0e8c48d154d073e2458aa68397122455341c9890e2a9a0e2c485154d070e2418aa6837f120455341b989262a9a01fc3f1007d05ee1df817a82b712bc0dc405380a6056a09fc1ef027d06f618a804681c70f9407140e18c8603820ddc16325f905a6202816883172eec0c540cb9e3a032c3a341b9926a16046df40c7933203e44f3407b80f62a9a035cbb300d61bb42e583d1102e43ea05fc0bf018d017e02f92171ff607420dbd18108f106d633c866d025d06ce553852d1bbd06c669b812e83531c3447041a5a3962ea4073419d8bf248120cdcd37262501fe03f8aa6825f12f40978aa680130ee438685f10011046e0ae811a832700442bd8ac4831b498c56241858eae13b430d41818f623bc20bfc5610b19031e44b84d712e102fe05f80c68207040c17b91bf1751056684c9312821317e410385d90e624c8c198913d0eae18540ac84dd021105f62b9845c82f70c8c214925882f3101c183416582ca29f20bbc431237e08c40e083e882eb1bb489c416f8e1a0d4a0b5c543031d059e310933682cb1bbc3798ad282c71764023415b8cbe413a08cca7d02ba04620acc6110ac5055e13b838482ab369465081dd1ad1054e2529096827f153433f412f825e2e041d587e8826b35d462681dd1a79025e04b8000825f2e04097848f09023222097cc7f091239c2095c5a7214d00ae0159134824b1874974411b87724b12084c5f90c3604240fa851a823329f40b0898a821b14ac2978190821704fc124408d811a024c0f981f9026e04cc7994109a2ca17e409a861a820b0c2c5194103840e0bdc90f916c80a34a6c0288a888203189c3fd826e80b3016456240fd8c3a49ca07dc30f14bd03de6cc8e5b03be3572079c4d5139903c60d081a3137d038e1f9800506d503862598f8081bf104c3a586e101be0cc40708935229a161456089d315662a9c5628a990b921104292833518c903861988ac113a619dc56240df8bee15e430a85170a35001e003850c81bb1004106406d80da017c25e40d58c2612f2067c10d24e1033662880c983ba350a061d2711dc502de056812f255102a60af85cd0a4a17cc1018343051e083a052c0b50a89027604e89b30dda26da04ec6ef01a9019e27590ae80930044562802f8af6011a010c021142e1bbc4f640218dda1bcc4f7401180420044215914b22ae45643ac40218022008403390d902a21b6c570802f13622a1c2138048805f1b6c008802100ce43640a88ae1005e02741ff86ef17322a644eb831f075a1f4c59f409d93be3bdc44087dd167e2a62017c6db00ce43640a88ae1005e277c5cc89d680cf)))) (q (q (ReplayFast.packedGroup 6 0xb8c214806a812f03540238089011a0c4c78682df0afe017c04f811d158a24d486c815100720024043829d00d61c640b88cd524be12ec25b809703f503560238089011a0c4c78682df0afe017c08082d501ca24d486c81510072176c04f811d0816021c10284370876184c307810701aa0082083cac500d61c6408640d58676041c579836519aa06d202fc0e521b23c3401c808704e2051402f81d31f4e1a0c039810701aa0a72080c04701123c3404682df061602e486c8009013e102c0438101030e15e456280f9072a0cec19183bf02ce3f6a080c047011224d4786808d06264364004857900722b140d08127023a0602046c047011224d478680b921b2002404f811d01a62b1406f8101034203e407d808d02e606062bf846282e700e4093cc2f0afe3e9a046c40b010e061c19d8323077e023201fceff007d040610280870816047404f8009008e3c3486c85db0112034c06f81010afe049c1df843b0e02118c04e8caa824f10a48a7860f00420cec191808c820310a41878417078a04042bf860f00420cec19181670e2a1bf4311836d0ff6086a07cc0f9024e470a0b8c70d187504360b989b880d7068c0d089c100d626ea04bcd6d0e3235cc13e809681bf0214069c579008d022604480468013011c0048935011304740c9400980f615e4042807b00f2076c78690d90072176c04f811d0816021c10284290afe15e45628009087a183c010832302e20cec0b386dd1e460db4002821b05be34342de8089061e4772010c039032206647d38149028e0e6c49483930b7a1ec4171869b0ff500260ed8151078a0efc38080211f4e00240d08d76801326544cf83ff0dde0022062c5f71e1a436401c85db040a16f4044810c813f45540dd811d008e064c78280df03ba034c0c0809f010e106c0c285e9126a05444e981e71531027e8aa85e708161d2c1ab854f0e6208140de912f07f2031404f4181a2aa179c205874b0a9e011c0c98f052246191c3988205053a08243818ccd0c3e0fbc17c82d70dae060206fc1bb023a011c0c991551e0a077497c85e708161d2c2a780df2561077687c81bb8eae011a003c00703d502b605a80ad1e4d06c602d88e2827b30cc8518672826f3be40ff402d8d1e00b4780409f813e0b02083c323077e101c7048178815f3bb40d84089840a101c214832304920b8c05791d880eb1a3c016868680b7077455940578c26011a016c2990059014e1208dd6805b19140dd80751b660abc321863f0c821a1430e827700ae397473b8ea51c8a00b482687b30d9a016c82083751a4a3bf4029405b837601d431f80570c861a14158824480af3bf432281bb00ea36cc15786430c821a1430e862b04ee016c820837520c2087402b808900a6345c693886f19e5022671b8e471f8204da029c053192a397c3df8fc11d4d015e3e08f45048602247308e371cbe345c6c6869305de015c7e08e6281130cf46f7405b8c8a06ec15786430c821a1413b805b0f823d14158810680b70abc0dd86430d0a09dc158813d00b6022209ec25518c5016e02d8c871d1201343df865f04be04f46db83770442365202dc05b10563fe47d18377027a47542b68c35038a364a110c56d23a904de3918e48820f36cc10e8137209a02267288e55038a31ba03ac6b105321a14018851f0c26187415786850062147c28d85d70c8a190c31f864104ee01d41ba8107049e088c6428c9118f23174635802d209a1ecc366882b217e088461e4075855e1a14018851f0c8a190c320827700ea0224127c26519550226044822384460dca044cc85192231e462e8c2118d600b4826824f04b101d632082af0d0a00c428f93210ae601d431f8d090c8a43d4278407580ea022414c8dc681131a14044422185d6473a03ac685011201d2083c0b5015a13f203ac61d0d0a041c1ba9031023a147c31f86411a12146c26282af0c8a190c315827700ea098c358822118f232a46428c5d19221a4c016904d0f661eec12d8dbc84c70ac4655407580e201d4110826304cb3a0c0e28e9a84c7013431582631ca638a473a904d0f661b347d18ff91d0a0ddc2a44263838a3a6472c8e2f0cbe1a4c82687b30f761d7412dc7f708a21ba456641078d0a40c431f8641055e1914321862b04ee1ac4083425998f232a46558c8518ba014c016873c820f096c0838ca91956329c642825918b9041e03a8e051c0237f40838dba84b7308468e8d1f1a5a07143918d211f8234ba12cc02d020d093e3d986cd049d095e02d8354848b091473b42559c7e0714720424fa17e0bac7d7424d8aca11d2122ce87038a324a120cc49038a37820ddc68503762acc0ee823f8062238a0ddc6430d0a187401888e3037609048208c45008e01ec11f42418c8606ec34282b1047b31140e58dd483771a140df81d90c7e190c28084c50c8a190430e862b037608f41588c5683770764023904108ea3cd4830857315820abc02381bb14fa1bcc63a83b9047f441c49a41bb83764bec19c8acd15321bb463a8c6906f230e211ec02d04ee0abc1588c6d026e0cf48268a7d0f7606ec3fb8acd0dda114211dc56716d504a610a8129188a07446254129837204a211ccc2903923092094cdd903b204a211bcea919523acc0e593211d3108d6876907f18c23bc20cdc19b046708cc0df81cb190908ce64881d91ce9066e64d819b1bad) (q (ReplayFast.packedGroup 6 0x378410c8dea82bb32140dc8e7e82a72ebc011414996f62dc40e181e916ea054c5724143806e133a0a0c42d03a504d6108832f02c20572014c68f095e1a3c062813506261a3c06282e5005104d60958146809b013409a8e550372395a09ac1cf0396396a075c23901d635640e58d5c81f3012c2c640eb847209640dc8d56811b02347508c9f03963a4a056c2fd033d01f61918eed228a48e2025c031020e0434080804b015a00040d4807b00fa1c3448240ad815a041c0808031014e04345358fc10235012e08381010062029c0568c450096312c0e8821501b7015c62840ad8202036c02b81070062029c05689350362050462440ad815a0404075807d142103ae05680310202041c455807f111902b601881010d1e041c0538c4b01b6049c018810101ea015c08380a711c615042a680ad08b203ac086810115ca312407c81c918321c5c62340f98a8203e42de8b7314f5036e01881070202036a098cc4b0392311a06dc935014e060c471407781b6095403b81cb1941036e7518e8f039e326a03bc1c904a901366378c6d039231c2025c1010d1d010e11e81bf03b2311a014c667012e02e2012c70102ca30aa00dc029003600946458c9303923272012c0250372072c74840259d3e073c743402391d2027408e907d0082153427584db0046088c3108025029200bc298402980ae37f2012c041029221a497a401b803609040128057194e07a402b8eb0804b090400d82290459006e09a80250086012c79a8ddb02fa3934026801b04ee01dc06d827f213200a48f5810d1aca339423a8c610e2e41fc87686531b4234a410d8dfb06fa050c055820a80373cd47268b7f04ce4cec7e08da11bf60df409887c10f8a3d143ca81b70aae04b42af810d2032404484c8d6519ca38c43e1801b0c5618741218479065e12720dbcfc11bf63cd4726933b1b4204c43e3877b16fe093c74f808f0e2e15346948d65024646620becddb00174c8479f800b021a4b9209acddb053605f400584790c3a043422d404397fa2f64321804281af20f431d404b804a320464e86430cd6012c5b2845e809719ac3218b0316fe4c8479f8f3506ea002c6338c1f08c2035c26d84e31926306c0908f71201e02ac65182771fc100960258c8104c615ac012907d026a0992012c263021a426462d86330ad630dc2b48dfb0abe04b4581867d16fe404460d8f35004a319c06d81310f823d14121832f0e4232947f781b684c7023c2a582691949012e131804b035b00c40a0c07b11c5012e0dc8b7f04ca093c133826b0aae04342b4856b213237ec6cd8db3262a3cd40258633051239141be81310f821f147a28795048640640d6832f1abe05041d2426b96fe0994127808f0a963a94134cfc108d5023e23b808f08e9099e0178107030211dc047c61d011d099649a8107005e09ca127c09d023a136c12782230abe004e23b847500264b72131c1b91cee015c74042059a7a04d40808d7503be08146e7426189622df212dc465014e09dc158829705460ab46a38d5d1a92353412d86651fb200dc70b83711ace4a54699833d1b6e1f1c4008257204226c40d0891c84bf070c0e48d531fb23fcc6b087271a95096e12d81c903a2354212dcd59037e355211cc239184d08160188ff281d703e41028415204a4044075408d811a323c0dc8e8c84b3073c0e48c2684ab3a540dc8c90849f03e408e85410445091602b81c4848319ac03a41c5838a3a5473a81e9192107160e281c3039e3212111c8e90b79071665081c51cfd08865b3800082ab01c40ca81b902a908765dd8f748437393469482ef1d5d082e3af87c104c103b6140919c8163039c07680b103d502b604b820b1dd1011e056804684133c7c02342018402011a06bc0d7008d026604c804683f70aa4023415b82b6011a0f7cf21008d07ae687804682fb05f402341098212011a0f3d11b008d04ae095804683bb186c02341bd86e6011a0daca21008d06ae5378046833f2cec0234199975a011a0c9c1ab008d064686c8046830f4c8c0234027804e011a0c2d165008d0606883804682eb44f4023417397be011a0b8d0f1008d05467de8046828f3c9c023412d8bee011a093c60f008d04763068046821b15cc02341078b02011a080c57f008d03e62ea804681cb161402340d58bf2011a062c511008d02e630a8046813b184402340978bae011a027c04f000f1974003408d8392073c64c4089a20a011a035c70d05d2363a02fcaeb15de2c0202dc009023a021c0238f0d21b202e40a88089126a017c0358ac5012e068407c81e501f61e6c053878b185e04b40a2868301aa016a035c05f008e0224004811d010e023404e80a70d1e01ac08e80a7126a0024617819f018a039402d851b1891031608e80a700122b9c86c8f0d0072176c102810101d602c40628a988203029c3478c4b15ce17dc06a81011892157c0e89011188904065738f4d211d0356053868f189605d462384eb0392312204ec0471e1a02e400480fb092a025a046c04700be43647868009023a1fcc5e3808d01f648bc04bc08713a5023608e805f008e43645e38f0d011200242058ae70bb608142b9856b0ac605d4271829480d707bc625405f808e15e408080471e1a023416f8313011224d486c81510072002404f811d010e0814562857f00be025c380819108c602740a38c39160e) (ReplayFast.packedGroup 6 0xba46d4400784ee1da4007868f01a624d406282f3003e00640178097098a01cc02e88e10352001c033803503a60ba46cb8da71876013c6ce400791c2031426280d50cce074c17488371b2e369c6ce8c31000d017613b868f018a0bcc00f8019012e017421d80670cce20dc56d405d801e09dc34780d3126a01e400c803f958a0eec0364035880e061c0c280652415007e00c800f04ee1914179868f0d12034c8ed8035038e09448f280fd126a009c0dd810917762d1407f401d818a1a7c33380c50032025c0338a88803300740188277001e00ec258801900be025c05c812b0cce020c0a3401d84ee003c018803b0962007c00c805f024e007490a809704ee0c6c0338080803b007402c401f84ee022a00ec00f04ee034c01d401984ee003c01880a701a600640cf800f04ee00c405384bb04ee003c018805d1a220bf403f83b4803300c400782770226003c13b803124a6030403f80a700be131425d84b1126a00fc0308cd51a221b1c81480190006411c00f80bd01ee0a1c6a58cdd1b1a3944055801d0fe24a0200fc00f126a00bc562806b003e0484471401f803e0a1c67681df19e9007e68d8d1319e2007c68a406b80d60a1c6598cdb0ab23382035cce7196a1564671403f801e0c2c13b805f0062029c25d804b24a6030403f80850f1218e403583a11f6619cc01f406b926a1c641dd8d07158a01ac09080f11965021649a82770062494c060926b00b62b140c8846315e61c640d482e900d6362c04f82791b0d020601a83b480ff09dc0078031014e017c04b84b10616019c2d7814724d6016c471406f8b76026c0f5405f80620314053403b8062029a017c02f094600bc252803b005e034c11d404d80be2f5c1ea827b176100ee01d8497005d00ee13b802f00fe013404082770c3a11bc239803b018a01bc01a918d004e49da01dc8d7018a05440f581cd00762bb4260825304a2003c00b834d042e053c1c58140810300bc13b80c500fe013403786290c960544069847d05ce00d4963835d00620224981406f812e01ba03fc0c5012e19ac24c86450c5201be25f860b15b207ba036c70d18ed01360178277092e034c0628035040212fc2d792c70062003c49a856703ba2b1493b81511a1a00ec30e8167016211f4287808700b601b40d482e9013d00d617082df02a100be1208f3504ee00bc01a9227005e10ec13b8035001e24d403f8c50806b018c01a804c805f00c41208081001e04b479a809704ee00bc0ab80671e6a015c037408184ee01a600780f8805f00bc0534067887602e2026c03101450126069804c807b00b4000401398a237e40e78de8802300c4024400f805e039400780110086004c158821e802708c40214011801e023c07280130d6206cc034808f002607cc00880e5005e3bb42508717012615c41ca4013823a0274007808f00d200c40728107005e019c08d8eed0e2e052499d8fc10302004c1d086230446075c087803c80cf003c04780e5004701d43358226801f01a4018801101ca041c0ed800f11d2027408e8081004601d4347903102b64b9477c82990c4a03ec26d81ff24de053459485bc8047041c072800f03e205d4034808f014a041438080810046061c216933b032608840464023820e039400781f102ea01a404780a5020a1c04018808100ce4264008811107c6008c0ff933b022e0212088c10701ca003c0f8817500d2023c05281050e0200c4040806721320044017843d18660fac01181ff02224cec0424105880e0562042cc51011a43d408a8133023e2322040c0e5011e01a4018802f03e600dc09e8084801f041c072808f020a076c0b48097017203540078f830a320202007c00f01ca099c0348136801f023c0ed810701ca05a404b80b901aa099c034802f03e6014c016868f25ca0a64098800e811f00c400880e5020e00bc0dd8057024e05c4047812903e6014c972800d086e47440b24137826e014a0b8c0e500ae010c0f98129830e06ec0b2404380860904094416982b60984132805282cb04140404069878e00bc0424011805e01a4188801080d305a421580e5020e01a40dd802702ea10348a59181087a07f40c08053172e046a034c06900ae041c215914b0e020594702408d9bea37940e78c5080d305a421580e5005e05c438c8081030e01a421f81f3011905c60b88081805e2b140ed89d3130e0204566416985d6039407d868e814b0f7c92240418082081c0c280a5036902ce01880b305ee0262098c429073a0f7c6194105805e00c400840f181e2274206cc1050cee03644a34105a4c6273a06cd1130cee2752054c10d16f9027e6c78da30e4e36a43278d0c8103174c2f9870d084e2bf406c8ef721de21fc442879f0f5e05a41124053826205f2021c04300a5015674e8ead039632b2024c04911c6015404f898680ab06c402a80d31589015655985d10092015449a808113a602a42138ac10b9e29f40dd882881030424024405581ca06c2024c055010206dc49a804911c62b344e9898707221b440828a5e836f02044e981b101a60632040c081126a06c4043810107a502060b8808080ab06c455a81b7010e061c21681011306065c557840521ca444c4368935103a45e402a8ac4836f034c4e38ab5158a236c91f92631dee048449a887f00921e7c5e88982826304c40e581b91bc5060e202879682fb))) (q (q (ReplayFast.packedGroup 6 0x76c03c80310d6e0104028cb3d01063312020c18503b600ec0c3806d00f210b402f806302f2034c5d44031801a0614185808a800b103c002824b00fd004604b8040801f003c0268986801f003c49a8011021a0632008c031001e0044560806700a2016a033c90b222628d2028c7a510f22b3420290e5158100c60dd80510006065c01885b70f3900c60078011251a1eac3cc8ac10062016c48540518022034c01480670cee057c02880891461019e0149263157d01462fa80290f3a3b0c03387a10f3219dc0af8a5d00d60c3c50740118bea0c2c028800f126a00441898a5f00e62842028c1fb001e24d4566926322262b140868ac0808303140284031835a057c0f2402180620082004c0090081022e01880988113037411f408580624a52041c031017d0206004816a80ff00240bb407b82da08fa03cc03124bd01de018926e80e70d6411f407180622f1a037c03101d101b6018883880d7498411f4067a3d208fa031c0311a2101860188d1880bf002491b405d806200248e8405b9faa08fa02cc0090db1015603c823e80a3002405c404580120112027c187030a021c20383bf016646fc2dc80f501c604fc0d58146807f00c4347800f007d013602d823e8087036c02140458e2e3184117403f861e1b0a01cc56d000500ce02b812e805f058c065402b801e0cea011c05f027100764748198802b10cc0814013802a0cbc00981350e02003c0c786f31a7d005656980138ee6262c37a8161065e1c040078456801304b4562802924c600c400480d51149002608e80290012068406a89d2801304b41818031001e04b406a85b30b6210a4004801d0276004c60e8c1900b60834204831306160b8c16a82df018e00ac1c38a88802700c4007812d01aa2eec21480290b6616c4009821d0182431c18983c5002a0ca40c88cd5061e0e7401182c107f2103408080d8804704b42534009806204b4014807b00f20024038800f01aa049c080829d031e008c19b81e306260f1432d820d02763162011c031001e04b406a8d3b1a62048c09d8cea803b049c6bd401b880e061405991be8033003c2c64017801e074c6bd80030202273c0d081a71245004e01892530181002e04a8091002d000e01480190016076c5e481db0036006401880030016004c01981af0365004e0098d7a803742940054019801e24d4018800b000635ec10181f900c60acc81780139ba6077c6a140038062003c00580a7055a002c01b80a100c20a1400c801b1af600bc0018557021a038476580230026096c727919d1cd5004e0058d7b0392097c73280ed1c95000e017800b006e02840309295050a007400c801b1af6000c7ec8ac5126a03440d180131ab6072412d401383be396473680131c7900be83e8019012e079c1b440239cb23a543938e9a803b002c00782a3014d006e13b800f014d006600584ad006e35ec0078fd9023a029c0a9874902860064054893508ba2b1410281a1062603ca00cc00b1fb203d43588b39171e136c04e811d001e2f940bf82228017003c00580190036008c6fc401b801631440f481bc8033054c49a80cd1af5002e005867d00ee00640178c9b03a2321433e8077001e00742c68569195a11e47f7801a805f07a40dc8e7d1f823ab43908b351d55007608684748033002c33e807701ea19d400e81e9037239f45fc8ead00320b1a00ec67d00ee19d407a8c9b161632b40e88c850032006e3908caa80331874312800f0a96460437e858d08b6058c10484e1211d002e6bd800b1936328400e866d0cd619a400d8c6b0466324402a8dbf0ab20df4025827700310076005801d0022326a00ec00b194200a464d801d04663be480682af01fd007604b803880371894336866b0cd2001c6358c9100aa0df42ac8018801735ec00d8ea3007e3be46b1819502b6002c747802d1d5a209c312866d003a215c725401b803600bc01fc241033500be007802f126900e612680b8805f35ec77c80c880370764007815d003624d483e8154803707640ae8077001e35ec00d8eed06d2393c0aa871721da41fc6958eb7046e0bbc2d282350b2d006e602807701ea04b408685690abe404484c8eb7070633a471a8f350036393c31b82c9045500a60078934804300e498780e6803f067402b81b280333fe47f382568027035c7fc4007803200bc0038013025e03141224013803e031400c8057000e00bc009401f800e006400f802116d6013413b8d371a8a0b4c1df810a804300740699047003a034c02c401f81be00760038019005e014a003c03104ee1a3c0698bcb04ee1a3c06282f30096025c0038523004e007421d80670cce00a493a401d84ee1a3c069804b000e0314179806f001e24d400c8097007e10a400e83a1017620dc0e386670042064408c865b18460784698401d800e00fc00e82770096148c013800f0d1e034c00f80191776013c668804501f9013e13b804b000e003c01f801d0d1e034c5dd8fa70322007c00c81c7041a01161858050803b09dc025868f018a0bcc037800f003e006404b80d5010e061c0c2818f029a405c02380c3048e01142de84e5003a384201fc2770096001c29180270d1e0314179806f01a600640078097007e03540438187030a10b48e5814b013202e41858439034a3e5c5f181c6807f009c49a82770096074c0278079007d013e56281a91192) (ReplayFast.packedGroup 5 0x308c0d6805501a6265412e899a8023003c4e7800d000634e2006c00f00060644109400b801210a40018007080e2bdc1df81790646038c00692d524d20e7c287828d001647cc02a8af10f6100261d383bb0022003c1dc83bb139e000c0c88943132a00240af8313061e058c0ba8027081a06ec5a781730c8e1c0c02c91dd04dd0046005800d83760a72005c00f0646101c001838f139e0644934850f051a24f4889899e8013003c1dc89cf000606444a1911314fd000e01181db010e00240018101031d000e0048187030a021c0ed8003020201dc0774003830e076c0a2818500ca002c0ea8323077e101c00181bb061e033c1858015015a062409287330e2a143a005c0d30013061c0a2818500ca021c001800703b6002400880ef0cfe003400b800b0ad600ca005c42d0015005e0ed81d5015e083c00f4011801203d40c38145030a01940ed810d00360752005c0110d1d002621680f5010e076c0c78009035a001c021400383b6002c026818f0006081c0c2842d003a020405a804b00230c3c02e40038016076c026818f0202002c0ed804d0022062c00140118016076c026810d031d002e0268035002e040401a8011077e076c89681ed030e002a008c035002e00440ed8407248e00d400b8021020244b47d88019061605ec0054019806a005c08081db00de101c923912d1f6200640158026804300d400b8101005a101c923803503b644b47d88313004200dc00c802b805e002c7fe802a806f00d40088016805b101c9238035002e076c0138313020244b40108fb100220066007800700f603cc35b8cb71836078466f4017880e01a400c854d07922b149238017005a00ac0054017880e01a41e49247003214cc00f80af002d00d6203803506c2491c0699077021a001c0ed80030b4215ac10781c4806b034c086840703b600d49238037005a01d4336850f0b42000a01bc039168500d601380d3021a06b400383a707921a3c6508031835a43244ac8a1b03062852011c00f13a5001e007800713a5002e148800f02dd001e00381db0076016c0c24007800e042404381010025001e0c381850212076c018800b007601e4069802300c2416c027830b07ea001c4f5400b830a076c02d81870062002c0ed80d323960614187808a8017061c0c29183038200d400584b1008d00d60c281db010a00dc022803f003d00c60ed80310082012c1e482a300a2043401a4051830e05e40808070806300c4028818503b6016e042830f00ed01460188087085a017c0c381db012a03bc020840707920a8c904838f01a60752020c031030a021c05b83130212021c35b80508063061404380b70212)) (q (ReplayFast.packedGroup 3 0x61400381ad00021c5c00180db00a5000e0008005087e00f2000c1ad0046061c0848003000e04342b58001185a009402b800b01d5000601181870ad615b4086842d0212000c0c880070232002c00080090e4a00c489d83c900ae0122005c0230212000c347807507924b5493d4009835a001c6254005800a10a4001800700122bdc1df829d00ae0404086820f00fa07d2004c0050202012c1e281ad000e29f41dc8c42800b00140048109000606440098a7c800b00248c18187030a0424103800303b6101c1df81790646038c1248015000a07dc8f84009801e00244e780030322002c00883c5129a003c0068003000e) (ReplayFast.packedGroup 0 0xa400080d3158a001418140018046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24967 : (runProg 6 (evenMask 217) (s24967,get4 s24967 0) p24967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h63 h64 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have good : Claims4 f s24967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5378 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z6664,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z162,Z3883,Z162,Z162⟩,⟨Z998,(R (R Z5634 u56 56) u120 120),Z998,Z998⟩,⟨Z1819,Z6843,Z1819,Z1819⟩,⟨(R u60 Z2648 60),(R Z7762 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z322 u39 39),Z4940,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1184 88),Z6008,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2030,(R (R Z7080 u16 16) u80 80),Z2030,Z2030⟩,(R Z2995 u124 124)⟩,⟨⟨Z501,(R (R Z5153 u56 56) u120 120),Z501,Z501⟩,⟨Z1384,(R (R Z6332 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u108 Z2281 108),Z7311,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,Z5433,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6747 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),(R Z7521 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z4766,Z189,Z189⟩,⟨(R u88 Z1026 88),(R (R Z5703 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1851,(R Z6873 u64 64),Z1851,Z1851⟩,⟨Z2744,Z7806,Z2744,Z2744⟩⟩,⟨⟨Z357,(R (R Z4994 u39 39) u103 103),Z357,Z357⟩,⟨(R u29 Z1261 29),Z6084,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2082 u120 120),(R Z7144 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z519,Z5210,Z519,Z519⟩,⟨Z1410,Z6392,Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),Z7383,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u17 17),(R (R Z5517 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1723,(R (R Z6780 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z7597,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z262,Z4824,Z262,Z262⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1906 109),(R (R Z6938 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z2805 63)⟩,⟨⟨Z406,Z5059,Z406,Z406⟩,⟨Z1327,Z6192,Z1327,Z1327⟩,⟨(R u108 Z2164 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3195⟩,⟨⟨Z550,Z5256,Z550,Z550⟩,⟨Z1441,Z6504,Z1441,Z1441⟩,⟨(R u45 Z2330 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z962 u17 17),(R (R Z5564 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1762 u97 97),Z6809,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2589 49),Z7709,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,(R (R Z4877 u39 39) u103 103),Z291,Z291⟩,⟨(R u88 Z1134 88),Z5964,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,Z6990,Z1956,Z1956⟩,Z2946⟩,⟨⟨Z475,Z5100,Z475,Z475⟩,⟨Z1349,Z6284,Z1349,Z1349⟩,⟨(R u108 Z2218 108),Z7269,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3320⟩,⟨⟨Z573,Z5320,Z573,Z573⟩,⟨(R u93 Z1486 93),Z6572,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3675,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5386 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6676,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7490,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z166,Z4737,Z166,Z166⟩,⟨Z1005,Z5663,Z1005,Z1005⟩,⟨Z1825,Z6850,Z1825,Z1825⟩,⟨(R (R Z2676 u120 120) u124 124),Z7772,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4954,Z331,Z331⟩,⟨(R u88 Z1228 88),Z6024,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2048,Z7085,Z2048,Z2048⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z505,(R (R Z5170 u39 39) u103 103),Z505,Z505⟩,⟨Z1391,(R (R Z6341 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u108 Z2290 108),Z7323,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z750,(R (R Z5446 u39 39) u103 103),Z750,Z750⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6758,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7530 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z193,Z4789,Z193,Z193⟩,⟨Z1030,(R (R Z5770 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u108 Z1855 108),(R Z6880 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2757 u56 56),(R Z7814 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5017 u56 56) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2090 45),Z7158,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z533,Z5226,Z533,Z533⟩,⟨Z1415,Z6412,Z1415,Z1415⟩,⟨(R u109 Z2316 109),Z7395,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,Z5526,Z922,Z922⟩,⟨(R Z1733 u33 33),(R (R Z6785 u16 16) u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2554 113),Z7610,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z4831,Z269,Z269⟩,⟨Z1114,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z1114,Z1114⟩,⟨Z1928,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1928,Z1928⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z441 65),Z5066,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,Z6216,Z1332,Z1332⟩,⟨(R u108 Z2175 108),Z7221,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3206⟩,⟨⟨Z556,Z5278,Z556,Z556⟩,⟨(R u96 Z1450 96),Z6524,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2334 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R (R Z5582 u56 56) u120 120),Z980,Z980⟩,⟨(R (R Z1788 u33 33) u39 39),Z6815,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z7720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z295,(R (R Z4890 u56 56) u120 120),Z295,Z295⟩,⟨Z1140,Z5974,Z1140,Z1140⟩,⟨Z1962,(R Z7026 u64 64),Z1962,Z1962⟩,Z2952⟩,⟨⟨Z483,Z5108,Z483,Z483⟩,⟨Z1353,(R (R Z6298 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u108 Z2223 108),(R Z7282 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3327⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5342,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z6592,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R (R (R (R Z5393 u39 39) u56 56) u103 103) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R Z6700 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2472 108),Z7496,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z177,(R (R Z4747 u56 56) u120 120),Z177,Z177⟩,⟨Z1018,(R (R Z5676 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1834,(R Z6855 u64 64),Z1834,Z1834⟩,⟨(R (R Z2680 u120 120) u124 124),Z7782,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z347,(R (R Z4971 u39 39) u103 103),Z347,Z347⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z6044 u16 16) u80 80),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2067,Z7096,Z2067,Z2067⟩,(R u60 Z3009 60)⟩,⟨⟨Z509,(R (R Z5188 u56 56) u120 120),Z509,Z509⟩,⟨Z1400,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1400,Z1400⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7352 u64 64),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),(R (R Z5482 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z6766,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),(R (R Z5790 u39 39) u103 103),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u108 Z1859 108),Z6903,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2781 u120 120),(R Z7836 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5029 u39 39) u103 103),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1309,Z6138,Z1309,Z1309⟩,⟨(R Z2133 u97 97),(R (R Z7173 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z539,(R (R Z5239 u39 39) u103 103),Z539,Z539⟩,⟨(R u60 Z1422 60),Z6428,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2320 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z932 u81 81),(R (R Z5547 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1737 u33 33),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2558 113),Z7689,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z4842,Z277,Z277⟩,⟨Z1120,(R (R Z5843 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,Z5074,Z459,Z459⟩,⟨Z1337,(R (R Z6234 u16 16) u80 80),Z1337,Z1337⟩,⟨Z2180,Z7248,Z2180,Z2180⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z560,(R (R Z5286 u39 39) u103 103),Z560,Z560⟩,⟨(R u29 Z1468 29),Z6538,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R Z985 u81 81),(R (R Z5613 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1800,Z6833,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7735,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R (R Z4913 u39 39) u103 103),Z300,Z300⟩,⟨(R Z1169 u24 24),Z5986,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,Z7057,Z1968,Z1968⟩,(R u60 Z2961 60)⟩,⟨⟨Z491,Z5118,Z491,Z491⟩,⟨Z1357,(R (R Z6310 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2241,(R (R Z7298 u16 16) u80 80),Z2241,Z2241⟩,Z3334⟩,⟨⟨Z599,Z5353,Z599,Z599⟩,⟨(R u93 Z1494 93),Z6608,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7466 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R Z719 u80 80),(R (R Z5404 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z7516,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z4756,Z185,Z185⟩,⟨(R u88 Z1022 88),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1847,Z6861,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R Z7793 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4977,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u96 (R u88 Z1244 88) 96),Z6068,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7122,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z513,(R (R Z5200 u39 39) u103 103),Z513,Z513⟩,⟨Z1406,Z6360,Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z7371,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z894,Z5492,Z894,Z894⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6776,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2530 49),Z7582,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,(R (R Z4809 u56 56) u120 120),Z247,Z247⟩,⟨(R u93 Z1070 93),Z5800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,(R (R Z6932 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2785,(R Z7852 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z392,(R (R Z5038 u56 56) u120 120),Z392,Z392⟩,⟨Z1318,Z6152,Z1318,Z1318⟩,⟨(R Z2158 u44 44),(R (R Z7191 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z545,(R (R Z5250 u39 39) u103 103),Z545,Z545⟩,⟨(R u60 Z1429 60),(R Z6446 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,Z5557,Z941,Z941⟩,⟨Z1756,Z6800,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7704 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,(R (R Z4864 u56 56) u120 120),Z285,Z285⟩,⟨Z1127,Z5954,Z1127,Z1127⟩,⟨Z1948,(R Z6958 u64 64),Z1948,Z1948⟩,(R u113 Z2927 113)⟩,⟨⟨Z469,(R (R Z5084 u56 56) u120 120),Z469,Z469⟩,⟨Z1344,Z6256,Z1344,Z1344⟩,⟨Z2209,Z7259,Z2209,Z2209⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z564,Z5296,Z564,Z564⟩,⟨(R u29 Z1477 29),Z6552,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3570⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨Z991,(R (R Z5626 u39 39) u103 103),Z991,Z991⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6838 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4928,Z308,Z308⟩,⟨(R u88 Z1178 88),Z5996,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1973,(R (R Z7071 u16 16) u80 80),Z1973,Z1973⟩,Z2990⟩,⟨⟨Z497,(R (R Z5130 u39 39) u103 103),Z497,Z497⟩,⟨Z1368,(R (R Z6320 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u108 Z2273 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3352⟩,⟨⟨(R u108 Z606 108),Z5361,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1499 93),(R Z6626 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5380,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z6668,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7486 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z163,Z3884,Z163,Z163⟩,⟨Z999,Z5636,Z999,Z999⟩,⟨Z1821,Z6845,Z1821,Z1821⟩,⟨(R Z2651 u56 56),(R Z7767 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4942,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1186,Z6012,Z1186,Z1186⟩,⟨Z2041,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2041,Z2041⟩,(R Z2996 u124 124)⟩,⟨⟨Z502,(R (R Z5157 u39 39) u103 103),Z502,Z502⟩,⟨Z1385,(R (R Z6334 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u108 Z2283 108),Z7314,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z5434,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7522,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z4772,Z190,Z190⟩,⟨(R u88 Z1027 88),(R (R Z5757 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u108 Z1852 108),Z6874,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2753,(R Z7807 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z360,Z4995,Z360,Z360⟩,⟨(R u93 Z1281 93),Z6092,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z7146,Z2083,Z2083⟩,(R u60 Z3056 60)⟩,⟨⟨Z522,Z5213,Z522,Z522⟩,⟨Z1411,(R Z6398 u64 64),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z7386,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z907 u17 17),Z5523,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1727,(R (R Z6782 u16 16) u80 80),Z1727,Z1727⟩,⟨(R u113 Z2551 113),Z7606,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z4828,Z263,Z263⟩,⟨Z1095,(R (R Z5821 u39 39) u103 103),Z1095,Z1095⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6940 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u1 Z408 1),Z5060,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,Z6200,Z1328,Z1328⟩,⟨(R u108 Z2166 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3199⟩,⟨⟨Z551,(R (R Z5269 u39 39) u103 103),Z551,Z551⟩,⟨Z1442,Z6510,Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z5567,Z970,Z970⟩,⟨(R Z1763 u97 97),Z6810,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2590 49),Z7710,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),Z292,Z292⟩,⟨(R u88 Z1135 88),Z5968,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1957,Z7003,Z1957,Z1957⟩,(R u60 Z2947 60)⟩,⟨⟨Z476,Z5102,Z476,Z476⟩,⟨Z1350,Z6288,Z1350,Z1350⟩,⟨(R u108 Z2219 108),(R Z7271 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3321⟩,⟨⟨Z579,(R (R Z5323 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1487 93),Z6580,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5388,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6680,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7491,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z167,Z4742,Z167,Z167⟩,⟨Z1009,(R (R Z5664 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1828,Z6851,Z1828,Z1828⟩,⟨(R Z2677 u120 120),Z7773,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4958 u39 39) u103 103),Z334,Z334⟩,⟨(R u96 (R u88 Z1229 88) 96),(R Z6026 u64 64),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R (R Z2051 u39 39) u56 56),Z7086,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z506,(R (R Z5174 u56 56) u120 120),Z506,Z506⟩,⟨Z1392,(R (R Z6342 u16 16) u80 80),Z1392,Z1392⟩,⟨(R (R u108 Z2291 108) u124 124),Z7330,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z767,(R (R Z5450 u56 56) u120 120),Z767,Z767⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6761,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2522,Z7533,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4791 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,Z5772,Z1031,Z1031⟩,⟨Z1856,(R Z6882 u64 64),Z1856,Z1856⟩,⟨Z2768,(R Z7816 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5021 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z6126,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z7162 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z535,(R (R Z5227 u39 39) u103 103),Z535,Z535⟩,⟨Z1416,Z6416,Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R (R Z5528 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1734 u33 33),(R (R Z6787 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2555 113),(R Z7611 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,(R (R Z4834 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1116 u24 24),(R (R Z5830 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1930,Z6946,Z1930,Z1930⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z446 65),Z5067,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z6224,Z1333,Z1333⟩,⟨(R u108 Z2176 108),Z7240,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3207⟩,⟨⟨Z557,Z5279,Z557,Z557⟩,⟨(R u96 Z1451 96),Z6528,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2335 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,(R (R Z5590 u39 39) u103 103),Z981,Z981⟩,⟨(R Z1789 u33 33),(R Z6817 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2604 113),(R Z7722 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,(R (R Z4899 u56 56) u120 120),Z296,Z296⟩,⟨Z1148,Z5976,Z1148,Z1148⟩,⟨Z1963,(R (R Z7038 u16 16) u80 80),Z1963,Z1963⟩,Z2956⟩,⟨⟨Z486,(R (R Z5111 u56 56) u120 120),Z486,Z486⟩,⟨Z1354,(R (R Z6300 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u108 Z2224 108),(R (R Z7293 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3328⟩,⟨⟨Z593,(R (R Z5344 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1491 93),Z6596,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R (R Z5395 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z6704,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2478 108),(R Z7500 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z178,Z4749,Z178,Z178⟩,⟨Z1019,Z5678,Z1019,Z1019⟩,⟨Z1837,Z6858,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7785,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4972,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z6052,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2069,Z7118,Z2069,Z2069⟩,(R u63 Z3018 63)⟩,⟨⟨Z510,Z5194,Z510,Z510⟩,⟨Z1401,Z6350,Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z7354,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z6770,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z7555,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4801,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1035,Z1035⟩,⟨Z1860,Z6921,Z1860,Z1860⟩,⟨(R Z2782 u120 120),(R Z7839 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5030 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1311,Z6140,Z1311,Z1311⟩,⟨Z2136,Z7182,Z2136,Z2136⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z542,Z5240,Z542,Z542⟩,⟨(R u60 Z1423 60),Z6432,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z933 u81 81),(R (R Z5551 u39 39) u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z6793,Z1749,Z1749⟩,⟨Z2575,(R Z7696 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z282,(R (R Z4845 u56 56) u120 120),Z282,Z282⟩,⟨(R u88 Z1122 88),(R (R Z5848 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1940,Z6954,Z1940,Z1940⟩,(R u49 Z2908 49)⟩,⟨⟨Z460,Z5075,Z460,Z460⟩,⟨Z1341,(R (R Z6236 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2182,Z7249,Z2182,Z2182⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z561,(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),Z561,Z561⟩,⟨(R u29 Z1471 29),Z6540,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3563⟩⟩,⟨⟨⟨Z153,Z3876,Z153,Z153⟩,⟨(R Z986 u81 81),Z5615,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1801,Z6834,Z1801,Z1801⟩,⟨(R u113 Z2614 113),Z7738,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,(R (R Z4917 u56 56) u120 120),Z302,Z302⟩,⟨(R Z1172 u24 24),Z5988,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,Z7060,Z1969,Z1969⟩,(R u60 Z2962 60)⟩,⟨⟨Z492,(R (R Z5119 u39 39) u103 103),Z492,Z492⟩,⟨Z1358,(R (R Z6312 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R (R Z7301 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3337⟩,⟨⟨(R u108 Z600 108),(R (R Z5355 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1495 93),Z6616,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R (R Z5413 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z6726,Z1553,Z1553⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7517,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z186,(R (R Z4760 u39 39) u103 103),Z186,Z186⟩,⟨Z1023,Z5691,Z1023,Z1023⟩,⟨Z1848,(R Z6862 u64 64),Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R Z7795 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4981,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u88 Z1250 88) u120 120),Z6070,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7126,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨Z515,Z5202,Z515,Z515⟩,⟨Z1407,Z6362,Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z7372,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z900,(R (R Z5495 u56 56) u120 120),Z900,Z900⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6777,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2531 49),Z7583,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z4811,Z255,Z255⟩,⟨(R u93 Z1076 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1864 108),(R (R Z6935 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u88 Z395 88),(R (R Z5052 u56 56) u120 120),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1321,(R (R Z6176 u16 16) u80 80),Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R (R Z7194 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z546,Z5251,Z546,Z546⟩,⟨(R u60 Z1433 60),Z6496,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2326 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3841,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u17 17),(R (R Z5559 u39 39) u103 103),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1759 u97 97),Z6801,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2586 49),Z7706,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z286,(R (R Z4868 u39 39) u103 103),Z286,Z286⟩,⟨Z1131,Z5956,Z1131,Z1131⟩,⟨Z1951,Z6983,Z1951,Z1951⟩,(R u113 Z2928 113)⟩,⟨⟨Z470,Z5088,Z470,Z470⟩,⟨Z1345,Z6260,Z1345,Z1345⟩,⟨(R Z2210 u44 44),(R Z7264 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3317⟩,⟨⟨Z565,(R (R Z5299 u56 56) u120 120),Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z6556,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z992,(R (R Z5627 u39 39) u103 103),Z992,Z992⟩,⟨(R Z1815 u97 97),Z6839,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2626,Z7746,Z2626,Z2626⟩⟩,⟨⟨Z314,(R (R Z4933 u56 56) u120 120),Z314,Z314⟩,⟨(R u88 Z1179 88),Z5998,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1974,(R (R Z7073 u16 16) u80 80),Z1974,Z1974⟩,Z2991⟩,⟨⟨Z498,Z5131,Z498,Z498⟩,⟨Z1369,(R (R Z6326 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u108 Z2275 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3357⟩,⟨⟨(R u108 Z607 108),(R (R Z5374 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1505 29),(R Z6628 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5382 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R Z6670 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z164,Z3885,Z164,Z164⟩,⟨Z1003,(R (R Z5639 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1822,(R Z6847 u64 64),Z1822,Z1822⟩,⟨Z2670,(R Z7768 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z325 u39 39),Z4946,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1193,Z6016,Z1193,Z1193⟩,⟨Z2043,Z7082,Z2043,Z2043⟩,(R Z2998 u124 124)⟩,⟨⟨Z503,(R (R Z5165 u39 39) u103 103),Z503,Z503⟩,⟨Z1388,(R (R Z6336 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u108 Z2286 108),Z7316,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z5435 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6755,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z7525,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z191,(R (R Z4776 u39 39) u103 103),Z191,Z191⟩,⟨(R u88 Z1028 88),(R (R Z5762 u39 39) u103 103),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u108 Z1853 108),Z6875,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2754,Z7809,Z2754,Z2754⟩⟩,⟨⟨Z366,Z5000,Z366,Z366⟩,⟨(R u93 Z1286 93),Z6096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z7147,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z525,(R (R Z5218 u56 56) u120 120),Z525,Z525⟩,⟨Z1412,Z6406,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z7387 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R Z908 u17 17),(R (R Z5524 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1729,(R (R Z6783 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z7607,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z264,Z4829,Z264,Z264⟩,⟨Z1102,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z1102,Z1102⟩,⟨Z1924,(R (R Z6941 u16 16) u80 80),Z1924,Z1924⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z434 65),Z5064,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z6210,Z1329,Z1329⟩,⟨Z2171,Z7205,Z2171,Z2171⟩,Z3202⟩,⟨⟨Z554,(R (R Z5273 u56 56) u120 120),Z554,Z554⟩,⟨(R u96 Z1444 96),Z6512,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2332 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,(R (R Z5568 u56 56) u120 120),Z971,Z971⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z7711 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,(R (R Z4881 u39 39) u103 103),Z293,Z293⟩,⟨(R u88 Z1137 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1960,Z7022,Z1960,Z1960⟩,(R u60 Z2949 60)⟩,⟨⟨Z478,Z5103,Z478,Z478⟩,⟨Z1351,(R (R Z6294 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u108 Z2220 108),Z7278,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3323⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5330,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z6584,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),(R (R Z5390 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6688 u64 64),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u108 Z2466 108),Z7492,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z172,(R (R Z4743 u39 39) u103 103),Z172,Z172⟩,⟨(R u88 Z1016 88),(R (R Z5668 u56 56) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1830,Z6853,Z1830,Z1830⟩,⟨(R Z2678 u124 124),Z7774,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4962 u56 56) u120 120),Z340,Z340⟩,⟨(R u88 Z1230 88),Z6030,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2052 u39 39),Z7089,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z507,Z5176,Z507,Z507⟩,⟨Z1394,(R (R Z6344 u16 16) u80 80),Z1394,Z1394⟩,⟨(R (R u108 Z2292 108) u124 124),Z7345,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R (R Z5473 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z6763 u64 64),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2523 49),Z7537,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4792,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1032 88),(R (R Z5784 u56 56) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1857,(R Z6883 u64 64),Z1857,Z1857⟩,⟨Z2777,(R Z7817 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5025 u56 56) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1304 u81 81),Z6132,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),(R Z7171 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z536,Z5230,Z536,Z536⟩,⟨(R u60 Z1417 60),Z6420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u81 81),Z5530,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1735 u33 33),(R (R Z6788 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2556 113),Z7618,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z275,Z4836,Z275,Z275⟩,⟨(R Z1117 u24 24),(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1931,Z6949,Z1931,Z1931⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5069 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z6228,Z1335,Z1335⟩,⟨(R u108 Z2177 108),Z7242,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3208⟩,⟨⟨Z558,(R (R Z5281 u56 56) u120 120),Z558,Z558⟩,⟨(R u96 Z1456 96),(R Z6532 u64 64),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 Z2336 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u81 81),Z5596,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6830,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z7731 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z297,Z4906,Z297,Z297⟩,⟨Z1165,Z5978,Z1165,Z1165⟩,⟨Z1966,Z7047,Z1966,Z1966⟩,(R u60 Z2958 60)⟩,⟨⟨Z488,Z5113,Z488,Z488⟩,⟨Z1355,(R (R Z6306 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u108 Z2225 108),(R (R Z7294 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3331⟩,⟨⟨Z594,Z5345,Z594,Z594⟩,⟨(R u93 Z1492 93),(R Z6600 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7463 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z715,(R (R Z5399 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1534 93),(R Z6708 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z7512,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z183,Z4753,Z183,Z183⟩,⟨(R u88 Z1020 88),(R (R Z5680 u39 39) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1845,Z6859,Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R Z7786 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4973,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u88 Z1239 88),Z6058,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2071,Z7119,Z2071,Z2071⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z511,Z5195,Z511,Z511⟩,⟨Z1403,Z6352,Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z7362,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R (R Z5486 u39 39) u103 103),Z776,Z776⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6771,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2528 49),(R Z7556 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4805 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,(R (R Z5794 u39 39) u103 103),Z1039,Z1039⟩,⟨(R u108 Z1861 108),Z6926,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2783 u120 120),(R Z7841 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1315,Z6146,Z1315,Z1315⟩,⟨Z2156,(R Z7187 u64 64),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z543,(R (R Z5243 u56 56) u120 120),Z543,Z543⟩,⟨Z1427,Z6440,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z934 u81 81),Z5554,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,Z6795,Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z7697,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z4847,Z283,Z283⟩,⟨(R u88 Z1124 88),(R (R Z5858 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z6955,Z1943,Z1943⟩,(R Z2916 u61 61)⟩,⟨⟨Z465,(R (R Z5080 u39 39) u103 103),Z465,Z465⟩,⟨Z1342,Z6244,Z1342,Z1342⟩,⟨Z2187,Z7251,Z2187,Z2187⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z562,(R (R Z5290 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1473 29),Z6546,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩⟩,⟨⟨⟨Z154,Z3877,Z154,Z154⟩,⟨(R Z988 u81 81),(R (R Z5617 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6836,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),(R Z7740 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z303,Z4922,Z303,Z303⟩,⟨(R u88 Z1175 88),Z5990,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1971,Z7062,Z1971,Z1971⟩,Z2965⟩,⟨⟨Z495,(R (R Z5123 u56 56) u120 120),Z495,Z495⟩,⟨Z1359,(R (R Z6314 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u108 Z2270 108),(R (R Z7302 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3339⟩,⟨⟨(R u108 Z601 108),Z5357,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1497 93),Z6620,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7476 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z5419,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z7519,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z4761,Z187,Z187⟩,⟨Z1024,Z5693,Z1024,Z1024⟩,⟨(R u108 Z1849 108),Z6869,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2731,(R Z7796 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z353,(R (R Z4983 u39 39) u103 103),Z353,Z353⟩,⟨Z1254,Z6078,Z1254,Z1254⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7127 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z517,(R (R Z5204 u56 56) u120 120),Z517,Z517⟩,⟨Z1408,Z6378,Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z7375,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z901,(R (R Z5504 u56 56) u120 120),Z901,Z901⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6778 u64 64),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2532 49),(R Z7587 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z259,Z4814,Z259,Z259⟩,⟨(R u93 Z1082 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1867,(R (R Z6936 u16 16) u80 80),Z1867,Z1867⟩,Z2787⟩,⟨⟨(R u88 Z398 88),Z5057,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1322,Z6180,Z1322,Z1322⟩,⟨(R Z2160 u44 44),(R (R Z7197 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z547,Z5252,Z547,Z547⟩,⟨(R Z1434 u32 32),Z6500,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2328 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u17 17),(R (R Z5560 u39 39) u103 103),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1760 u97 97),(R Z6805 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2587 49),Z7707,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z287,(R (R Z4872 u56 56) u120 120),Z287,Z287⟩,⟨(R u88 Z1132 88),Z5958,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1953,Z6984,Z1953,Z1953⟩,(R u113 Z2933 113)⟩,⟨⟨Z471,(R (R Z5094 u39 39) u103 103),Z471,Z471⟩,⟨Z1347,Z6264,Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z7266,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3318⟩,⟨⟨Z567,(R (R Z5303 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1484 93),Z6560,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z993,(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),Z993,Z993⟩,⟨(R (R Z1817 u97 97) u103 103),Z6840,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2628,(R Z7747 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z317,Z4935,Z317,Z317⟩,⟨(R u88 Z1180 88),Z6000,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,(R (R Z7074 u16 16) u80 80),Z1975,Z1975⟩,(R Z2993 u124 124)⟩,⟨⟨Z499,Z5136,Z499,Z499⟩,⟨Z1380,(R (R Z6328 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u108 Z2277 108),Z7307,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3359⟩,⟨⟨(R u108 Z611 108),Z5375,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1506 29),Z6656,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5383,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6672 u64 64),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z165,Z3886,Z165,Z165⟩,⟨Z1004,(R (R Z5648 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1824,Z6848,Z1824,Z1824⟩,⟨(R (R Z2675 u120 120) u124 124),Z7771,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4952,Z328,Z328⟩,⟨Z1200,Z6020,Z1200,Z1200⟩,⟨Z2045,Z7084,Z2045,Z2045⟩,Z2999⟩,⟨⟨Z504,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z504,Z504⟩,⟨Z1389,(R (R Z6340 u16 16) u80 80),Z1389,Z1389⟩,⟨(R (R u108 Z2289 108) u124 124),Z7318,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R (R Z5439 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6756,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z7529,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,(R (R Z4780 u56 56) u120 120),Z192,Z192⟩,⟨Z1029,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1029,Z1029⟩,⟨Z1854,(R Z6877 u64 64),Z1854,Z1854⟩,⟨(R Z2755 u56 56),Z7813,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5013 u39 39) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z6100 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),Z7148,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z531,Z5223,Z531,Z531⟩,⟨Z1413,Z6408,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z7393,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z920,Z5525,Z920,Z920⟩,⟨Z1730,(R (R Z6784 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z7609,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,(R (R Z4830 u39 39) u103 103),Z267,Z267⟩,⟨Z1113,(R (R Z5826 u39 39) u103 103),Z1113,Z1113⟩,⟨Z1925,(R (R Z6944 u16 16) u80 80),Z1925,Z1925⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5065 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z6212,Z1330,Z1330⟩,⟨(R u108 Z2173 108),Z7209,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3205⟩,⟨⟨Z555,(R (R Z5277 u39 39) u103 103),Z555,Z555⟩,⟨(R u96 Z1445 96),Z6516,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2333 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R Z5573 u56 56) u120 120),Z979,Z979⟩,⟨(R (R Z1787 u33 33) u39 39),Z6813,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z7718,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z294,Z4887,Z294,Z294⟩,⟨Z1138,(R (R Z5972 u16 16) u80 80),Z1138,Z1138⟩,⟨Z1961,Z7025,Z1961,Z1961⟩,(R u60 Z2950 60)⟩,⟨⟨Z479,(R (R Z5107 u39 39) u103 103),Z479,Z479⟩,⟨Z1352,(R (R Z6296 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u108 Z2222 108),Z7280,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3325⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5332 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z6588,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z5391 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z6692,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2467 108),Z7495,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z175,Z4744,Z175,Z175⟩,⟨Z1017,(R (R Z5672 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1831,Z6854,Z1831,Z1831⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7775 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4967,Z343,Z343⟩,⟨(R u96 (R u88 Z1232 88) 96),Z6036,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R (R Z2053 u39 39) u56 56),Z7092,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z508,(R (R Z5179 u56 56) u120 120),Z508,Z508⟩,⟨Z1395,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1395,Z1395⟩,⟨(R (R u108 Z2293 108) u124 124),Z7351,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3417⟩⟩,⟨⟨⟨Z61,Z3758,Z61,Z61⟩,⟨(R Z772 u80 80),(R (R Z5481 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z7538 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4795 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1033 88),(R (R Z5789 u39 39) u103 103),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u108 Z1858 108),(R (R Z6886 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2780,Z7833,Z2780,Z2780⟩⟩,⟨⟨Z380,Z5027,Z380,Z380⟩,⟨Z1307,Z6136,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z7172 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z537,(R (R Z5231 u56 56) u120 120),Z537,Z537⟩,⟨Z1421,Z6426,Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z931 u81 81),(R (R Z5543 u39 39) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1736 u33 33),(R (R Z6791 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2557 113),(R Z7622 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,(R (R Z4841 u39 39) u103 103),Z276,Z276⟩,⟨(R Z1119 u24 24),(R (R Z5839 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z6950,Z1936,Z1936⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z455,Z5071,Z455,Z455⟩,⟨Z1336,(R Z6230 u64 64),Z1336,Z1336⟩,⟨(R u108 Z2178 108),(R Z7247 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3209⟩,⟨⟨Z559,(R (R Z5285 u39 39) u103 103),Z559,Z559⟩,⟨(R Z1463 u124 124),Z6536,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u81 81),(R (R Z5609 u39 39) u103 103),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1799,Z6831,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z7732 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z299,Z4907,Z299,Z299⟩,⟨Z1167,Z5980,Z1167,Z1167⟩,⟨Z1967,(R (R Z7053 u16 16) u80 80),Z1967,Z1967⟩,(R u60 Z2959 60)⟩,⟨⟨Z489,Z5117,Z489,Z489⟩,⟨Z1356,(R (R Z6308 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2235,(R (R Z7296 u16 16) u80 80),Z2235,Z2235⟩,Z3333⟩,⟨⟨(R u108 Z595 108),Z5350,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1493 93),Z6606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3710,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z718 u80 80),Z5401,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R Z6712 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z7513,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z4755,Z184,Z184⟩,⟨(R u88 Z1021 88),(R (R Z5681 u39 39) u103 103),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u108 Z1846 108),Z6860,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2713 113),(R Z7790 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4975 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z6060,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2074,Z7120,Z2074,Z2074⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z512,Z5198,Z512,Z512⟩,⟨Z1404,Z6358,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z7368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R (R Z5490 u56 56) u120 120),Z883,Z883⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6774,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u49 Z2529 49),Z7580,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z4806,Z244,Z244⟩,⟨(R u29 Z1044 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1862 108),Z6927,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2784 u120 120),(R Z7842 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5034 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,Z6148,Z1316,Z1316⟩,⟨(R Z2157 u44 44),(R (R Z7188 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3158⟩,⟨⟨Z544,Z5245,Z544,Z544⟩,⟨(R u60 Z1428 60),Z6444,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2323 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,(R (R Z5555 u56 56) u120 120),Z936,Z936⟩,⟨Z1751,Z6797,Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z7699,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,(R (R Z4860 u39 39) u103 103),Z284,Z284⟩,⟨(R u88 Z1125 88),(R (R Z5864 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1946,Z6956,Z1946,Z1946⟩,(R u113 Z2921 113)⟩,⟨⟨Z466,Z5081,Z466,Z466⟩,⟨Z1343,Z6252,Z1343,Z1343⟩,⟨Z2189,Z7257,Z2189,Z2189⟩,(R u96 Z3306 96)⟩,⟨⟨Z563,(R (R Z5294 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1474 29),Z6548,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3566⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,⟨Z989,(R (R Z5621 u56 56) u120 120),Z989,Z989⟩,⟨(R (R Z1813 u97 97) u103 103),Z6837,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7743,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,Z4923,Z305,Z305⟩,⟨(R u88 Z1177 88),Z5992,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1972,(R (R Z7068 u16 16) u80 80),Z1972,Z1972⟩,Z2979⟩,⟨⟨Z496,Z5125,Z496,Z496⟩,⟨Z1360,(R (R Z6316 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u108 Z2272 108),(R (R Z7304 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3351⟩,⟨⟨Z605,(R (R Z5359 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1498 93),Z6624,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,(R (R Z5427 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6743,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z7520,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,(R (R Z4764 u56 56) u120 120),Z188,Z188⟩,⟨Z1025,(R (R Z5694 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,⟨Z2734,Z7803,Z2734,Z2734⟩⟩,⟨⟨Z354,Z4993,Z354,Z354⟩,⟨(R u29 Z1255 29),Z6080,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7136 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z518,Z5206,Z518,Z518⟩,⟨Z1409,Z6380,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7376 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z904 u17 17),(R (R Z5513 u39 39) u103 103),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1712,(R (R Z6779 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7589,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,(R (R Z4822 u56 56) u120 120),Z261,Z261⟩,⟨(R u93 Z1083 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z6937 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 Z2802 63)⟩,⟨⟨(R Z401 u80 80),Z5058,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,Z6184,Z1323,Z1323⟩,⟨(R Z2162 u44 44),(R (R Z7199 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z548,(R (R Z5254 u56 56) u120 120),Z548,Z548⟩,⟨(R u96 Z1440 96),Z6502,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,(R (R Z7414 u16 16) u80 80),Z2329,Z2329⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u17 17),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1761 u97 97),Z6807,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2588 49),Z7708,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z288,(R (R Z4876 u39 39) u103 103),Z288,Z288⟩,⟨(R u88 Z1133 88),Z5960,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1954,Z6987,Z1954,Z1954⟩,(R u113 Z2934 113)⟩,⟨⟨Z472,(R (R Z5098 u56 56) u120 120),Z472,Z472⟩,⟨Z1348,Z6272,Z1348,Z1348⟩,⟨(R u108 Z2217 108),Z7267,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3319⟩,⟨⟨Z568,(R (R Z5308 u56 56) u120 120),Z568,Z568⟩,⟨(R u93 Z1485 93),Z6564,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3578⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z997,(R (R Z5630 u39 39) u103 103),Z997,Z997⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,⟨(R u60 Z2637 60),(R Z7758 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z321,Z4939,Z321,Z321⟩,⟨(R u88 Z1181 88),Z6006,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1976,(R (R Z7076 u16 16) u80 80),Z1976,Z1976⟩,(R Z2994 u124 124)⟩,⟨⟨Z500,(R (R Z5149 u39 39) u103 103),Z500,Z500⟩,⟨Z1383,(R (R Z6330 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u108 Z2279 108),Z7309,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3373⟩,⟨⟨(R Z612 u80 80),Z5377,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),Z6660,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R (R Z7484 u16 16) u80 80),Z2435,Z2435⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24967 ok24967)
