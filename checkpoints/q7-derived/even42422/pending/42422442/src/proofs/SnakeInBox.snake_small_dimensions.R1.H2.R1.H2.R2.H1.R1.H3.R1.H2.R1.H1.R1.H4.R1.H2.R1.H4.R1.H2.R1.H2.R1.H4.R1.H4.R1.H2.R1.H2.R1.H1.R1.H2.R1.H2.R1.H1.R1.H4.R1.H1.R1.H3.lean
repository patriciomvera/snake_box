import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 9003074054247129382960) (lf 57349)) (node (lf 999903581552459918) (lf 918834390481076278) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 7527091324072197799966) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 138553498501216) (lf 6241820749) (lf 6241820749))) (node (node (lf 145140366778372) (lf 3359055) (lf 145140366778372) (lf 145140366778372)) (node (lf 128104447385737) (lf 900805697045331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806208975238511067168) (lf 13423149128) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693605) (lf 747682760361295894) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 94568939913260) (lf 96216999387275) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 1135007171320184886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 7896026214343152943150) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 1044949473161969744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832446984211) (lf 109962438402120) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 1745107) (lf 7896125297933001785398) (lf 1745107) (lf 1745107)) (node (lf 141304224653533) (lf 140747554947094) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3391789) (lf 9003074071839315427408) (lf 1204363)) (node (lf 1351717) (lf 963875879145463872) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 936833943771676680) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 1008893187614048286) (lf 11611234443) (lf 11611234443)) (node (lf 14295834757) (lf 6641611587432091074604) (lf 14295834757) (lf 14295834757)) (node (lf 7047274535) (lf 114359611818016) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 1179683) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 138548129792078) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832771277) (lf 11677581358) (lf 14832771277) (lf 14832771277)) (node (lf 16577880243) (lf 140753327317100) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 819749694678155308) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 9298059838636526469184) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249050849) (lf 1071953475719790624) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 900814494748966956) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600452128) (lf 828747552983023628) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 864785696119324716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 7896026213243641315372) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 963856087936163868) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766697) (lf 9297870667660967264284) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364581849158054887438) (lf 7379562419573154644020) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1103514964915290292) (lf 9076861008551869251592) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 918829986595848227) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 864783498035593246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 954873077803106376) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 140751447654432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 14362632278) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 1135006073419169844) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 3539321) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 819754097892048948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 9298077842039919706156) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1062946279485440048) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147925139) (lf 954849988058832926) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 1135006070466002996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986815033) (lf 1071934784021987342) (lf 7986815033) (lf 7986815033))) (node (node (lf 990878240020267148) (lf 98961281540148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1405158271937331252) (lf 9297933719155262193694) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 104576584825608356753915930) (lf 9298122895628379537484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 1153055656837546032) (lf 90119)) (node (lf 53330676293663) (lf 1008906383028650038) (lf 53330676293663) (lf 53330676293663)) (node (lf 417835) (lf 100066161770526) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 698134917183275016) (lf 6241755165) (lf 6241755165))) (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 10470162460) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197695665) (lf 116559507521614) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908965) (lf 1044920335768289302) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911371) (lf 98965710725172) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 954868683783176256) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 7527136368864564609070) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 1107999867945271376) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10256777031044682629126) (lf 117659019796566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702859493557) (lf 100066027552796) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443482325) (lf 12214452278) (lf 16443482325) (lf 16443482325)) (node (lf 1153060608667254972) (lf 747687700647411744) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1089541) (lf 3359023) (lf 9076861061328427384936) (lf 1089541)) (node (lf 10773348927598900822020) (lf 12885450816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 963857187447881758) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1071941932593037320) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 95668787085358) (lf 15771984011) (lf 15771984011)) (node (lf 116561924391044) (lf 6715425585324827770924) (lf 116561924391044) (lf 116561924391044)) (node (lf 7986798663) (lf 130852286480416) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559501) (lf 138548129792067) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 14362476630) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 9298113871936450363438) (lf 15906611405) (lf 15906611405)) (node (lf 8389566549) (lf 891787497707929608) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 1134992876326469660) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 112163071557696) (lf 14430134471) (lf 14430134471)) (node (lf 141304157438144) (lf 891813885987192864) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 10846928735012479320070) (lf 123156241842254) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12684992669) (lf 1008900885806055468) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 1062934733606715404) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 954857688666898476) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789254) (lf 864785691690139692) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108541542600) (lf 891803996086911014) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 92369916772382) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 864783497901375516) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53331750412365) (lf 8265006135112823734324) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 1098955282677235724) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302683) (lf 1008901980485435427) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 963862689837924382) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 116561655005256) (lf 1745097) (lf 1745097)) (node (lf 3227913) (lf 140753326932000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 15033172035) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564855) (lf 954863187835650102) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1098963530759962638) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189349415) (lf 98965710815284) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077641) (lf 7896161321232462676012) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 140749300785200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147990677) (lf 10940039198) (lf 12147990677) (lf 12147990677)) (node (lf 31339638579237) (lf 6715398554930970476572) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 9298122882434240004148) (lf 16309199059) (lf 16309199059)) (node (lf 206716105719864) (lf 9003074035555431710734) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1302559) (lf 963869282075697204) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 783713201815928862) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 1135023662652096590) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 1153035864822644772) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9076861034940148318264) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 85221278220296) (lf 16980386013) (lf 16980386013))) (node (node (lf 11342520453) (lf 3424597) (lf 11342520453) (lf 11342520453)) (node (lf 8560118005452542083208) (lf 783713206245113886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231151792) (lf 1008922876038611028) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676901) (lf 140747891458070) (lf 15906676901) (lf 15906676901))) (node (node (lf 783705509597364358) (lf 105564056191040) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221903) (lf 109960827093064) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 9298023799943902789678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1099005862830047336) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546515) (lf 138549740404803) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 7822284264148849655836) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832803989) (lf 9298113876334496874550) (lf 14832803989) (lf 14832803989)) (node (lf 17249001663) (lf 1098968476816801824) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1153056760375722092) (lf 1409392645)) (node (lf 125906229469349) (lf 109956397858883) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 9298113863140357341214) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 140747891343368) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888523) (lf 3408225) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 109962438246472) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 810742496161595436) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 792723704772952100) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 810737553593761820) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 167130062790702) (lf 756691609286066204) (lf 167130062790702) (lf 167130062790702)) (node (lf 52232238784583) (lf 138550143057966) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104664576213) (lf 140746615422984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237141) (lf 1008900880973979692) (lf 1237141) (lf 1237141)) (node (lf 93696104703966975552176150) (lf 117658213859356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 7896161332227578953792) (lf 16577650887) (lf 16577650887)) (node (lf 3219847) (lf 1098979471933243424) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 138546787237955) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592311) (lf 95668786544686) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 698139315632504846) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 810743600102408238) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 9298023798844391161900) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541313192) (lf 1071947981182058534) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46731190509587) (lf 783715955963707422) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912512144) (lf 11275567132) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912724066449) (lf 109963242962996) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 9002803818478277361676) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 11678277678) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 6420241643651337650206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 123158724870216) (lf 761939) (lf 761939)) (node (lf 3391755) (lf 7674638258362913259556) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 16912449603) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 918839888374759488) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 747682760227078164) (lf 1925283) (lf 1925283))) (node (node (lf 43433863536651) (lf 3506557) (lf 43433863536651) (lf 43433863536651)) (node (lf 26941189316623) (lf 1135006071808557108) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 9298122878036193493036) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 936857584546742342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295670933) (lf 94569275613228) (lf 14295670933) (lf 14295670933)) (node (lf 64325255864357) (lf 7822203199355556839452) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639890) (lf 7527136373262611120182) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2072701) (lf 1153018271562596372) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 9297942726354516951070) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 15033172046) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 1153018272770555942) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 9076861042636729712710) (lf 1335429)) (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 792718755695558664) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490266249) (lf 3359063) (lf 13490266249) (lf 13490266249)) (node (lf 3154485291) (lf 900806796556959774) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 14362673238) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 91267719807008) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 9664315459) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 13691387980) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 7822338317239982850094) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 1099008061853302892) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 810742494416699427) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 138550679928886) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999085758) (lf 1071947978161569824) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 954875276826345539) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389107741) (lf 138549069316126) (lf 8389107741) (lf 8389107741)) (node (lf 53332555735073) (lf 76974068596748) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887797112474035109892) (lf 3539297) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59927477755949) (lf 138549740568700) (lf 59927477755949) (lf 59927477755949)) (node (lf 47834057990151) (lf 9297969755648862617644) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 936838892849070116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 918820090991370268) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 7526983236581629083676) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104501263) (lf 7822239241346715402292) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664330421) (lf 1153030365385375752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 1135001672419401772) (lf 1220745) (lf 1220745)) (node (lf 105015777091751) (lf 774711505488019486) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 9298122889031309770816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 140750776483872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 4764852231) (lf 4764852231)) (node (lf 127004935774343) (lf 14227767363) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309023) (lf 900818892795478068) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 747682759824424974) (lf 876647) (lf 876647))) (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 918829991159496750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646791) (lf 9298059827641410191404) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 828759098861748272) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836931262867980292) (lf 864780749256523806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 7379472334386467536924) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229187940496) (lf 112162266251316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 9076861010750892507148) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 864790095440904244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558581) (lf 774706002561171486) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 7896161338824648720460) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 8707691955289546227748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188989884648439812) (lf 3440973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716705222821) (lf 783712106733486108) (lf 101716705222821) (lf 101716705222821)) (node (lf 96716463925156082222497824) (lf 1008911880922333248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593097067773902854) (lf 89620802043934) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 25841409253391) (lf 100065222443062) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 1098987171132375110) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957683957892) (lf 100066832859171) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 810733700068573212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531274456545771540) (lf 9298023804341949300790) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 114852565098911132447113276) (lf 8707800032884510294036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218043535) (lf 864791188308672547) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 810734799580200990) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 1153022671488221232) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 9076861030542101807152) (lf 90117)) (node (lf 8191210140077751713934) (lf 918834384642531382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 819741998834958366) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 96767426125872) (lf 8389369941) (lf 8389369941))) (node (node (lf 9731907719) (lf 3408207) (lf 9731907719) (lf 9731907719)) (node (lf 101716705222793) (lf 85771571281948) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806208974138999439392) (lf 112161460961356) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7852564517) (lf 792718756635082774) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 94567664214060) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 900825488254632000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 1062963871671484496) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238650327047) (lf 112161461657676) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573477) (lf 7527091322972686172188) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416787) (lf 112162400469046) (lf 16443416787) (lf 16443416787)) (node (lf 1153060609204256988) (lf 7674584207470803320854) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1335435) (lf 3440941) (lf 9076861048134287851600) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1008911880586788928) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 855787295240175770) (lf 112160789856286) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338127) (lf 1044920334828765192) (lf 6510338127) (lf 6510338127))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 10604380190) (lf 15772000427) (lf 15772000427)) (node (lf 14295867525) (lf 7084333445201925619756) (lf 14295867525) (lf 14295867525)) (node (lf 7986864231) (lf 127553751547936) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559503) (lf 1335440) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 1008922874427998292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513101) (lf 7896161322331974303790) (lf 15906513101) (lf 15906513101)) (node (lf 1108019665060905138) (lf 1108016360619688046) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615985488019) (lf 864785697394393132) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 954848888547295260) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 918839882334961728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050817) (lf 1098975073886666784) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 918828893258481708) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457250336) (lf 891797947766325260) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 900814493138354220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200129735) (lf 100067101294636) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 1098968479434702884) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 774711505353801756) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465358) (lf 7527136372163099492404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041811574325428) (lf 1152999579327774732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 135801968418983) (lf 900812295054622750) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761481) (lf 963880277192065096) (lf 1761481) (lf 1761481)) (node (lf 3547567) (lf 140753058463776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 14362001475) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581247) (lf 864791195288076342) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 864790094165835828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 963864884029276204) (lf 15638012103) (lf 15638012103)) (node (lf 1071986469458493610) (lf 1071953478740197424) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295408787) (lf 963857187447791646) (lf 14295408787) (lf 14295408787)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 7896161325630509187124) (lf 1728595) (lf 1728595)) (node (lf 7852597305) (lf 7674584203072756809742) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873428) (lf 954862087988478004) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719541) (lf 6715398556030482104350) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 123158993305676) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 9002902921859335503928) (lf 155655)) (node (lf 53330676293661) (lf 12214255651) (lf 53330676293661) (lf 53330676293661)) (node (lf 1007667) (lf 9297978755151535980574) (lf 1007667) (lf 1007667)) (node (lf 8389369885) (lf 698136016694919176) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004103) (lf 3244369) (lf 13490004103) (lf 13490004103)) (node (lf 6789194545579406164104) (lf 1134992877669023772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 869299194305118384) (lf 117659019165774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 100065222246435) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 1008911879311720512) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504266) (lf 864786791201767470) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503516619794991923246) (lf 140751448268880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256777044239291965458) (lf 123156577935456) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101716973625493) (lf 9297978754052024352796) (lf 101716973625493) (lf 101716973625493)) (node (lf 2007253) (lf 1135007169977630774) (lf 2007253) (lf 2007253)) (node (lf 1139544861982818492) (lf 792723697592205344) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 872488965) (lf 3457327) (lf 9076870070726705397868) (lf 872488965)) (node (lf 99517413531813) (lf 1135012670153392192) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 10603839518) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 1098963530357309448) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 98967321968692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125358017413252) (lf 7084360466799689891884) (lf 125358017413252) (lf 125358017413252)) (node (lf 7986798631) (lf 135248185573408) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559497) (lf 734173611149213724) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622125) (lf 15033565280) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 8265105211006091182126) (lf 14832738445) (lf 14832738445)) (node (lf 8389566517) (lf 936823494652723208) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 94568939372588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 9298077853035035983936) (lf 16577650899) (lf 16577650899)) (node (lf 3162371) (lf 936849882931986464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 123151745400899) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980091053) (lf 11544100908) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 1071941932861472780) (lf 17248821469) (lf 17248821469))) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 1008900884195442732) (lf 95119232770189) (lf 95119232770189)) (node (lf 126458200121478) (lf 7822284272944942678060) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108541542568) (lf 936839992360697894) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7748434236364146507923) (lf 92369580482590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 92369446354972) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750412361) (lf 105565196386356) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 1008898686111711262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 9298113886230101524552) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 140753461166112) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 1135030262339436640) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 1008906383364194358) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1107970730014720014) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 954862086713409588) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399305) (lf 116559775957036) (lf 14027399305) (lf 14027399305)) (node (lf 13429720636300764741676) (lf 936849887965347896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295474325) (lf 10603749406) (lf 14295474325) (lf 14295474325)) (node (lf 64325255864371) (lf 7084333436405832597532) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 123157382692916) (lf 14295916691) (lf 14295916691)) (node (lf 206715971502136) (lf 9076861011850404134926) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 18144022421519) (lf 1008905283517022260) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526455) (lf 7822203200455068467230) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1008923970718318670) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 9003074047650059616292) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1153051259327840312) (lf 1106053)) (node (lf 319523) (lf 1135007169977540662) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 74775045341192) (lf 15101304989) (lf 15101304989))) (node (node (lf 11342585993) (lf 3473749) (lf 11342585993) (lf 11342585993)) (node (lf 8560118009301034123400) (lf 810734804009386014) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620231119024) (lf 14228455508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007269) (lf 90170355646496) (lf 2007269) (lf 2007269))) (node (node (lf 783713206245908618) (lf 105562780491840) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 96218744414351) (lf 13422952520) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 900815588220796974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 783720896249823267) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 117659958689846) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248936159) (lf 140748494503968) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 963880277192015939) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 117658348077086) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888517) (lf 3440993) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403964965) (lf 11275468878) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834058006599) (lf 7822230229749414133804) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 828752501791981604) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256140) (lf 864780749122306076) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 167130062790700) (lf 6346391615862070296604) (lf 167130062790700) (lf 167130062790700)) (node (lf 61028331806791) (lf 7084369478396991160372) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 7674584199774221926408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 11544059948) (lf 1237129) (lf 1237129)) (node (lf 93696104730989123407757334) (lf 9298122869240100470812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 116561118134336) (lf 14430036119) (lf 14430036119)) (node (lf 3227907) (lf 140749836845088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 963886874261880899) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 954858789789138990) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 698140415144149006) (lf 876645) (lf 876645))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 819750799357165614) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 7527172396562072010796) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108407095464) (lf 1098969578946330662) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446778294416) (lf 1134999475544096796) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085556881) (lf 9298059832039456702516) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880247) (lf 8707691942095406694412) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477261) (lf 1135002774548742190) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361651826838) (lf 6715389548831227346974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 138551887888456) (lf 761931) (lf 761931)) (node (lf 3490059) (lf 9002803831672416895012) (lf 3490059) (lf 3490059)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 711654512695427100) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738222010417) (lf 105564391194688) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 792718756500865044) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750407) (lf 3539325) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 864791193677463606) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638077641) (lf 123156845821996) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590573) (lf 1044943975603830854) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626117) (lf 95668787241006) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 864791189248278582) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 7305739396888977145876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86441664369572614550798350) (lf 12080144436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12416622761) (lf 6715425577628246376478) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 16912449614) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 9076861025044543668262) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1153051260267364422) (lf 1138823)) (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 9298059819944828796958) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 828747552714588168) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468875) (lf 918821195066474526) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 1135024765116842070) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 96767425511456) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 116557896908867) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 1135019265948090444) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480331) (lf 112161863598126) (lf 15906480331) (lf 15906480331)) (node (lf 16443662547) (lf 1108015258624950299) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429708439) (lf 810742501865848876) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 7822338307344378200092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 7822320312737077985344) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753998954686) (lf 140748628738080) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 963882476215304259) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 783720904437121068) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 738675560435449868) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887797121270128132100) (lf 3162467) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 783720902826508332) (lf 59926672416781) (lf 59926672416781)) (node (lf 98530627489893313900199942) (lf 7084369473998944649260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 936838890701586468) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 89620667285532) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 711654508266242076) (lf 106114751783081) (lf 106114751783081)) (node (lf 61028197523471) (lf 8264961099116549947444) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513980628) (lf 1153035862943596552) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515669) (lf 810743601377476654) (lf 1515669) (lf 1515669)) (node (lf 135802505339063) (lf 783718704742776862) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255893) (lf 123158187999296) (lf 15101255893) (lf 15101255893)) (node (lf 3416479) (lf 1044949469739221024) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 1135023665269669972) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 954862088324022324) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 792718756098211854) (lf 843843) (lf 843843))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 95667175931950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 7822338316140471222316) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 891809493645049904) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981046450943836164) (lf 918821190502998046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 114912656949392) (lf 9298077846437966217268) (lf 114912656949392) (lf 114912656949392)) (node (lf 1112522164304265398) (lf 747675606019473422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663781805736280076) (lf 864790088998453300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825655861) (lf 7822194193255813709854) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 116561923440716) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989884648439812) (lf 3457357) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 128104984289445) (lf 810733704497758236) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 12886278208) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1062934734143586324) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593105863866925062) (lf 86871082819614) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026049810471) (lf 954863186225037366) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 98967723868206) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598572) (lf 1107994370387132486) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 100066833752118) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 109963377180726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304224719085) (lf 9076861015148939018260) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771350710796430) (lf 864791194952532022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 7822230222052832739358) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 138552693194836) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 1153030368069730352) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 1153051258790969392) (lf 155653)) (node (lf 35736342749213) (lf 954863182198366262) (lf 35736342749213) (lf 35736342749213)) (node (lf 516123) (lf 7822239229252087496734) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 129752774959212) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521225897) (lf 954848892573876252) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171377) (lf 13691584588) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 891797948437413910) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 95668451541038) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510375) (lf 918839886764146752) (lf 97318524510375) (lf 97318524510375)) (node (lf 128656552321162) (lf 100067235512366) (lf 128656552321162) (lf 128656552321162)) (node (lf 1957999) (lf 1071971070926241872) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 11275624526) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 819740899323330588) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916693) (lf 9298077847537477845046) (lf 14295916693) (lf 14295916693)) (node (lf 1153060609204256956) (lf 1153030366324899862) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1153051260938453072) (lf 1335443)) (node (lf 10773348927599370608674) (lf 1008911876090257472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548349) (lf 9298077834343338311710) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 1044909888595886088) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 1134993977180651550) (lf 11745452171) (lf 11745452171)) (node (lf 15369609349) (lf 8264925065921484406828) (lf 15369609349) (lf 15369609349)) (node (lf 7449927751) (lf 129752774836256) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 1179715) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 14228258900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 8265096203806836424750) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 1108019659154571380) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 864785690951942188) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 963856087936253980) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419007622332438) (lf 7822338327135587500096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 1107982273275625504) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199943) (lf 1135019264605519939) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058205) (lf 94569274916908) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323032608) (lf 936833944040112140) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 918828891647868972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117661167575174) (lf 9297978762848117375020) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621353597059760200) (lf 1107975678689460260) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 783718704608559132) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 828739301008474124) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 918829986596020270) (lf 253979) (lf 253979)) (node (lf 135801968418967) (lf 918826693564137502) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101239497) (lf 13422411848) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 1099008059235991584) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 1135024762163740739) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 900819992307105846) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1062934733740933134) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 900818891184865332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 11543363628) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1098975076504469552) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 1008895937332641822) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 94568469331996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 116560312827956) (lf 5839167571) (lf 5839167571)) (node (lf 206716105818216) (lf 8781388847497343172622) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 990895282651873420) (lf 954862082686738484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107974313) (lf 7084333437505344225310) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 138552156323916) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 9002947957855609290808) (lf 548871)) (node (lf 1297071879269629980) (lf 12215148598) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 94905178124558540946620442) (lf 7527136360068471586846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907717) (lf 3375445) (lf 9731907717) (lf 9731907717)) (node (lf 8560118009301034123428) (lf 92369581113374) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933595545776) (lf 1376334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 1071941933532561430) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 100066498052150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 12886081600) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458444) (lf 7822284274044454305838) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648378493627121710) (lf 1062977065811017832) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10256777044238822162438) (lf 1376419) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025317) (lf 7527136358968959959068) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745045) (lf 7896161326730020814902) (lf 1745045) (lf 1745045)) (node (lf 17249001711) (lf 936838887815544864) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 9076897092324469669996) (lf 1409359877)) (node (lf 95119098552453) (lf 1135012667535679552) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389140541) (lf 1134993975838097438) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1098953084124430344) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 100066833596470) (lf 1417261) (lf 1417261)) (node (lf 125358554284164) (lf 7379508371979579588652) (lf 125358554284164) (lf 125358554284164)) (node (lf 6912794663) (lf 17181138976) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 92369916755996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430828) (lf 1135030261064368224) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906480269) (lf 117659421818926) (lf 15906480269) (lf 15906480269)) (node (lf 7852433461) (lf 1044909887320227848) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659209) (lf 954857684640227372) (lf 10134659209) (lf 10134659209)) (node (lf 93694038668630720082395158) (lf 116558702215196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 12885540928) (lf 14430134423) (lf 14430134423)) (node (lf 3187075) (lf 1062950674377408544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 1335374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16980091037) (lf 1135001675372658732) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 1098963530625744908) (lf 17248821457) (lf 17248821457))) (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 11543904300) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1044926383417786406) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 963862689703706652) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395977) (lf 9298023803242437673012) (lf 53331750395977) (lf 53331750395977)) (node (lf 65428660084791) (lf 9002749775282748817420) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269899) (lf 1008901980485607470) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 11275583518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 117661166649416) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293449) (lf 140753863868448) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 1135030259721961539) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564847) (lf 12215189558) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 140747891392526) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060971) (lf 1008905282241953844) (lf 61026184060971) (lf 61026184060971)) (node (lf 1908937) (lf 9298113870836938735660) (lf 1908937) (lf 1908937)) (node (lf 139104127639757) (lf 1062950677531951160) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 1134996726899245086) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 7527055294175667142684) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 1024123) (lf 7674584206371291693076) (lf 1024123) (lf 1024123))) (node (node (lf 52229017165847) (lf 1008905279020490804) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416639145) (lf 8264925058224903012382) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 14362001486) (lf 1827019) (lf 1827019)) (node (lf 3326231) (lf 9076861023945032040484) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1153035867104346182) (lf 1138821)) (node (lf 352291) (lf 918839882200670272) (lf 352291) (lf 352291)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 738675560167014408) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490069641) (lf 3490133) (lf 13490069641) (lf 13490069641)) (node (lf 8560118009301034107016) (lf 819742003264143390) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1153027620096901296) (lf 1135023665605214292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547813) (lf 90168208162848) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908614) (lf 109962102702152) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971431) (lf 112159850348620) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504204) (lf 109962840309806) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131407344877742) (lf 140753058881640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 9298122883533751631926) (lf 16443416725) (lf 16443416725)) (node (lf 17248936127) (lf 792724797103849504) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 1135017065582231619) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 698139315498287116) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 123156577779808) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630151028807) (lf 7896017206044386557996) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256136) (lf 864776894858919964) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526761) (lf 6420178592157042720796) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523106831) (lf 7379517383576880857140) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664461525) (lf 1153018270757289992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 11543273516) (lf 1515671) (lf 1515671)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 9298113881832055013440) (lf 16577650839) (lf 16577650839)) (node (lf 3260675) (lf 936857579513495584) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 100616656707719) (lf 1008922871206674499) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 11678318638) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 85221680873486) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 864786795630952494) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 7822320301741961707564) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1107976778201088038) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 810734798842003486) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 7822338320538517733428) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 8707800028486463782924) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521677) (lf 819754099167117364) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653868811560468630) (lf 7084324430306089467934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 954875276826361932) (lf 1007709) (lf 1007709)) (node (lf 3522827) (lf 1153018272636338212) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 92369446895644) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738221944865) (lf 954868685393788992) (lf 35738221944865) (lf 35738221944865)) (node (lf 1089999768121016482) (lf 891797948303196180) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123601455) (lf 900819990696493110) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027399305) (lf 9298167914032467279916) (lf 14027399305) (lf 14027399305)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 98967322124340) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661720085) (lf 95667980976156) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 8265006136212335362102) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020088513050675216444) (lf 8560181044298291658772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526441) (lf 7084360459103108497438) (lf 12953526441) (lf 12953526441)) (node (lf 999920077649821850) (lf 117661971955796) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3473693) (lf 7674674293757002055728) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1153055658313941062) (lf 1204359)) (node (lf 1400995) (lf 963875879145439267) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 918821190637289502) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 891797947497889800) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 86871082909726) (lf 7181033515) (lf 7181033515)) (node (lf 14295867593) (lf 15033761888) (lf 14295867593) (lf 14295867593)) (node (lf 7986815079) (lf 101163324604448) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697059469) (lf 123156242235488) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 116557896908878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 963865983540903982) (lf 13758980237) (lf 13758980237)) (node (lf 16443662515) (lf 1108015261108060268) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 810742495423397932) (lf 12282159239) (lf 12282159239)) (node (lf 9002857884217955877012) (lf 7896125283639350624284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753462083774) (lf 828759092217905184) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1122437) (lf 3506485) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 1008918477656555596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 810742502201393196) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600452128) (lf 747682759690207244) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9887797121271134789636) (lf 3195235) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538124849165) (lf 810742500590780460) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 819749695416352812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 85767142006812) (lf 3422724115) (lf 3422724115)) (node (lf 97318524493969) (lf 7822131141761518780444) (lf 97318524493969) (lf 97318524493969)) (node (lf 100949364644900102929465414) (lf 100067638165556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513980596) (lf 1153049057083326472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515657) (lf 819750800632234030) (lf 1515657) (lf 1515657)) (node (lf 101717107859607) (lf 810740302507048990) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 138551351017536) (lf 14430150857) (lf 14430150857)) (node (lf 3449251) (lf 1062963868517138464) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 1135023662652096579) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 1008905283852566580) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 828747553117241358) (lf 843811) (lf 843811))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 11678122030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512009) (lf 7896125292435443646508) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 936845489918836784) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981059645083369476) (lf 89620801503262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170899) (lf 774704903049543708) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 963869282075787316) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986913385) (lf 792711602964267022) (lf 7986913385) (lf 7986913385))) (node (node (lf 85837127663780156267462668) (lf 918833285130903604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543159) (lf 7895981169550786134046) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 9298113888429124780108) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 1153030367264423972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989884648439812) (lf 3490125) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716168319113) (lf 819740903752515612) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806208975238779568160) (lf 1135012670488936512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 1071941933398343700) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593105864873598982) (lf 11275624592) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 34637770711055) (lf 1008906381753581622) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181295691) (lf 7379517380278345973806) (lf 7181295691) (lf 7181295691)) (node (lf 1067481769849749676) (lf 140750777180230) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327059) (lf 100066832965686) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025196665124454420) (lf 7896017197248293535772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879316) (lf 918834384776822838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304224719069) (lf 1153051256911921172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999886538786652302) (lf 864791188510081078) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499739) (lf 98966650126366) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 8707800048277673082928) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 9076897059339120836656) (lf 548869)) (node (lf 53328528793629) (lf 963870381587324982) (lf 53328528793629) (lf 53328528793629)) (node (lf 1007679) (lf 8264961087021922041886) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 130852286586990) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499207) (lf 3539279) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 1008892088102420508) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728441) (lf 1135019267558703180) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 936833944711200790) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 98966986424372) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 105562780581952) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 1098992668690514000) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10256632915856606773254) (lf 116559508168788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916265447589) (lf 7822239228152575868956) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810645) (lf 954863182198456374) (lf 1810645) (lf 1810645)) (node (lf 1153060609204125884) (lf 9076861016248450646038) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 729663413244969092) (lf 3506477) (lf 9003074085033454960744) (lf 729663413244969092)) (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 954849988058923038) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 1062934733338279944) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 94569275457580) (lf 15772016811) (lf 15772016811)) (node (lf 125358554317000) (lf 95669054717996) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449927719) (lf 129750627352608) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 138549405024380) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 1135023663994601556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 116559910174766) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566579) (lf 828737101985218568) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615985488007) (lf 900814494413422636) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508503) (lf 10469621788) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248573974) (lf 7896125303430559924288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224555201) (lf 140749299908640) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1220741) (lf 3506487) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 117653516173379) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091061) (lf 963864889532268588) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 1044920335097200652) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292645) (lf 94567664304172) (lf 97318390292645) (lf 97318390292645)) (node (lf 126457260597382) (lf 7527136367765052981292) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108474212521) (lf 792724804284579878) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 819747501627588636) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 7896071253637961613364) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896951) (lf 1062926485121400844) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286299) (lf 95668451000366) (lf 1286299) (lf 1286299)) (node (lf 135802505322663) (lf 92369580572702) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843413) (lf 1135017065582280776) (lf 1843413) (lf 1843413)) (node (lf 3211529) (lf 1108015258624950304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 15033720928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 100066833055798) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1071941932995690510) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 918833289694380084) (lf 1433647) (lf 1433647)) (node (lf 1712329) (lf 1135001672419491884) (lf 1712329) (lf 1712329)) (node (lf 68726792478765) (lf 1107982275759226928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537312389) (lf 1008893184392585246) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 206716105818168) (lf 9002902898769591320590) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8117414155484147122316) (lf 963869287243235380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 7527055295275178770462) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 14227767374) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 9076734923155465437220) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 9003074058645175894072) (lf 548883)) (node (lf 1297089473536073758) (lf 12214362166) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1564861) (lf 864777995108745246) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 698140414741495816) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 774706006990356510) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231151800) (lf 138549740404814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941733) (lf 1107970730551590934) (lf 1941733) (lf 1941733))) (node (node (lf 711647915559436422) (lf 100065222352950) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131404458762415) (lf 1135012668878323776) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124497688531386380) (lf 105564793733166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1648378493358686254) (lf 1071984265065775208) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10256777044239291965446) (lf 138549740724348) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702591025301) (lf 864776895597117468) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 116560447045686) (lf 16443416725) (lf 16443416725)) (node (lf 17249001695) (lf 1062939679260966944) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1153055660864077932) (lf 2483101701)) (node (lf 99517145063557) (lf 109962102161480) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 116558836432926) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1107970729612066824) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 105564391735360) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554316932) (lf 7527082324569524437036) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040927463) (lf 747687708499165220) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 783715955829489692) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 167129056133164) (lf 16912613500) (lf 167129056133164) (lf 167129056133164)) (node (lf 8707854109071898132620) (lf 123156980039726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 1098953083653980168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376981) (lf 963864889196724268) (lf 12416376981) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 1135012667535769664) (lf 14967038151) (lf 14967038151)) (node (lf 3195139) (lf 1071957873766367264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3309881) (lf 1543577607) (lf 1543577607)) (node (lf 100617059377319) (lf 639043) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 900815594260594734) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1107970729880502284) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 1135001673762045996) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 105564659515436) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 1062940781927301158) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465171) (lf 774706001822973982) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 1008898685977493532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513254010252525640) (lf 7822320306140008218676) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13798700558169410289718) (lf 7674638245168773726220) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286173) (lf 11677319203) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 1134999475678314526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 9298122893429356281928) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222823) (lf 16912769148) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564831) (lf 1135007172930797622) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 738675560972320788) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3473789) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637904994343) (lf 12080775220) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646729) (lf 117659287601196) (lf 1646729) (lf 1646729)) (node (lf 139104127639725) (lf 1107986673805738040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 1134993975838007326) (lf 14295408773) (lf 14295408773)) (node (lf 31339638464533) (lf 783712102304301084) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 7379562420672666271798) (lf 14430134419) (lf 14430134419)) (node (lf 1007731) (lf 9002803822876323872788) (lf 1007731) (lf 1007731))) (node (node (lf 86441664234464075638292494) (lf 12080021539) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115288703145) (lf 95668115193886) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1135024762163740750) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 1153055656032239652) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1153049061244076102) (lf 1204357)) (node (lf 417827) (lf 105558351282211) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 747682759421771784) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261177481) (lf 3539285) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 864777999537930270) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 1008923975550238806) (lf 581699) (lf 581699)) (node (lf 1876133) (lf 91269867290656) (lf 1876133) (lf 1876133))) (node (node (lf 783713206178758790) (lf 112159850332227) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971407) (lf 954875280852942924) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 9298059828740921819182) (lf 14027432139) (lf 14027432139)) (node (lf 1990771) (lf 1071986464089030764) (lf 1990771) (lf 1990771))) (node (node (lf 10671546503) (lf 783720897659125804) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 123157516910646) (lf 1761367) (lf 1761367)) (node (lf 140753999085790) (lf 1062940778772611104) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 112161125417036) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 698140415009931276) (lf 1843297) (lf 1843297))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 1376400) (lf 59926672416805) (lf 59926672416805)) (node (lf 43435608825863) (lf 98967589650476) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577847527) (lf 936838887815544859) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248239752) (lf 900805692213452828) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 7084261378811794538524) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806735) (lf 819754093462863924) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 9002839845076273135624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416360585) (lf 1135001672419213347) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 117660629778496) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 1044943972181000224) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 14228414548) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 819754099502661684) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 738675560569667598) (lf 827427) (lf 827427))) (node (node (lf 95118293049477) (lf 3342711) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 900815592649981998) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 109962706092076) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 140748629696550) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7084324429206577840156) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 7896125296833490157620) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 1153035863212032012) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 819754092724666420) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515577) (lf 7527046288075924013086) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 13690847308) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 7674674287159932289060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 145136138895364) (lf 3391821) (lf 145136138895364) (lf 145136138895364)) (node (lf 128104447402121) (lf 774704907478728732) (lf 128104447402121) (lf 128104447402121)) (node (lf 35737953509409) (lf 963875884648546368) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 936833944576983060) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 89620667826204) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 918834389206007862) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 138550008840236) (lf 15638012041) (lf 15638012041)) (node (lf 139104127393965) (lf 1071965573368102982) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 98967321337908) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 6715425576528734748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287651155091538) (lf 105565330604086) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 14020088513050138345532) (lf 9002902902068126203924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014031999119) (lf 1135006070465912884) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495992488) (lf 7527082316872943042590) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 9298122900026426048596) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 8707691961886615994416) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 1153049061915164752) (lf 1335431)) (node (lf 1466531) (lf 963875884313002048) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 7822338308443889827870) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 891787501265010696) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3473751) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 954849992085504030) (lf 11745468587) (lf 11745468587)) (node (lf 13758963845) (lf 16912810108) (lf 13758963845) (lf 13758963845)) (node (lf 7047274567) (lf 108859906113568) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015049) (lf 123154966773827) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 1179726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 1008901980485697582) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 1108015258960576620) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424645268) (lf 112160655638556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672326) (lf 109964048269376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135255903944894) (lf 1062946276330831904) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1008918473160097859) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559197) (lf 864785697729937452) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348640) (lf 792718755963994124) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 86321394720907) (lf 3309923) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 819749699845537836) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1062939682415673380) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570207763) (lf 954848888547205148) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783057) (lf 86871887822876) (lf 106114751783057) (lf 106114751783057)) (node (lf 100948774286038799349235726) (lf 9297978767246163886132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135041812513849524) (lf 9003074032256896827400) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165137297544) (lf 864786796906020910) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802102669479) (lf 819747501761806366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761493) (lf 112163608428616) (lf 1761493) (lf 1761493)) (node (lf 3482023) (lf 1098992666072973344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 14362001443) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 12080971828) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 891797947900542990) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 1135002773273673774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 112161729380396) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 1044931880975925296) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537312403) (lf 86866653634590) (lf 10537312403) (lf 10537312403)) (node (lf 16308936883) (lf 7822194192156302082076) (lf 16308936883) (lf 16308936883)) (node (lf 123159329702032) (lf 12080234548) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913337) (lf 1062927584633028622) (lf 7986913337) (lf 7986913337))) (node (node (lf 846763051944411276) (lf 98966985883700) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 94568603549726) (lf 4362543157) (lf 4362543157)) (node (lf 1007699) (lf 117661435084876) (lf 1007699) (lf 1007699)) (node (lf 3244303) (lf 8560226089090658467876) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145140366778374) (lf 3539277) (lf 145140366778374) (lf 145140366778374)) (node (lf 128105521160357) (lf 864776900026302492) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806208975238779502624) (lf 109962437705800) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852630117) (lf 738675561106538518) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 94567664025635) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 12214992950) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 7822239238048180518958) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413930401964) (lf 140750776918086) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47830836371475) (lf 105564391891008) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 98966515908636) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287651155091476) (lf 7822338321638029361206) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 141304224719037) (lf 1098960780235374614) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459926) (lf 900819991971561526) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1007677) (lf 9297969747952281223198) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 138552827412566) (lf 6510321693) (lf 6510321693)) (node (lf 3440927) (lf 1153035865627951152) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p37941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac0c451b78d0e1b3a893c211224d46d639d835f0e05469e10991a6a367118c81d51b184260bc412580f7235f205c3efc8d50fbd46b62d984c8a357084c12591a98b5a01f28d3c6a100b609328d2c21302760e8c12691a3831a20648d0c8cf0fd50e7e03584c682ef08bc0bb839b873e10441cd50a980e242a28cfc5b109854676274919b8d121b228ccc42d084e10a465c51978bc64656234879a8e870864020823a8e7f115431291168e071d0c332873e8dff1c0c33186fea32723bc412c8d310494646395872d1b69463e14c83028b0b1a5c12043bb8b0a17d21dbc3bb076e108a8c6c46708d6099a8c5c4650795089e1088033057e089a8c4c0a301c5461e38c8740a0df072483785f4a16b1afc13341ffa16a07fa42cc40d10d22162422c8df108907960e381e481c3028c0705185839a071c07051838ad21c8a8c0c0a3021d45fe10e82a1004d45f63c68722a29f45c48a7807ea2f7014c8a95179874a09328bbc45f091545d61738714a2e71ab48b8c497097945be25580150a0945b624b805d097d45ae1ad8422a2d3105421082daa2cf086c35d8674a2cb084c1d5807722c709342d6c1150f8905260a485ad0ae145862689154a2bf13c4364515d85e22b6a8add15b15e21ca4575515b8e561cb4593515980f6202640488e50f8d20c646a8830a2af1b141258115118520b6471882ca2ab44fc8a6807a911344d44445153892e12f48a8c07b229f21ac8a6c8e30f89452e2bb914991da224646f8890a28f13bc8a2c03d0959450e5868a89040a2a8a8a0c1eb153144fe24b8213102621ac126874b097d44f627686c8a2771abc36548e988a611ea3ddc8e90f7644e6458863ea26f10ac23e48dd91da1d9c3dec7bd11b944d6471886aa26708441135131918a1b123b9c76d0ee544be0e88a74a25b0c7438a512b84a21c52894c6af0d911c6e38d85f4a24f0dbc33e80350451212e40988e31095449639c8786a24713ec2fd850c81d318d4237879c81cb039400a80e8a0a3119c8285117a22e18fa890c6310eb21e6a88fc1c508b603d40f950e588a6439288ec7350e6219d288dc4370dd21dda88cc641222f11fc88ac8b5116e2192889c1c903fd443e231862d0f4a1e6c35b84410c22174e3c486d909291456316910e8a1f143c2e98514a22317e431d510f8f4a4436231879ca217168c884c89d0ffd441e30d8788892b1e1c3c487190d1a19d2249c495081e124a882c04709511ec600887b10f5d440e36f8504a10f0cdc843510188da1e7a87fc689094d43f6345826d0d9943ee10d83bd04ea099287cc67d044d43de10d826f077a099287ac4690f3143ce2d884c8a1e3086c35a827304c543be1e490d2a1db0d8c21150eb89c243a635984c8a1cf0d6c1e650e5885a11fa871c2ad069d2136467884ca1c3137c26350df8432012401350dd87060e4421150db91ca1f8a466c8e31199436673385f4a1af1a5c02484aaa1ab239440450d38e321d6a868c5b309be1312867c4e1219b1acc26350cb8b66137c2644811828a108a3dcc7b91021432601380ad839a02b2863c309060a108a850d0a10ff54316360831e900708b401347c3900619043e188b899eb182c2ff8cf482eb05d43fd48018a7e1efc40050c386160a42860c2670d761afc3cf50bf8d82131a85ec6bf04c942ee10d8266a17311240f1417591ea22ba0b2c17502ca009a85bc16302de009a0f1c61903c542d60a38422a1670fd421e8341091542c636084caa13b071c84e50af84361b0413347db91aa1f6a856cde30f4a36a284dc1c72135220647a88808fcb233c3f250ab8e321cea41fc7c3107d42a63608264a14f22bc44cc8f5113122163f888b08f7f1efc442482191d62082852d0451161428e44c90a191ea239a450c8b7114122763de889ca13f228445b8846a127071c849509d8c3a426e21f81e4891b0cec2465099887a42023fbc61d0fed425e41c88df0fe5424e30f9092a12b07240e6810ea12711340f250918e5610cc3ba508586764212847c29f063d1b4e35886c88da31b4433086d2a11b1f04478508b815e1b948405089a08a41ea843c43d091541ee218907aa10b0fd4245503b87e240ea841c21d043e108a840c29f05c141fe0758326a0fb112c37b878aa0a71db4829507b8eda182c3958774a0f3114482a5077a0be11f283ac85f0fe323ac3f85073a0be11ea838c22b08860b6a66cc42d08523362837c14903fd20de4758836922b2454013506d8aca15ea835c5650b4541a606d823305c5419e1ad9065853e110c21150638386182c0ec50618eda0f7c395847b0ee6417e822885ea0bb11140b48480a0b72c4407a8a98a0b3114c2288cfca0af0c0c20483aea0ab0d5c1d750538c161dd2828c1c9033207fa827c6870d91413634984aca097201c08ac8e31025044e089801b022922ee42e847a90cf1f0c43347ad8f5a22ec32f482b91a620aa414c8f5105141260a18026840307241005047845e0a42822c8eb11d1410e42e904191ea1fea81fc0af05c140f61f7903b8876122a81cc44305b91fde0e380dd089207923e0c7c10fed40de3378663089a187c24081e30f1605a43a041e3838e05ac0f144838cde19a40e481ff033606643ad4481838e078a1fcc48307f2120281ac1c30bfe10ac10581d88c8b0714312845503e1190e32285cf0c8540ce37184210be9) (ReplayFast.packedGroup 6 0x12c8fa921300f91df6358877ca4273e0c35684970f9e1f3442d88ad10e6206c8df84bf1fce165c35892130e9a0e843be521d89da1b3a909cf83092e1f3c42d8873237e3f9c35687cd115a206c10982850496484c7e852178116012c03680691ec63e0c7998fdb04ea1ad48fa81bb1eda04ec03c921d0b2e16747f383bf0ef9022e90b808b01121b4290bcfdb1e663f5c025921700da019c7e78f6323ea1ab424b91ab00fa0b9c17f87cf0f9a3f8c42d88ad0d5e21cc40d84bf0e121d342cb8fe70742488e38a866f0eb5485e8fa8fd700963e0c90b8fcf1f0647d424b804b00d23d8c03c87cf10b621cc8df921f23d23f9a910c6850e0d487e352853b22e148763e288e30fce1f3c42d88730f8e23943d78497097e062425d865d01de004290dc66f0e2948667c18f631f1a07ac75c8fd1026a11dc5468aaf08c207ea90bc07d0b5a48561d1874ca4270bcc8f44267843642a20d6cfdf04ce3ccc0d6920989ee481e14486d098cb03ec3ef886e835b31949038f83035a4822908c61903c1483e365920b8cc61c520d6c28709ee06b27a5c4731fc106b67e88f4b1fae3ae404981ad1eda3e340e8847715022c0c21f81dea40f481c904c4f70da1481e0bd8fd704ee0a1c7e78fd1074613dc0498af51f1a483423b8b028efb1df43ad4c65a4123194905482d905a204a632cfcf1fae0e8c27b920f240e11a4632520f9f1a13dc7e78fd7074605ec1438fd108ee024c5818af5241b11741e5841109154826904920b83663e0a904c6b504ee086c132826308ca13dc903cf8d02f63ae455881191ec607ec902c1eb1785480e35a827709e22342900c8e30fcd14ae021852a8e13084c38451ff8e42108a8fdc13b031947e614286d0a3df1acc27191aca3d70c2c87851e58cda009a8e9c2e70221455624b83ab237e1d34438d1d310e143ce342804309b614ae29684aa8a3b14ac28e85f48dab1a2436a43078d62138c87942679fbe455413342c9860e0b2405482aa878f1ad436543c387860f1c211515585da19447ed805323ca1ad43588fcf1fce47d48aa51e58cee44f28bcc6b30d95235e42d88d6a27f086c1324ebb8d66136c468c6890d9d22f62ca838f0e81213e051811b02211fee0da8f828efb1994365476583763db2133cfdf05da099a384c6ab22f11c1e36c86fc810311b4211407f80fe000404046d589b61b222cdc3bf04c9164e36c871484cf3f7c1338fdb00a6125c8fa807b0f8e1f3c3e687c511ca216c45688e3117a21cc40d85931f9e084c3569173049644fc7f386b123de1c5c32f870723d1164e35a8685227911ce38c877b0e75099e7ef82ed04cd0d6615384228663164c3be873a85eb084c35583ab04990bb635982b989c6131a133cfe11fbe3f6c24b805323ea01ec3e787cd10b622b4439881b04ce0e843a68fcf05723f5c1df83bd1fce46fc7c142b99fbe014c8fa807b0f9e216c439849723d63e0c8df8fe705721a948f442b980a63f7c8fa807b0f9e216c439849723d63e0c8df87cd115a206c13383a10e9a3f3c3e288e30fce20cc42788d122f612fc2cd8fdf0d6a086c15c826305ce0bd41768fd085eb47941858fe30a763d8a176d20106610ae67f38fdf0d6a0e8475d8eb704e6093c7e88fe90daa47ec7f2876511b223d43c687fb10a23f8c29d870905da0bd415c847308ee10340f98141030d0ae675d8eb707c20ccc1b382b923f210340f48359030d47ee8fd920107c147ee1b98f6d23e71634344804723e547ae02991f500f61f34456881b04ce0e843a68fcf1066213c3e7885b11a247ec7f386a90ebe45ec7f2868723d63f4435a83a103323e3423b83e106ce47e412786caa3f347e47f1853b06663d8c15d811701463d2a8fcc6870e2a1b2433791fe8dab1b5436b87151fc547ae35a82730d951d3610986ad0499099e02991f500f61f3c42d88d110e6125c1338f83237e3f9c8fc91ea84cf1f3445688330f9e216c46887c711ca22f43e288e304ce3f5c901874d1f9e43ee35a90faa4071f3c42d88d123f647ae8f58fce84cf480c7f386a9227e3f3c10d86b504ca09cc7e892010d6a086c13282731fa2099c1738330a407125c35891fb0b6a3f3c3ad82130d5a1c5c32f86d723d1480623b8f8ca3ff17243a051fd830e00440f4809d01de045c7b151f98d6a086c8fc51fb8d6a086c1e491f984ce0b9c7f4878d1fc61b5c3528708a3eb00a401691f48e9b3f9c3568213092e1f1c3e787cd11ca216c45688bd10e6206c25f824d04961d34173865f0daa1b5c7f186af0e2947de23786350f3547d67b6858d0d1247ce27684aca2c7084c1d1916300fd47ae35891eaa3e30bc412551ef892e084c356824d097e0e842cb875aa3db0b9c08b51eb8d5a084c24b87c70f9e1f34472885b115a22f4439881b097e092c2cb82e70eb619bc38b87150cbe1b5c7f151e99fc6479e3c68fe8a3cb0c3487851e38426204c12582e70226478623791df8c6a444a8eec0130d26476e2c584aca3b301f48ebc7cf10b6232436251d58eb61adc28a51d3915a206a8e8d1351185473e179824aa39b1bec337873aa28b13748a251cb80e242fa8e4c7190d2619d28e3c04d1ec54716349858b228d0016027818d000a01f28e1c3ab234d4706017802b1e9546fe354859d097d46f6463807d237722b43e643d38d7a019426443d187a2105c1e951b980aa)) (q (ReplayFast.packedGroup 6 0x11ce1c0808b0f9a22b440d847324761af4045865723ce0e841e48fe31f9e1a6c126c213049911ce1c08f830f9a22b440d808b0ec23f9c35e86570742469c92243819e663f6c02984bd01161a7c24b83810b2e11cc25f42c98dba0b223b2c44708450e067ed84bd0ff60e047f38fdb097a3ccc0298497237e11ce43588e30f8a01f4016876487033f6c1c081b509790e060ad8fd11fb612f43d78fcf1f063d2c1098f3300a6022c34f84970f8e1f3c3e688e510b622b43f188731192206c25f91a704960e840c0818523ce12f4045869f02b63f447998eb91fc60bfc7b186c50cee19ec33c8fe51fc21c6486988bd0b1619b43348f6d08e61d0416480e9005a0d9c1c4838102b2108c1f98bc308c6172c7c68bc104162f2a3d7cf831fb63ae410d826f077e1afc132826108da01a41868f631fc614ec6458c67030a07ec5e344bd897a3f3c7eb8f3300a63d2c3e687af115a3f9c40d87089e9701fc79947af81161a7c3e7885b1192022c3b18fe50b163d2a25ecfd7011648ec25e8f3300a6056c7e891c70d7e086c43987af04c601a47b1921f23d112f6799805301161a7c24b84bd0b2e48dc25f44bd81161b0c1488fd71e66014c0ad8fd1097a45948e3c85b0f9e01fa8b2c08b10e61ebc85ad23b0fcf01b410d83c9216912f679984bd00fd1ebe185830d1ec6487c7f1465781161d8c3ad87191fc912f604586c305223ccc02984971f061f3c42d8873237e3f9c35f88c91fae1a7c3b18fe50e321d6c1d08255049e12f42c68f4a897b3ccc02987cf10b621cc045869f092e12f43e288e30fce23243e388e50f5e3e0c7b6802d027647f432b86c4a29b011c01347d18426473a0adc7d102b63ccc8a684cd238e48642cb85b10b663f9c7c1923924823db4016813b01161a748b280771f9e1f1410d90a911c60e843f3818ca483022c2c68047095a1a4c92152199e66453426691c703763db4016815b0fa248e490c8f83247f01bc262521980ee1f34456881b2432132434c86bd0d823f9c8b28fcea433022c038806b1f9e48f47b151c781161f447eb923f229a13343e88fd70116471c26486bd2475471e04591dd0ec63f928a6c7d102b63ccc04592191eda00b48e38fd7247245342cb85b10b663f9c7c1813b00fa1f343e284d9115a238c4c0881b0fce470c0c68fcf074242a28a6cf3302b61f4490c8f6d238e45347eb523980a2490410d8fcea29b1f440ad8f3301160ca40da8f83009e01fc3e688ad103645347f384d923862ac47e781350d8248e28a6c6bd229a3f3c10d83bf2151471e045923f248e3e0c03f924b1fce1af49249239238d492e3b0808aa4931af48a68fcf04360f248545247811648ec016804f00fa1af48a692459f9e01c42655219a43206ec7eb52438eba3f928a6c08b0d421f34456881b24724532920c051009e3f3c7c183bd215148f635091f0a4331f440ad8f3301160ca40d88f83243248f491c923f8b6248ea91ec04f0d321b048b18fcea47301ac26551e38d361b128a6d1f11ec51f463e88fda9d6f1d747f3459b8d7e166a3e8cf3300a6022c269869f092e056c1948eb7247212fc25e8627229a1f1c3e787cd0f8a239442d88ad11c61ebc464881b247a3f3c109824b23e20bcc1748f63247e3f5c0dd81b51eda3e0c8f1802d027604dc00880af09fe150c050888311d61f4291fc21304960bcc7f1870923ce3f9a91ec08b0d3e125c25f8597247a3f5c0da8f830b3a3f9c35f83bf246b434c91a523d81161a7c64085c91e9648ee3b08fe6a29b022c269807e9e97022c36287630cee19e47f28f4b1fd11f768a687dc82b70ca404586c3052a056c3fd52359fca19ec362415b82b613640ad84cd1e66013c194808b0d860a541478fdb092e1a7c91c91bf097e3f9c2cb86bf077e48ea0adcf330652022c3618295051e056c1d09235009e022c24b869f09a648e48df84bf1fce165c35f923ba1a63f9433d81bb1eda00b48ec52398116134c91bc86b11c61f1403f415b809e06ec7b6802d0276056c7ed80710d8213242cb818d0fd6233c3e5807682b706ec7b6813b005a013c04584970d3e134c03e83f307ea0fb43e387cf0f8a3e346b78d3511ca216c47187e310e61f9c8df84bf030e3f9c2cb82050d7e434c0ad872d1fc948d68e58fdaa45f1f3419788ad1065489626684c6a3df01bc8f745b780de16dc26451a580b646928fac2870d993f7e3598065098d022e7ef868923ea3f7c359922b011547e603884c6a3eb3f6c91291f923e9481e47187dca3f33f7c04584cd23f147d604584cd1fbe481c7e88fdf1e66014c8fa922f0d321ad43578fcf1fc6084c17992310495468e029813b234548ce416832ea453045c173832ea3470eac2ce91a30e9948967ed808b099a3f7c91492251e660a1c36852259fb648947e78fdf1fae47d402e922f0d623f9c38492319026238c3e28076a45f1b547ef522b899a1b22914d22524523ccc0d9922aa45b18b4327522b9fbe1a249128fcf00ba3f5c7c192291e661ab49158fe70b3a46940dc8f6ca457022c26686d31fbd48a604584cd1fbe01d414586d0a44f09dc36852259fbe1ad436a52138d6a1b22428c8f510a21032904c7eb119e1f2a36ac6892279022e7ef808b035b1acc36a408b835a3f7c04592091fbe484c0d6521788860e728f8c21323e1484e04581b51fb6485c7e78f330116) (q (ReplayFast.packedGroup 6 0x6cc86492051f0d2bd69268243037a40440d98f8707a20e8c57a5131a1aa44c27efcfdf20314936266924d24a21b448145251a38a40b40de87632021493e0de9010a34b46947c3524ba49649361419011050e49069209028a497047c02f803d249313bc04d480d8fca2032923c03d09e2026a922c1d11f8d490e3269030a483471491fc763205948f60b484450c3a120291dc311109d210e42183aea4731ab402e82f30a661f8a8e9c6ad00ba04548e9824aa46b0c6435d90baa0fb0c6483e51eb8276061a877c6bf21dd1b761f5848a859b0b3436e91eaa43f18fc42988b098cb01647e882f718c948661ad8394a42b0a9c33a4889911245c2385c2f70e1548462ca84aea3fb0bdc56d51f58dc247ae05282aa81fb015407e51e98d5e164a8f3c685227503f60f580fca3a318748b251cf88d2108a3f6c1d303aa1fb28e6c41303c942be02b90aea38f05fc3d843bb877645c28dfc46f236318d410051af8db24722444c8890a9d46b62c684aca33f103c1ea47b38f6603ea8c6c03d0d1212aa8b9c2f110e5097e0fd846708d6097a8b2c43f090121c61d18870a2c309dc031809aa2af2bfc0c28b28a2ab086c35d913f004e0d840a547b38fbe1eca891c63503f944861388063210d43260fe85eb2191447e31781fca23704ec018809f0f61443e2ca904ca19307ec0fe8417083217b40a590c88613086c01e914709521984131913f06120c141e78361004e43f628180aca1f73ad42fa50f980ae48f287bc6a10495434635c84c89f9f015c178824b235e03f2438cfcf10e21d32865c6850d911f8e3f18fcea1831a3c25550bd88ca0f3285ac0bf004d42be7f186ad05e21f8a854c62f0401424630981e09ecb14d42998f6490e703ec8d7824a8fc721cc3f1824aa10f0c3483ec6bb04c541e63f28010a0cf1b04264505381da1ec27f4c6ab22c13f9e2ff863e84cb09bc13248f580ae46c2475c05123551cfe104873e81171a8404543bf83920efa472c21b2181238e026923c91bf1abc8fa48d580a247c2469c05d22a9230624b91be917f017490a48b7842243e245ac76d223522b688785149157152489141d9838607620f9c1c503e51de63b68778844b084411242238422088a114c2110451076e0e181da83bb070c0ee41d78386075a454c3d920f107d60e281f483e307140f841ef838a07ba124c213049112fe24b84be8497084c12548698eda42423bac76d0ee912ee24b84ba8eef1db43bb40a190d20282424c86910911fe643487f890ab22dc42a47b5916e1ed2453c8b71169225645b889490fb22dc43e47b7915a1eda43dc8d310f520e646f883890a723ac42947d391d61f4a43bc8eb10ed215e47a8856908323d4420488b91aa222a402c8d510091f6647287d88f57238c3d5465f9182197a452c8bf0cbd178645585e09147229c2f048579146178242ac8a90bc1214e45285e0881b215c20647d590aa10323e9c853081902863ea80a08f6b1f4c05040118f6a00423d9c7b300211eae3d580108f6f1edc0084fe58ef61a348e64fe38d5a01747f0c53522e13f6e0e392109faf1ae42614fd180b2487a3a6c05d0e99161610c8584844f1a041134fcf80ba45ca7c6c62b223d3e0e22f90869edb01bc8684f6380da43da7a5c06f21953cce35a90fc8297072c0a542ab843a0aaa131c21b04c5098610d82608c8b082432241df838e077a0f0c1c703c1079e0e381e684830864120423f843208fa11ec2190479097e10d825e86cb087c1b2423b843208ea0fec1c903f9080e0e4820283f707240fd4eb98872414a2cdc06d0b3516de35e85b69d6f01b487d42c9843a0b2246bc06923d5233e2349120919301c485748bd8c3641f2447c52509550b960c8802685bf0b7c20982e490d7137426347ed8bc210343f688a890b71394032881d8d72131a409c4e500ca42fa1e9c4e50b620f4a295c68f0a551fee23290668fdb22dc42b47eb855a02da3f1c85b10391f3e0e88158821f047c087408b84260bcc8ab4005800a06f404547cd91ae1fb23d7c0150221166e10d83c921790efe10d918d03f50eee8e886c481173f5c04580050ec647147f2426784360efc35f826084cb086c1328263076a431a0adc21b0b350016799808b000a13342698fdb02b6012c028804f1f9e3e0c36091ac82b73ccc045800509a63f6c266815b0b1a011c25686610d263f9426185b11d6d056e799808b000a134c7ed84cd02b616cc91f415b9e663db401683bb011600142698fdb099a056c7e88f8302761ebc2cb85b11fce099c0c687eb119e20648d391cb1f9d1ebe0458f33000a134c7ed84cd0b223f9c3d780711f9e48c48e147af81163ccc00284d31fb6195e26684c48b231af48cf43bb9fae3ccc00284cd0116134c1dd8fda897b22c4239c8eb111d0eee04587630ec23f947f391dd0b621af42644389a0ea11e21c0c5910775099e1d083ab1f9e09bc133400581163ccc2398597070216c47f385b31f061d847eb815b1fa23ae43ae8fe91fca0e247e791c30756204c40c88e3119e1f143f580048713086c03886c104de42a413183b5218e0e243bf85bf0e0511ce25e8f83036a11ca25ecf4b0702022c3e787cd10b622b4464881b097a3f3c35091c3234e3f9c1d086bd246912f61c08071216111ce7eb8f4b02b63f44799808b08e60144027804d1f9e3e0c7b1830b2169) (ReplayFast.packedGroup 6 0x3fcc35381f90dc63dac17f923104951ebe03790cc8dc71334371901900d643a42cb91f323de46947bd46e3899a015c7a0802b0e86134481181230d1247cc7bd836f00ee1f1c3e290d5022a08a4125805b0d060b9c7c3902d00ce162c3d784ac83f340ac42582731fe60a1480880571e82000c7ac802b0e861b8c811880d1ed6048c81586a700ae3d0403d91630f8a3e1c08a824b05ce044c0fc81f70f3d2036353802b22e51b8e815884b04e63fcc35380571e82000c7ac802b0dc645e442d880c909f1a0c114484b8da2212c371c4cd00ae3d040018f590dc640aa425d0231f9e138480c902b0d4a015c7a080031eb200ac8bd853b1ed6048c55b46e389b62acc80c45018a021b8a40cc35b079d203680c8f6b0d660e7a3a1c0571e8201440268ff311ae3daa001c0030e86431a3f1c4e120311f7e406815c8e8740ac1398ff30d4e015c7a0805104f63fb414290110fbe092c02d82e705fe3e1c3a18f6a8fbf015c7a0802f24611f768dd807681fb010c4254003a056015c7a09023000609ec14282731fda40447f9802f0d4e03f426684d12032010c34491f3095a47bc7bd85731f0e04ec1b7805b02ba1f9440c40fda056000c1398ff30d4e015c7a0805104f63fb40178285202245e47b580fd00fa1f1408a805b1f0e1d0e033884e8477438c11140fd80ae3d0417388ea8007408c07e80031fe61ad4344921c800740ac02b8f4100a21a9c11d8f6b0a6e0bfc125881710361f7c8dd80fb000601da169d1f31ef508ee81586a70475099617387e28477046c02b8f410476134475d90188477028c02b8f4100a240448b18ab100fe3e1c3e2806723a6138c80c40fd95ea408c7e7902b00ae3d0478e80fd05a20b4c7f6802f04ca3fcc35a88d704763dac27a901884cb015c7a090231f9e03f41688fed005e0ab481580510d4e01ec02b8f4100a200bc3e387c521aa0454111824d06ce450207ec0fd04ca0d243a192271fe50d2602b8f41005200bc11e8fec84cb3f3c07e902b00ae3d0478e86610d163fb40179161203208ec1a48ff2847701c413240fda056015c7a0804304763fb401791612032489c7f988d71d6e01c47b58f8721e2013429b8fc705ce01f43ee80fca44f40ac02b8f410693014435391791ed6046c1a4920385ce46aa8bcc6a700a245ce17f91aaa2c340ac02b8f410d4a454e299917a8d9f1a2c367514187420fda863c4f30da13f7e8f78f869f9f13343684f6d80ae3d04268919d204508ee16783870475312626d84aa977b1a2c8bc4acb8d82098a559c6a510b7014c015853322a5212e02b8f41099a13448a044f5809a13d23a1c8d70d6a40ac78e826500e240643a182611ed6015c7a0804d109604a481184d109e9212e1f583488e8740ac46b8f6b00e2406429d80571e823adc7c386b505ce13dc81184d11fa221bc3ef925e89ef13cc36643bf877e0b4411e87430cc2198c1bf8265218e006c13082ab0772108a27ad1511fa10efe1c3924a84ef133c36241218fae02ea02bc057249d01667b6901880af015c92086890b8e451a02bc05701263f1c02b92410242408c27b884b1ed6493442d83d700b2400c78e81b31f0e07ac04181b91f9e3dec7f992530d6a0efc7f691b706de0e6c5de4057a482048481184f710963dac9268ab32482048481184f710963dac92680592006216c13b8ff300ae0bc48f888170fbe13d2425d24109ee216c02c900300be2b2c01b8119013645840dc8fc705023fcc0d98f7b08ee3fb47c3836f0746016c42583e09597017c56580931eb20484811924109ee016480181b91fbe3fb416f82b5188231142a58c489fbf3f1c7ac8f7b03a249041eb8f1d0076494c34581b3047e08f47f98f8707a2110c1d181df168d2b2e02c81212046490427b8fdf159600ec140809a9597400c7ac8fed05be0ad4561854b15953f7e92081b91ef60f5c8e29247205a0a041b9839b15d10486901902b248601648018fdf1fe6490427b885b0da2157c0938121010a3d647b590cf013e015c80c853b22e5480e921805920063f7c7f9924109ee216c35786d10abe1b241408127024219dc7f68f591ed6497402b904b23e113d60d984f51f8d3f7e901924090b73f7c814869b0d3e40ac42d90189fbf13dc7ef92271fe53f7e27b8fdea4bf03f47e34fdf8d5a3f7a92ec033056a44ca02dc05b0746093292dc8911145496634a823ea4af110c8405255832a052a929c2810076018c4c052518d1608f2926c5351fbd492e16b823aa49346e47e352058a4a408a8a0d0230d12223a4c0c6b50d16204e89f8263047e1fec11e43098d2e08fa02cc9811fe609c403180590256492202cc059099a26047f9827100c6408c184803d01350c26092830889eb03f47c3430980b213344c08ff304e2018c9259203036640a40de84cf061240642df906680b326047f99121205609c4031924b1ed6204c80c80591fa214ec43787df111648147ac809f09ea408c07d82e704c619842a78507007a13bc25544f593023fcc138806324963dac09584f503663f1c12f91411f0d492601e84eb0135481609289811fe609c40318037249144be34b823c902726044098ff2a1933d647bd8fc703be44ba57ac48920612606926924b1ed6260427284f52032408c29a81bd036640444388f8693032bd40498af51f8e06e4092924d24963dac4c08083011a)))) (q (q (ReplayFast.packedGroup 6 0x3e432e91c68007000418686bb000640a4139913b241600021ddc4cd11a1000e00086bb1ed6015c7a0800307760efe26684d323f240621ddc0571e8201342d78f5907763fb4017807a877709a41688331808244ba001c001061a1aec78e80031fda09a4131826100261c5423486630dc208f411f82cf22d5000e000830d00ae3d0435d867d005e1f1c86a822906ce000c8088659205a449c1da8f7a834b000426587150cde198c36f88cf1e3a0cc40d243b580021c542c780598cde198c3a040038f8e435402b8f41005e22dc1568001061a1aec78e826f04c20ee41da871506961b842428422800340ac001902900b216a47f680010cfa478a000c3bf1f0e01640008f5900ae3d0446391bb0b5e3dac03387df00ae3d040008f5900b20eea427c67d0d3644c492e45af8056013403d45a98b5e46ec463805900023d64815800320521a6c02b8f410d8a16a433b867b20460124816885b0b16406426c84ac8b5f0efc7c380571e8216bc02587df80a2014c7f990190e1716cc85845af80b2015c7a0800113010efe02c80571e8200047ac802b009e01f41df8fed00ae3d04027805900023d64815800320521a6c2d7902310b607e480c86770cf640b4024865789b2476a329c279071a08fa2d7d1bb118e0efc7f685a980b240ac00190290d361b1433b867b205a139c2cac58b0a43012425643bf80ae3d0402c80011eb240ac00190290d3619f4362804f077700ac8de41f980561a6c8ec4059800640a402c8f8703f23fb433e83ba83f3015c7a080591f0e013c0008f59099a000c81484d52046134c80c802b1e3a435c28b8521034a01dc26287c5022a07e202cc0032052015c7a084d52046134c02c43bb80023d6402b8f410056013c03b80571e82000c81484d32032135481184cd00023d640158f1d0f8e1f1486a8115045207e41dd83bf034a145c26386610cd245ba1dfc5210b0e129c88286931ef60ddc81641f9800640a4815807100d607e21ddc0571e82000c81484d30cae40620fccff303f23daa0d2c5af0b5217d2000c0032052015c7a08001099a135426990232032010c292884f21ae12a433b86610d263fb42b9858d1e9640b40178f7b1f0e0ddc09d81898fbe08a2000c0571e82000c81480011fda19f481580e18d364332000c00100ae3d040c48f6b009a01f40c48f6b01c24064815800320521a6c3e291bb077e233446390030d8a194c33b870b109e14dc81141898082086400080e12032000c81480571e82028c0358027027216548c081e921d201f43e2811524020eec2cb81a503123e1a874c0571e82013c0288f871fe60694858459581c2406403580571e82046c801859500a243a22cad02b00ae3d0403f87c5022a1d0c87443bb80d6044426582e70d820eea1dfc0571e8201340208003205240ac3e28115077e3fcc0fcc2ff21ed00060fc8b1f03f2038480c80571e8200bc7f68697109e408c81585371ed6028c035811105ce000402b8f41005a3dec0178fed01c2406434b884f204640ac29b8f6b014601ac86f814503f204448c0846b000640a4014869b1e3a1b1433d902d0b2a0e4c381824108960b2c21140018002000c81488c3022a43dc874cff30d82438e26c84c683f340ac001902900ae3d040178fed005a3dec014869b03f240b433d90cd8d8a231c437d1bb00fd213e26b880c8fc7136486b41f98d2e16541c984af01aa0902070d02b000640a434d80571e82014c07087e322e245ec4378029005e00b44458fed1ef6213c34b902303f2153c33d8507242240b23f1c53b0a663dac08e902281c3010c07043bba1ee3fca070c0e107750efe00190291e3a0b44134823d077e1a5491f9010877740ac7b5853b163d038602b8f410776408c3f180571e82014c00190290776408c866807d0f8e435429280e123120ab422488b709023fb430c8697095d43361dd90230a4a139c57ac58d2209213e02b8f410fc700bc7f687d18d2e1c3e273880c8777015c7a080532056000c814869b0a6607e48b091710cee19ec016886f205a3dec44585950a9e141c25741f98d3614cc1dd40fd8d1213a4406400383f2000c801902b00ae3d0478e870f2032014c42784cd01fa3d6401591f31ef62bd43e387c521aa04543a18ff30d6a01a43e88fed056a4974111868306de40b43f1901095eb015c7a08f59005601da427d02b0e1e406435280571e82014c00190030d12213c7f982f32472092c811881b09d246ec406898180f600ac7ac484fa0561c3c80c86a500ae3d0402981f900063c7403487d11fda213c017915320451f4602487d0909f1a24274880d1eb2400c02b8f411fda00bc03d87c721aa0b7c15a925d044631043418275205a40441b78f7b1097011c887480d8086223a3f1c275236d1f4613689808e871a9c3e8470f83f201ac17641f99ed6015c7a081f90e1b00b416941f98e863d6402b8f412056013437187c5226a1c340fc90188e1b03f47e8465986e2213a0fcc0571e82013400190030dc61f1481582f703f2233438686590e1d07e6815853703f21384811474380ae3d04001900320560bdc026802b013e1b8c3e2920701f614dc29d81f90fc6408a371c05700ee3d020fcc0571e82000c801804d205614ec80c90cd00e201dc7f987c50d4e045446a4003a056015c7a0874300063d64015884b04f60a141398fed2022) (ReplayFast.packedGroup 6 0x1b2211dcf7b00063fcc02b8f41005a3dac07890110476013403b87c5022a47c480184e120520efc7f6868900021abc3e291350692204a1dfc68900021abc02b8f41005a013403b87c5226a09ec24486cd077e408a270c0031fe603c480880571e823dac0268f7b005a08ec03b87c5022a47c480191350f8e43548938fed00921a5c244902309aa3f8c27b90188913015c7a0802d009a01dc3e387d902523f1c7ac81d1013e02dc15684e084773dec02b8f4101e240440018ff3005a3dac026823b0912408c03b87c5022a19548f8824b20060b9c1a686570b2a40a232bc0571e8200b402680770f8a44d43e390d500021abc13d8fed06de08a433b870e8cab3dac02b8f41009a000c7f98f7b005a03c4808807700b63e1c329c6ad0d4240648f7902880b71f1490081150f8e084c02d83a30276196c124905323d5165602b8f411ef600b40018ff301e240447b5804d0912408c03b87c5226a1f1c86a84d5224e3f8c7f690190d2e012427bc7630cae40b2244c48920063dec11d80571e8203c4808802d1ed6013403b83491fda138634b8049047a09ec8148763205a139c8ed43498f8e4354000912720521abc8ce423b855a08ec2388f7b00ae3d040018ff3005a3dac02680770f9220c41a4900305e20cb21a4cf7b00ae3d0401680f120220ab47b5804d00ee1f1c86a83751fda08ec21e834105a2432211dcf7b00ae3d04078901100063fcc0168f6b009a0d24328823b204601dc3e387c521aa04548f8824b20060b9c1a782ad09c20dd47f644e180ae3d047bd802d00063fcc7b5804d00ee1f1489a87c70fb20ab41688f59013e02ec28390d7099a3f8c26c901884770d2432a86511ef6015c7a080f12022000c7f9802d04263dac0268489200608ec03e88eb0f8e1f1417387d921aa04541a8834f049a0ab41ba8fed05a208ac7ac809f016e1ec40a783dd15c50dd61b78222847712248018f7b069219dc02b8f4101e240440168f6b0002133427b90290d5e138436687c70f8a09ec86a81151fda0dd41b782e7047513de26686770cfa19ec7f685952059138602b8f41009a1b8a1bac0031fe6015c7a08f6b009a0dd412544899ef6015c7a080f12022000c7f9802d1ed6013417884f700ee40a43e2811523e20dd612486ad074640647c384e10f5d0d2602b8f411ef600b40018ff301e240447b5804d00ee1f1408a834920520dd480182f1091247c229ccfdf20310dd61a4902900ae3d047bd802d00063fcc07890111ed6013403b87c5022a1f1c86a837505ce092c244c24907463e1c35691ef20310dd61a8834f04f60ab48998fec8693015c7a08f7b005a000c7f980f120223dac02680770f8a04543e390d50d42449c27b90f7049a3fb480182e706a20d3c1ed83dd04562b8a078cf7b069240a427b900300063fcc35080571e820f5c01682131ed60134444807b0f8e1f1486d90d5022a43dc12682f905fa0e8407890190a7204ec1d484d906ea19dc33e867b1fda40b4024865286eb0f5c818848906ea3f841b3837707ee09e47f64fe180ae3d04016822902ba3fb42b985218d2e14821bac0571e8200b478d8f1f205a1d9c349858b11b212b442880491fda0dd411445399ed60d2481480571e8200b402680031fe6222403d87c5022a43dc10983d70d42093417e80f12032000435c8f8700de1f7a078c02d009a01ec3e291350f8e125c8bd84bf0a7203c43d8813b027e04f41d78ebba13e168a444c0571e8200b40268001099a1354269902320321ae47a584c31f0e165c09d80770f8a480492444f780063fcc02b8f41005a3dac026923121f10d2602b8f41005a3dac026807700063fcc02b8f4106923fb40168f6b009a1f1408a84f7050a400c8f882d30d5a40b480c86870002138c89444f79f9e00043e29135022a000c7f980571e821abc7b5804d1d7640643568fe30496408c17387150cc613da1a4c0010d1609fc89d42d38d060ddc03b88090451000e1a490291ed6000c80180010d763f8480882d31fda13b479942d391120dbc1694fe18d123f8400050e98d1644ea7f0c27522752606211871d8e3a0d92444c0571e8200bc02680770f8e435432c902d0d0e1f1489a82290446194415a8f5901fa204e811870f8d920efe02b8f41009a133426d8fe120310d26001900311122604874834900021aec1df80571e8201fc3e390d51e3a204c7f6867d045223447ac870f0d2640b43b18377202243c60dd8f7aa1d3000c4448057026a2ada409c6970092204a1a4c0010d76015c7a08f1d005200bc7f68697069243a411f4981877e015c7a08f6b00fe1f1489a804d002601c480c869f22e214d48118981005e00ac7f68f590d2e139c447498180e2260480c50e984c61fec89f43bf80021aec02b83bf1e81438e0228695072608fa444c0010d76222480c807121c5433644d859ea163010c254502b89b246b2444c0571e823dac4c0802f1fda09ac44490109303015c7a084d30d3e3dac001917b0a6a408c27390310c9a155c2af85250259222602b8f41009a16a47f680490d2e1a7c26989810a0e40ac25684e7204614d4444502b8b1648fa4c0c0571e82435c46684e70b1a408c7bd8535005a45ea468c67d24b9233634b8049095d216e22e903a8fbf16cc265465d90620cba2d4c69f09a600bc33e91d889771b841554485a276000207cd1710976)) (q (ReplayFast.packedGroup 6 0x406404e82cf058e050c35780571e8201f43e28115041e1c5433186c8859f0004078826b06fe406404e86af1ed90b2e3459128858f027402b870d1e810a6e033904884d713b404e420f828603c400082e706323fcc106c6ad049506960a18484830f456492e4143813a015c7a0804f00a614e204ec00100ae3d0404e804b009e01440298f871fe6406435d87de827305141b2409d813a406400086b901e201ac26585c306fd027602b8f41013a00a4016802b1ef63d640dd81a51fda1a5c814815901e2000402b8f1d20221d8c816839304820b44149806901461a5c10c8027028a05840b18241119a0b5c16580d508460c6c088409d80ae3d0481484d3034a3fb40ac84850f8a1f2408a8831013a05ec09c90f71fe609a4135900320221d8c8168695037e3f1c022839308ee0904156832c82730b9c0d28fed00ae3d0481484d3090a1f1404e87cb109a1f24402920102b203c40008fc702863fcc034923504d209ac1d0900320221d8c23b902d07c21a541b39031027207a408b8113002a028c054813704820b84326877f087a1ea209cd1eb030e08347bd8139039e01140fbc58f02f1050e814869f00ae3d0426981a51fda12143e29135097e02742cc811522e2189c8dd88c70f9220143e387d9092e056407880eb00021c1478d8f1f04261d3445f8457075206140c090110f5609e427f829b200602843f681f6814313fc05087b5110e178420685430c7211d4107409da0521a7c02b8f4109a612143e29135097e165c7c3809d0f8e436c3e48805028606d480841f780ae3d0481484d30d3e06947f6820d06561b1405e867b0a0e40b42c588cc828704547f9874d074203c40338057205206947f6815900023c741eb8763052640b491d86951eb2050c0d581e903ee3f1c1da8f7b008a0e4c12082c7059e26021dac1d107ba08320a1c0f100ce056401080170272050c8e98f7b068609047e383670f9d02760788067034a3fb402b8f412052134c24287cb109a1f2440287c70fb205640009235063209a4135900320220ed47bd81a51fda40a43b1902d0d2a0e8407880671f8e11dc1f08367013a3d640518199022d027623b81d1041a07a408b8015013a1fac12043b5834a3fb4814815904d640443b1902d000203c418c86bb07260ed2242c05700fa3d021dcc67d005e1f1c3e290d5022a22dc11490f7085e0a641814383805e456446841a580ae3d040d2901900a616a481441a584420564078800100ae1ae403584cb034a3d64051923b052a0a3c91a831907060ee408b863322250e0e91a83190352045a0d2d02900021ae4078806b244a015c7a0802f044205640d2832911a20a54147880f246a46ec1de807b009e3e1a0d2c0010d7203c4035922500ae3d040d2830990de203a0d2c00101e2400c81486b900d6489433e80571e8200bc0ac822906123fcc13790110cb20dbc8168f7b01e20004035923506221ae40d24309a052015c7a0802f116e0ac415e867d0452000407880eb0e0a3c6c78f805123520c0e350805121ee09341ab8457060620ac3ea41598612015c7a0800101e219547f9805102b23fb4017807b2376231c1c1837f0776136c81443bb8d4219f43624383a0320e0c00080f10caa3fcc02b8f4102b23fb402885a909da40a21c3c62d0f350e0e640830981e2000402b8f41099a0dfc80c84d3061240a21bfc06b10390c2600086af0775056600080571e820c240ac84cd103a406426990290d5e1b3a0acc3090002056480c86b9103a170c2654159800213dc1c190f10706000407886551fe61ab418480571e82014478e802d00fa1f1c3e290db022a092c173839106ce0dfc1c390310f2a108c37080a9055608cc165917f1eb204e4922815887231a5c024823e8707000407886551fe61ab418480571e82014478e90110cae12147bd802d00fa23ac3e387c505ce436c08a91350d2e1d3425f83a10b2e1d8c8168049047e08f41b3838307221c3c01086cd03ee06aa387c0571e8200b40788f1d022e437c0fb81391f8e108c0ac82cb03a23d62366c0150152437411f4485a1c648fa184c0f100ce01ac80c80571e82121481484d30cae000432a8ff30d9a408c387801306111c3e02b8f4109a61ab4028838b071a3dec816802d0dc719ec03e91bb118e09da366c0571e8203c40359019090a40a426980010caa3fcc35680671f0e0144366881b0e9a01fc3e29135097e06142738ab102062f0a366c0571e8246ec03e802b0fa23d6232bc00101e219547f986ad1f0e015c7a0805122c64042242c68b09091956034907c89ef43a4814423b809a01da078c0f100063fcc02b8f411ed6013478d8f1f04763d648f9858d205213dc7f6802f0ca601ec26684d5240a4412329c67d005e1a8402687c70f8a435408a88b70452238c87b824d06ae10bc17c82fd10a2207c16144f780063fcc07880470b1a08ec7ac80571e823dac34b88cd205612b42929019099a408c270d2371fc508ee11d902901e2011c270910f205a000c7f986a100ae3d047b5804d0002163425686610cc61a5c7f684f7102a16568ba824a89ef015c7a0802b21aa19640dd901089c3000c7f980571e823dac26685af0f8a44d427384d920463f8c80c44898cd6486a11dd1f301e3000c7f980571e823dac0268f7b005a03c4808807700b63e1c329823a877f010411e434989e6) (q (ReplayFast.packedGroup 6 0xad420a842105c226ca956c4c709ba136c14752ab8d3e4762954c2b71c75449630b844722494a9e05a81daa54b093c1f68292a5471b7c2fa52a1843a086c18e529fa12600fc938529d854a0c8a8d2c5fb23494a6e39987370ce94a6623386330352444a94bc66b0cc21d0294ac467033207ea44fc53f0f7f1efc44f52938c66066c889529188ce069c0fd4885910a18fa947c693109612b406c81e6a51b07cc945c1750c7d490e53f8207152d3f1e22687868d9b490c60c86cd1f8d45be30f916ea4e3187c9385289a36a0e527e3cfc71b3d4a1e0b4839aa50710a41959282a4ef187c93b527d84a20a2a192c3ed04aa0a2a190c32508320c8291fc16b1fb522d6222923e8fd717ec3f588b48d9b490c60c927d0d994a0e14c82c28d9b490c3668d9e99b3093c1e846cd97321b3494185c124f249cc2e38dd31aa233646e48dcd24da180c942c5652296195a941d2831625492e3ac924a9a6b0f7c1ee8d34a507154c2e39281019612a2940d105212122261ef8888a4ff11b43ce527d840a367a93dd0450c7149e6309905ca4ef05a4938527581a6424a939c6110c5a1e843275271889a1202937c0d303c1418639586e9238e418447388ed10a220e4157526d8e561cb46e5526b88c61e949275269908220d2916c6112459490e9218c18860320a41805243a4863202130c6bf04c1499e05781dea4cb17f443452638882118c3d18490a487490c3d283e116254986397837aa487374493083f524862c4a930c207087e2e62842c45f21093c6e3d284410c221e1c78d925f88821e9c03e525d88821e22929c613087e120423187a50376123a927c43b07e2123a926c0b5058545668ac88eca49706841e7524988c61e8c24752458f461e1a921c3472261490622f833f091548fe0b481dea4771a4411e4887829a221a8e9c45f23a548de21a85e10e5e1fe447991c6a45b1e9c3c4471f8e3e15c2913c7210271489646e8eb8a43703c4905c7a5245948162ab9024a3f30db40ee45118a22176c31d51f18826103c208824f063e1e341e651eb86ae0f6c1bc51e38d2a1a443c5509d81a642728edc4410f4612128e9c33f2075471e37486070ef145be22687889047181c45a4821889a078a201c4291042217c23d840308020b0c1bd883910452086410883722dd46f61f6828a855f10241578378a35b11ec200837aa35305342bc51a589f614428bac78922e71a343a0866f0df945be161840906f5458641f88e0a2b322442bd48a584b6462a3dbc7b711491b7622e86dca2a723cc31c46cd8d9a30628a0c3e9091544ee115835d072944c6231848aa21f112406881df02be059c16785e70106024c013917f1e3e047c05650f18c22112c31687a108d21e243cd879d0dde3e1a871c0cd21c543a61158394a1c7030401350dd868608ac14550c98bda14ba860c5030a5e427e34784aca0fb21043a588a8a0a741cc3ba5049907e225a818c357205b1cbc6a7502988f6408e82f8776a03318443c3501181aa04da801c4fb0a15353e2198d4e9fe7116431481850e9607d41d78fed908a1ffa7f0c6bb04c13f7e236831c8d9b2c4c3668d9f040a3f1c5cc8f5988923d627e3c2091ba13e1e35b84949ef715ac0a54f6d84b6041418e4f6b8ff2225a7acc613059d1b3621e8b13068a118c366848b092240ec1f583f50f4635ec6e882071eb22e6478fc0d11e3d3d6614b8d5108b20d5c6e981c50eda17f4219885111ce21a278fc1df05c20b6c0b38f1e9e8718ac07a81f49e830b6c78fc691047d3c6e2e0851508c618b43cd86b721a5353e1bd883911da1dd2558c463087a1e8c24882d5a126187c16a8788930310e430586e50eed23ae0b4839891af1dec16e48bf84560e5a23ac43d066e11d2456c0d1212522263968766910f1c941cc484d81a2077a415c4fb0a85207e0b88398902701a401347ed8e521cac6a747eb91e21f7e453863a8fab035417047d18c0621a23e7c62f20a11ed68c982c08f5f110424244ff88d613fa078c0f10eff10f41a286cc8e1f1b94170470d8cd21b22367d04510d11b3623187a5092103c63d280f08caf180c39487748c731ca475c45a78dd22eda078c0f108760fc4287c463091d03c62a980f10c221e9c22087870f121a3437e8671115913e64488576890b0cfc23ac45f092110362c185f4876b12cc2d342d786ae2142078c40d0aa61bfc078854508c618b43d2879b090a0b5c6eb8ba70286357c6f986e9076a379c30685bb08ea1cac8ea84f90e3215a478c85f4876b17841da850e8bc310bc30080b50a73055c0ee42d78f4a154c16b84f689ff041c85444f787c2321216bc485081a151427b84fb16fe35b430482d689ef13ec3d2840d0a8a11d464f83e1868e0f82242c7a508c6184c21f81e50252124223ac6e90c0e10bc395877911de21ec285440d98960d1c3d283e187ea124a1dac87b0fe90e4e28285f485af1ba445a80b511de21ec28842cf81a20792163c047218103c6078826b8f4a0fac249420f849e0c72078c45d02460d1c8548bcd0f4a04a419f8347068a048c2a9815901e23d0c5a88c85016a312a0d2c0f519c90566309909a828733946eb80b5174d03c664680f518a9027630981e480fb11741f5848e80030004078826b06fe406404e815911ae0a1403e8ff320221f1408a88be80fb0b3c16381a480af0004078826b06fe) (ReplayFast.packedGroup 6 0xccc70c88c51db201ea772c67d00923ac276cc7c721aa3b6477391a3005201240238eb11ce608a41b38377230e3b928d1d0d50052012475888c904513b663ae8ee51dd2162c3bd8421082a3f943818e0384660b6a462c1cb0392014c028804f1db63b1c74185b303560f241de8ee70ec23b621e9c68f06650ac619982b106071a3c27382bd8a4612aa158c6bd1dbe380c71f8333039607040e68edd004e086410d86671d623b1c019867d0d420f4c36288c51186231c86a8115237644cc11482bd0562232484f914709b2386476d8ab30b5e0c0a464c58d0b1639cc1bb8ee487a7199c26684d5099e12b470c8edb0b160f4c772875d1dcd1af60e581cd0d7a009c35e83330d0a38fc10c8eb1082a071c20f91f309da39cc256858b1dca0e741bb88c9126146764b282051445412e0e581cd23c93ace210841b039a072435786b518af0c7c08b43499dba1a141a446bd86661a14024803d008e13b43648e731c321ad435986b11d8e3b6c77391a31d0606d47738ec71ce63ac420a841b083e3b641ca828b079a0dbc1d28c568a1307243668e9a86674ab41998ee11c7e012475882bf007a386401482271016203c3ed91bb233a3b7c35e8edd0a12135405d800900f51af676f8eb1044e203c8dd8e190d7a3d2c76d84d31d653d2e7a5904a8d7b3b7c70c85ef0836475c2698edb21c21af43cf51d79d623acc70c519d80923ac47708e3f044e203c8dd8807022a011c739803d1c3200a48ec91d7233a3b6c35a86b100a63b1c77391a30e123a0c8fdc1b51db147662768e3f1dc23ac415f8e73082a108417085f30bd2107c2978edd21fe14242c58ee5073a0ddc65751d7a3de412e38b8e829d670c2411348c983a23a6a3d6c1c90d371b34752433386661a6c95643c784da0f1a34dc029009200f49548ebf1c4e1a6c38b8e8b0f5a3c3403f807709a6014477a870b1d9d1eb601487171d1647bc4648ef48e2f013c03b469b9c921f1c86a91330446234434183671e1a3c642c592970da919e620a81c7083e2d6c66d8c4302ae32bc1f98394896f027c05d4333882a108417092ad0cf21c5c15d85f30bd200f4199852f1c42142475944b58c9a1242199c41508420b8495683330cf200f438b82bb038e1a6c02384e71c1a38440e88a77103a387415d81c703921b340e8812d255e2d741738319096e12d470b824b2096089a33cd2b50cf24ab401492a91c761a043d6880b101e20c48dd832f05ce4abc95e47ada55244cc71d467986664ab401487ad23b247ec02991d70cf2398c95782e706323b34356824b102a435411380491d7919e6029867909a64aaa8ebc0530052475c0248ebd044e1f763ee880ea3af19e4269869f23ae16ba8fdc02921c20aec8fd87c7105e0cbc17392af0476397a8fdc5f3039617bc2f485f1039a435411390df21f5438635c90e0a3b31eb415d92ad005247642848f0100920014468880b101e20c48dd832f05ce4abc11d8e60a3b317cc2f4852f057601d420a842105c23aca819c4cd09aa0dfc7794eb3826e2b12464c05300ed1eb619986af0da91a8e0e681c90632045a32ec1d11d450cce19982e7255a19743518717807a3822360d0d5105d1a8e15d832f105e4354113869b809200f470a465d8842106c199831f06460b9c9568029256a4aa434d868122661974405469b805217cc2f785e90be24aa4360832f106646ec03f8077099a014c3d64333a55a4ad495492c525921a8c70a8333257e3aba199d2b525921a8c70a841508420b8495692c5255200a438b86c121761a6c13a8eb311921f24418833308ee3a4a720c6252519232601485f30bde17a42f888c900f6014c02790fb23de39fa464c0290be617bc2f485f1099a01dc029804f21f639fc0d090668d3700a470a86c1052a3af41de8e7f009e01dc34d86790be617bc2f485f10f9246ec41888c7258e1b1472b84cd09a61eb61cf90fa8d831a6436086b51d6a3af4029867909a6476238bc1cd039230ec17b81171cad1a8e35192ad256a4b149548227101620c496392c925524ab402381cd0392045c20a842105c2071c728812d14ee074472a46d7a55e04b2351d2c9082a108417092ad256a4b1495485e90bde17cc2f89033005238ec70486812266201c08a92bb0d4638f402887428d471b5c71d8681005244cc86a88c5100e48044648e470d6a09d485d8e411c76084400c8415083e011c3448e35072a19d41b78717133a1eb435187531c9d232634d86c5099a134c72180470e16419c4648e351c6e165c1d0804f23f54aee20a842105c207340e492bb18754b2601e92aca58f0bdc19752c59d82392c0148227101e46ec01e8e29258717cc2f785e90be207340e4823b022e4362960c2f318754afe17986a700a220b6197882d04954af611d8e32a5770bdc08b8e32a5534aec9548e48a5770ad415d8ebea5734ae417b82f11da14ae62f985ef0bd217c472c82f321b14abe0e681c9022d4ab620a842105c2072c0e681c9255e3b8471f92b51d620afc013821b0cda25347638971255a089c76d88070d5a017408a824b05ce045c4d580f51cb54ad60e581cd21bd4abe95781cb039a4ad415b82bb256f437c71d5203839a07249018116a56b105421082e1039607344d98026a567115423e49a9839607344d48026a563072c0e68027012625c2957c1cb039a392401382191d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c0e581cd0446009c09b890084471054210822105b60ac4015839f017a071c023849f09462b0c5ac8cd50262265c73a815700fe20241114997805607340e480531566061c03d86510f8e435411181172406055c7388e7d049e48d2386c1cb039a25c46218eb118811976158839f016e02f417683330be6108420a85ef0bd217c495a82db21f6014c0158685156601ec76087c5244244d4383865c8e1714cc2a7465d80a61c2a1e3c07f0f8a44d415882b5055a00ac1cf8333016e02f417686850cba0f1c55992b51d824884383870b9d5e3f8c35692031cad1c1e35781cb039a086c013849f0d910f1e15a81cb039a0f1a32ec0bd0396073402983c7a1be3ad2176ce471c463c04779805309a200ac0e581cd0392437c75e82b500f6061c3e48651106245ec29a92291cc502f605b82b106660f1c1768e230d1e02f428384d920ce16fc25340bd9c8e07340e590df1d7a0ad410d8027008e39e4014870b1d121c5c3e387d90cba02f2360ce0d082a107c13a8e1b072a0dbc65b44df808e39da25ac05124621d0a1e3c2ed09620e7c05b82b10842072c20a81cd1c8e388c7808ecd005601441e38f0f21be0b6c75e828f056a2a9c0989033030e194490143c780a2072c0e682f30e86205c418832f056a437c75e439f896a02dc1e382b11c8e1b0478784210396105420d81cd09be0e7c1918e6305ee437c16d8ebd056a04b455d44b5816e0f1c7118e470d820ccc21081cb0836073477984b5063e086c38344b5816e0f1c71184b50436391c19981cb039a1c1e34790df0a46009c02387070cab139c32a47079cf23af4029802b05a63c4225ac6c1016e0f1c78782b11c8e10840e58415039a3b3486f82db1d7a0a3c15a92c0878f105421084b505b61b04158841b078e0c8c38684f30e0e3ccc95c8c4e93271ac43cf47e79c7a3b447648c651cb11c3626686d10e0f105421084b505b608640e581cd10051b5e18f92ae878f105421084b505b60ccc34286c1039a108420d81c9022e0f1c18f44b58d820ccc38687070d0a108420d84b524260c7a25ac6c10e1a1c1c3f386d7082a106c25a855e8fcf4abc158812d109d1c1e15884210836154438383230fce213e56e8b0d101f0cac56647e78562108420d8323082a2b7495c86b504c609d4245470d89e60ccc342870d0df91c1e2a890948e0300bc0158e3a8d971a1489446c186660c242108415256a0b6a351c78d1e2908ee13686ca81c338c471740b7866610840e58415039a02dc07090df05b60c22070c333016e1b6407084cd056210840e58415083e17c40e6868f21be0b6c11d8e091c2a388415a803311a2133c4058e1d0fb61ae41bf90d11c1604c42d884b71202141c33a84a70e021cc4391423b839a072c07090df016e133415884d509a639148e080051de223441bf880f1cc246ec11d40b78396073486f80b701c20ac40e681c90d4638247148e15056a23444058831258e0cbc70582e7026e0432351c4d509a639148e08f05000a3bc415a88d11016203c41891bb065e0bcc765870b058f1c5c74340b781c2133415883330842105495a82db0e0e134c05b8e3b1c8600bc3478523058e129c1cf8e350b1638cc726804d05a502de210841b00561d741cf8323016e3b04468880f23764b0a05bc39f082a107c34783030a46011c253858b073a02dc7378e51056a234436092c6816f108420d839f064600ac36181c7016e0ad472b809f009a0bdc35180b519f21f9c34e46a38d462d123f3c0b5029e27044e287b0816f00ac3f387d921aa234472b809f009a0bdc05b8993132e32840a787b08fcf00ac3e3882f0e2e4b1c1978e530e164ae23aec02b0be617bc2f485f121f63bdc15a88d10d1e148c253880b101e162c41891bb1df20cbc38b875d05ce0bcc7428efb0fce3b22383c41508424ad416d80e1099a0ac4199841f1c12385415a868f0606148c02384a71c1a162c715839d06ee32da1cfc421083607340e48117218a0e7a34ec7c700ed03860e581cd21be03821dec11511c50c26347870681c30c241588cd70d860ccc070802b0d3a0ef426f8c810d4742fc147469d8d3e014c2d4807b2376231c36286770cf63b0c27385230cab162c25340e19c7619f47a590e101c2392a184c2b119ae0c248a892b51c7619f403f91bb118e1b1434c869d1dca1a8a184c1cd0396437c1588cd706120ac466b8655077a13648eb4655805607340e4869f00a645ec1c18005156614d47608e572406045c18c8eae877b1b0c2f985ef0bd217c487d8383109e0144026804f1dee3b2472f8e850caa48d41de8294a3af07243668e92a34702c43d54309861223428a8c1cb039a437c7a5ce3b1c8616a602985a89e4704dc84a4c65813e14ec6324ee58b62132a66bce0905620ccc21081cb082a073486f82db1c2a0ad44278e290db21a3c0e581cd0dfa335c4d98eb1893e009a383c5230e0d1a8e7278ec50706213c028804d1e463b543518e6a9ce739cc35d86b71da939ce79186bf1da139b6736878d1cd538c63c68e3091931b648b348c59dba1af634782bc87a7454446042b18d7a3b7c1588ee507a600a471f83330842105446284cd1ce6386426a84d31dba3b6c024852305b63ac425388c90452203c8dd8f4b1db319a437e4e73838e00e47398e9b03a202440468a74918b0ac401e86bd1dbe0ac477283d30052) (ReplayFast.packedGroup 6 0xcb420a842100720b840258e271c120aec0358e1d1c2e1ab40338e0f03922ee49288e15044e201c08a91350e9a06147e784be873f385c70c839f1c510dd63c6849480730cb400482b11c1601a470b80671c1e382470c80130836107c1e382b50072385413f8e1b07960e8c1ba8e171c32108420d8e29063e0bcc68243c780120ac470580691c2e3864025839f1c520dd619686cb099a0dd21cfc2f324661d0a1bac32d00120ac470580671c1e01a470b806b1c3a234c71786b10da90cb600482b11c1601a470b8e191c120cb41798e2905ce388c0338e0f00d6004c21084151c220dd41708e270576071c6258b65052607440dd8e0c86eb38741cf86d911a61c5435b8e2e865b382c0348e191c460cb41ba8292873f387426783031c410dd6705832d00d2385c025806b1c3a1ab4125881710620dd4713881521aa234470a869100260e7c15683f304810e7e70580691c2e012c0358e1d0d5a20b2196c0691c2e012c0358e1d0d5a092c40b883106ea389c00981c7039200e419683c7020a2a341cf8a74878f071c0e48bbb168a0e7e1028e10857b41e40ae42b180120ac470e806f1c1e38640388e1705e2106c0758421063a0af21bac2bb065d0ac600482b100da383c0758e091c3210540e3841b039204b470881eb14e6074470681bb0916386c23b8a9680730ab401c42bd81d607240968e1103d62a42158c4b101d6386400484210836385c18e807305e238240e3812d1c2229e40e881b11c1900e615a923b1c2900261998009011e00e213ac48b109d02f63338026811f1a3c01e84eb057900e600480390436050a01cc08f02b6023c84a808f0072105421092b505b600241588275044602f213ac4dd06fd088e2f985ef0bd217c472182b521f502f601e92b0811f00e420a8421256a0b6c00482b10666106c18e808f04464ae48f4827500660ad417688d110161f6c347803d0286240405e80970956141c25b8e5f007a412c43542ed9cc60bc476642759d5e0bc472b42238562023c20d8421063a00e420a92b505b60024111866d132a0ad44358eb4844700240a1c1cb039a00f4013408f8836108418e803900120ac47218e3d1c660bc40e581cd007a412c01384c712e6025c48240398072002415884210396106c0e68143063a088c71e8e330a6a0bc462889c715b6023c01342238842050c20a92b505b600e400482b10836108418e81cb039a00f482580270ce21c5495c8995138e0ad47b24143882a108495a82db0072002415883330286088c0e581cd007a009c13a82ed012a4252176c1c90d9a269c15a8e9284eb105420f84cd099e427c75e858b0b1a0ad47888e79073a0ddc4cd4223866600243428eb322bd056e210841b0dad050e25881cb082a107c0e68e3d1c7600f401381431c8e13c48f991c50d9638d4726839d0cba0ddc4ef41438d5a01740e681c9099e0eec461811523da092a05bc2190076009a01cc0b70396073475090df1c8a00241588421082a0b6c00282b500724ac205ec1cb039a25c40134039838e00e40478e7703a22d0a05bd0951d96391400482b10842072c20a841b039a0c7473082f1120a009c01d82db000a0ad455d40098562108420d81cd03920e7c05e80091de2088c78280b7063e3b2c08b82f30262398429d8ada816f0e7c0048e21017a3bc402986a90562391405b82ed0842072c20a81cd0436050c16d8005056a056c13a914d1dd639dc3ee837482b7001415a8ef10d6a086c0e585ef0be2073401383c71d6e056c2dc8e871e12167462343c7800a0ad47788053082a107c77583c7099a46dc783839706e230f21e3c2b500f61f1c86a837509bd050e158839f016e02f417686b50446108420d826d04c63c8c1914009801219e435481430a8e0ac41cf8507016e02f417683330be610840e584150bde17a42f881cd21be0b6c910865d0d8243ec77b82b5078e21bc41946c18be617bc2f485f1039a072402985330a6a3b0486c82b5022e01ec173922e8cbb197472146a98396073486f8700828719e405e81431c861344158839f0012141c19980b705da1a1420a85e922f61a6435286ad0d52392c71e8e4f0db2086c3c684950df1050e00485070842072c20a81c7039a437c16d81428cf3002428382b1016e0e7c05e82ed066610840e58415039a382470e90df05b6385491082b51c5214cc672400983960734004867921be385233cc4150842088416d80091c120ac415a8333016e0e7c05e82ed0d0a072c0e381cd0cf2383436086af24421c1c02386c9004e12744b8817907e60a2a360ce1d0396073471485331356453233cc4150842088416d8e0905620ad405e8e1d016e0e7c176841b039a07240a682231c5214cc6228ac70d82315c098422385620ccc05b839f017a0bb434286af2279002619982b1016e0e7c05e82ed0d0a17cc0e585ef0bd217c40e68223099a134472190df21f60ad400483c722523bda1e3c1cd03924b1c19791ed1cbd0026015882f10661f648dd80bb001201da111c2b1073e02dc05e82ed04460f1c721465d8a66392a1e3c1cb039a4adc02983330d0a108420a8221005e0b6c03d87c50f9244d4445870b1c9648843838e3d1fc61ab49018e3284470e7c1e382b10cba1054210822105b61c3405e81c704462d6c56289a919a604c402384a119b619e44cb8e7484471054210822105b6)) (q (ReplayFast.packedGroup 6 0x3a940a186cd010e025c4c28026828702dc73281f71dea14d403c80031d7e105420f81c9099e3c348e291f31e320e7473d837717f2277c0f5814300c23a2a0fbc0011c92010c03c84dd00ca131a03cc0011c92010c05b8e6500063afc70281c11c4e00bc026807903f23b3c0fb807b0ca6092a03cce271dea134405b8e650a6a09340018ebf005e07248bd869f0d4a1ab47868f171d9e09cc1868bc718a203b403c424d816e000c0008e490a8a108420a82dd026a016a0fcc1cb039a086c0388026821b0b7407340b7821a000472480b71dc2046c84a80691d9e02dc77080011c92046c0e481f90622044a0fccef50d5a017405b8ee10002392408d909500be389c26881c91e2e14cc1328112821b00047248043016e3b8408d805b039607340e4806b021a009c19a898c816f000c75f80011c9210840e58415039a0ca416e805b0232389c752802f016e01ac0fc802704363b3c12684cd06fe12d478b424d80a2000c75f802f03921b3403d84db23763c3446383ba83f300040218e48816f000472481cb039a3bd405b8ecf043601a40218026816f000472484210006105419482dd00b6046471384d103923a943668ebf005e017403d91bb118e13b41dd8f0c80b7071c0e6804301bd000e0e581cd21be016c0018ecf016e3bd40fc8e8b00ce018473284e11c4d07e605b8ef500b6000c76780011c92108420d817b049a3994039853504ce3b8418e81f922b9099e02081c7039a0b4409280de849b00047248041038e07341268ee102360b4406f424d80be389c0018ecf016e3bd402d81c911a63c7403f869b00063b3c05b8ef500b648e478b86b70d5a012c3e291bb022a44d4463824d097e13b41d085971e1a434c362867b1e3107e6210841b01d614d41788073063a021c68940b780de01ac73280651c4e012c02d80031d9e00047248421083602dc19882d11dc20c7417884d9189d02de7328e8b00b6000c76780011c92010405b8f0d0d42458c77682791dc20bc44718817103620c48dd832f00f60ab40168585071639ea05bce8b1cca3b3c210841b083e136c13d827f1dc20c7477683cb05e20e8c67e405b80063b3c95a804b016e389c26884d50b663bd47868e8b00d647cc7328e7b005a2ef413f871700b63bb205bd2b5099a00047248041082a107c0328ef5099e3c34140868b23e6477411f81bd0731000e05b8e2700c6000a05bc0b7039607342688ef500e2437a05bd2b5009601a4031807100da39947138ef51d1614d405b8ef50a6a07245e3810f83d63a9205bc26d1e1a1a7c8a74001800215142f985e9015e14bc86b85c91199000605b8e270056000470281c11d7e043c78684d50cfa099c767805103f201ec1c183b884cf000473280af00d20ccc1858806821f043c05b81f78d4e389a087c1c909da1a6a05bc0011cca02bc0e681c900be043c19940038396073405b40018a8a17cc2f480af0a5e000471380030a6a3bd4032803d0286137433384aa8007000471385450be617a4057852f084210540e3800303ee0cb417184ef21ad07de0328ef50392021c75286cd231a03e62678f0c8007000471385450be617a4057852f015e10840e58415038e07340a190df127628dc17180b51355000607585450be617a4057852f084210540e380750002000c00482e1026201c44198ef48007000402685450be617a4057852f00063c5c29b80f903ee15142f985e9015e14bc0e581cd21ae437c266807115663bd20fbc0af084210540e382e319062d2c05a8c4481f309a41398ebf09be3c32001c0031dda0004015809f0396071c353807904d209cc2d78ebf1e1a1f1c33e90d50452196489383671e3239ec02381f680f30c34026908709d601b477a8e8b092e14d403c87c70f8a44d490380f880070004015826f1d7e000c000802b009a3c5c26f8f0d04ce1ad403882b884df02bc000802b0a8a17cc2f4852f00063c5c3f182679dea134427a400384de013407586a70d760c347b184eb04ce3a2c77a83d30005000635385af0b5a0002353c4d109aa3bd4125c1ad1e19000604f804d1d9e092478b824b1d16084c01585af0f8e1f1489a817d1fc60bc477a8ee1000209348d3865b1e1a1ec409d8e7b0a8a17cc2f480af0a5e1a240238c4880030eac000878d1e41092e767804d0b6616bc3e291351fc63bd43538115049a0e8412546a78d421aac7868f1d09b616da2d9c4d109aa3bd48f78f0c84971f1489a81cb03923f8c77a806f0b6606aa124c2ff0d4e14dc439417d8426481c08a824b049203dc32d817d0f55218e2e585c10985131e82584c6906714d4196482f89a240ca416d12f1d7d202e1038c0c900f07340e4870d80d2045a385cc79169e08145e547079dba3c143a18eca8daf182c21c87768d83410c23e46799dbe134c76d465d98fe313c07a8bc28b73398c2678e5e8b3b089c278c5370a6a3bda275c0711595137e26a867d03f10f1e3058776873f2094431432d95062b1c05a8b148563106c2f7879c844f17cc2f785e90be2398486c85331cbd03862688ab2807300241588e0b00d2385c0338e0f065a0f1c070827f1c360e8c7048e190072389c15d841508420b8420f841b0796330a070c0091c320ac470580690072012c7138e0905760e7c0358e1d1c2e019c7078e15044e201c08a874d075603821e3c009002638641588e0b00d2) (q (ReplayFast.packedGroup 6 0x7248b48701028201ec3e387c521aa44d40c48497021a0b9c18e825b00da094407b8edf1d7a391c7318e890422061c15a809f0f6219445dc817f097d03de24b800900961c0403d87c5240e44d434f84bf0b52395c71d8e7f013e03dc0bf818512f21eaa0c4cef31db6088c45b8eb4821b00240868075051e09640258701000202dc0a0807b0f8a44d40c481b70b52043a0dbc593000106260048075051e0964036804b0e02000405b814100f61f1489a801f1dbe3af47238e631d12061c63288c10d063c3c789817da35e3c420a0d1690012004c33c814109a6050e18184d11e0105062668ef31c86135477883090eb9043e72b8fd11d81043603a812d156d02de004807500e201ac05b828f021a04c455b410d8012004c00084d70d7902de00080b709ae03f205bc075001201c420d806b08420c74037804b0262043405b810f1cc61354730410f828213547438e451d9600ac04f82f1021d05067238e891d9a0bb4015809f021f05f43e28716816f01ac03780710096043c7238e891cc63b3417680b6821f012c038806f00d6026c08792b915b6050472c8e671c6600ac25a414180fe14dc3e283bd1da1026e7308e871c8a3b2c03f802b013e0bc404d410f803e000436c86910d7219d4035806f00e2012c0878e591ca638cc350802b00f61f148dd8115118e470c3628e6b025319ec38c8e68821f01c40e4807f0f8a045487c8e9709b21b32086c00900d601c40378ec71cb63b7c71f8e831dba00ac26a91790b5e3b8c3e2811523863b9c3c68ee881fb148c86b40bd8fce3b1a03cc04100f102e63ac83d4810f1aec2c940798d220b6411e405b8a4e4612019c1cb039a02f2001c6b70e290006001800109ce3c0a001c0011e06000c00987ad00663994035805f00ce3bd47138e8b09a63c3407e868923e6477472484ad1cf63c6402d802b0ae604ec75f868306ee0622019c0b91d9e1eb4001804b002600047818421082a106c20f80eb00663a2c030806f1c4e3bd42698f0d01fa1a248f991dd1c9239ec78c802b00b63afc171839d00f20ddc0438ee1063a0bc49548ca080b747cc34480fd0842105420f805b225e08fc17080870731016e2108415083e09ec13f82e107321612019c00300260004781805b0066389c017802b1d7e392434b888e8067016c001801300023c0c2108415021e0214093812b1c920b84019882c80b7043405c8ecf0426000c02580011e0638140e08415038e17a40e4812900b6392404f8ea503d623ec53981d303a2075473d884b0f162a940448e2702861f1c3e287b102fa050417e82f910b223cc3bb41438006012c03b4129821a02e4001801300023c0c042814301fa223c0948697051d050e001804b021a02147138ea500ee1f1490080b902f603ac0398ecf00263924096809f067a05f417f8f170d72130c38a85970cc646e409d902b1cf5043607580b91d9e000c00980011e06108420a841b03920434713810f024e04ac770831d05c23a94178912f03d64aa45e8410f82f602e476780011e06071c20d841f0392016c7248ea503d629cc0e88e7b036e3bb41e583a3152904360e4810d021e2a32086c10d01723b3c1098003009600047818e05038210540e385e9039204a47528e4903d6027c03b894b16621f1c3e281d303a207543d8817d1cf6050417e82f9109621443c588e70eee2f3a086c0eb01723b3c210841b03923b8418e82f1021e2eea05cc7ad0006012c0008f0300e2018c77a8e2709a63c3407e86890d6a47cc8ee8e491cf63c64015921d04da0b4c75f40b7805616bc04f809b82fa1f12001c1431c4e02dc199810d0172026c1418eed00063c348e287631e31050e0868143212a39920a1c1cd039602e4013821b1d9e04340018f0d0842106c075891509a63bd440e8f17064e0bfc48240b9816e39240e681cb21be3afc019810d007a011c7138e7b0286141c84a8e65013e013475281d100ee02e43ed87c88287011c73d8421016e10540e681cb21be0b8c75f810d1c92071c20f81430d263c641ce837714f62af405a8ae6828707340e590df1d7e011c73d80b71c9204340008f03082a071c20f86551e320e741bb8ea503a229ea086c0b7066639240018f0d00023c0c0e581cd039204ac0918e271d4a399435486cd013e01342698ef521be3afc33e84c7008e39ec0e880770f8e1f6486a80b90452141c1bb8f1901f31a4c32a40b780023c0c21081cb082a071c0e680b70252437c0218525021902de0008f0300b7010c29291848007000478180fd00b60ccc1398ecf00023c0c8678ef500023c0c05b80031c4d02de02e833300023c0c0e581cd0d5247cc04390df0d1201e2043c285218d01e675f8415083e3bb41ca80770f8e1f1486a81150cb21c2478c8f1d0e32162c3a0405b8002431c78140038006016c199812b248d016e09380370135000e2108415038e0734140828700120b74093803701bd00060e581cd0002392405b8e65008601e40fb8ef50a6a000c092805b010e009c04d8a2f050e03e2043c05b0002392403c8003024a02dc73281f71dea14d4210841b00c63b3c0438f0d0d12237c78b832705fe2b6a043c07900c23a2c0318ecf00b6000c05b8e6503ee3bd429a84cf18fe21c41418eec80b713bc03c4003816e39940fb8ef50a6a01e40008e490086000c21081cb082a07340e482dd00b6) (ReplayFast.packedGroup 6 0x3f401480011c861b2c015807b0f8a1f2408a888b010d028628380090096013407e80290002136c721802b00f61f143e481151116021c087806900ce3b247428efd0f1a0bd477d408780963bdc3a1854f1d9201a42ce404d80520134015802d00f247cc71a4079800200a4276852a80a71be405e8674809b043401480010286021c05d8053096203f408680290002013403c80a100f61f1489a80b7044e16747e88f04816f014c03d8001038e073407d82ad016d028610d81cb039a204a03cc26d00f101360578053092e07040c4804d01d6056c033807b22f61f1c3e287c9022a44d440281290e0e12fc29985311c0e3b447468213041a1d342cc82ef05d20ea40c0818501421ec2026c189096245ec113859d009a3b2a043c0bb000200a434286d9010e14b437c408780521abc00086d90176014c34284210836021c03d87c70f8a435408a871505ce08340be9167063905f6000810d063205f415682d91d5e44cc76b86830ef63b4a0bec1c7039a02da043c6af0db219cc04340bd8db2021a05dc009000200a405e810f00ce01a435786d900a601ec3e29135022a1c54173820d1d02230405d410f8d5e1b64210841b225a479c35786d92256002205ec17d00a601ec3e29135022a03f400080290d0a06dc05e86b503a619443528e4b030e08ec08741d38be617bc2f485f122f6074c86c853509e63c120e9c5330a7613cc73041b7801201a40e4842108360c7c089807509e604da0c4c6a50d5a3b420bec00100521b2c0e486cd00a601ec3e2811501fa1a140be9213017b12c405e92b9041905f6029807b0f8a0454004806902533aa43a18e9681fb000407e84ed005103f608680fd1db604a4284414389d21af2094c4cd09a2231207ec0fd099a04a40358e5b021a07e4763805100521acc00086cb1dc643cc71f809f04920d22094c10d03f200a4359800103960734013811d1d8e106c20f830723de138c77383d51d060eac4ff411d8d0a48aa086c0130086002207ec02903923a6c27186cc81f71f1c3e290d5226a45c432886a522663b02043c4150bd204a2026c051048601ec3e28115226a1d0c3838fe31ded00a60008087005213342954029810e00a402640f784320104013404d8002072c0e381cd0d1e010c29684af01ce0ab416c8ebd005e0134766821b03f2009c779804b00d201b403d8e631d121f1c3e290d5226a44cc7e888c10d063c3c7898e7302f90136017805100f61f1c86a91330d06162c78840298052021c00084d90a5500a60438001009a00a4017802d0a5a071c0e680e705b239bc347858d095d013607b804300020134296805300f61f1c86a8001038e073407382ad05b222dc1818004809b00040e381cd1de2149c02d811d01ce397c15682d9009a3ad403d8809116d03de02180f721aa00042f981c70bde17a42f881cd0d1e14b425780e70b160ab416c88b721f63b0c029869f0dc503de3e3807e816f14b40734087810e02dc0048421083601a418f801300ea00040e48113060604da05bc00903aa02da05dced50f1a3b5a05bc0010db20024043806700d202dc07b80fd01763bcc7668e8911a6000c78940bb816e021c07b80fb016e021c07b80fd00021b64004806700d2164c00180bb1d923a148e18efa81770024043806700d2012c00980ba81fb0024033806900960b9c08280fd1de63b2407d90f681fb0024025849701fa391c766802b0d5a46aa07ec009009601d40e380fb21ee3b1c71e8e8100562adc4908a8900f60a4c3e287c9037620c4738832f0276468a07dc86f103503de4178f0109a63bc205dc001017600ac07b81431d9a3a244698f1281ef1a6426985a900f61f148dd9135118e1b1433d80f71d023a1c7f48e8e81ef1a644608ec51daa3c948b1858b1dde0e3494b40bb9c8e38dc71e8e4f09a6234a043c0b70012012c00080f7021a3bcc76d8e5f1c86027c07e85af0f8a045490390f91d9202ec07d82e705ee021c77b412986ea17bc20d841f0be21c8c3bd879a8177397c76d8e43000203f42d787c5022a43e476487c70fb200ac04f86910012007c009841f0be204a436c86bb22ce1c54128823f047a0ab405d85070df2084477e40fd89aa03f477841299cbe13c40e98ef081fb133407e410d800203dc05b80090096004c08684d30d3e06240db802b00f645ec3e387c523761f6489a88c7049604a418182268253012c0368e53118239ac34f80010d221c1436c81f722ce04a413b424b801201b40008691003e004c20f85f1013e14d429d81f71d1a1b6435d91670e2a094411f823d055a02ec28386f91d22084694d917c83ef012c46081d51e0a3c243c68f0a83ab004c0e9c303000106de34f84d3000238cc03f87c5226a45c429a81b68313134c0048013000206240158e3f1c6638f485781b7860639120c4c075001201cc269804b0be617bc2f485f100f61f1408a81891cb639643a190d91cda01ec3e281150e1206d472e418989a60024025807b0f8a44d408a841b08420c7403a8073002600047e881891dc63b1c36c80031dce1c248fd41898d3e134c8bd8535000243e40a0c3031d950436004804b0026000476f8e471cc600ac0a1807b0f8a04540868e8900da3b3435688d4821b000476f8e631c8e0024009814318ca3c3c025802b00f61f1489a88c10d463c4a07bc0b70012012c00084210836)))) (q (q (ReplayFast.packedGroup 6 0xd541ce45af81ae0b6a2d6c7a91f4d0ea631a846f075116a631a80e923ee444c10087050e8a05ec07590568b3b10b43ba45958eb21e7a2c2c85d07f1153e0b8839a84eb110c13a839486631c4c3888330862711940e481990142108c18991228a7708bc1ca4537845e0e6a29ac46d0e260c7c299c6bf057114c62368675070a1c4c193452982da0e52293c7050e8a0ae2292c46f0c6a135a28dc1b52225142610f833289eb41143f8860b010a1ddc05786e524ad13ce2f190c889e317dc82e44ef8546108a172c19705c90bf621682fd08fd13ae1ee8ff8877718a41dd44e98e4a0922272c1911ef513860e5835d20c9136e305843909b607621c2c10b0709137e3d491f6876308841ca4263814206641d8826289b7423475c44d7916a131e10080a305a112fe0368262896318d4828430188a6439414c830110b912ae10080a905a1106e39d839887ab0f7463543d3883a0c7a1ded07508fd0eee23f904303e50ee6229845517d90ece28182d0876301a489143a991ca01a48d843a390ba0e868208f8d1be10e3605780848717108c1518714871310742098396870b0424013432d84620cb21c1c161004d0dde1af872286eb0e5c1cc804504790d26533867486670d74013433188864194841835f0ce90cbe23691b0865b026414a4325a08207ca144c75705110c2623687570ea60c1e841921508450c0e22a8451180d0bd622982f485fb217c822808685f301a489f42f588a2340a177c35f08450bb633286610eb50b6613a839c85ab108c84182a30ce90b4e03688e485a3444c100806702210b3e02184ae858f15747e042bd81520aaa15cc63508de1e7a157c7130ce90a263a98674850f114483b428590ce11f2141c62903e50a0622a81f284ff1c44280427d830a09e631481f084ef08c414a4275883a0b8a139c87d104d09be115829484db04a488741d38382074a133c42f055d0506349814084cb1884835404b8d06012a12cc469249509360448324849715248d2402d805a1c5a124c44511d508fe22582d48477110c45f41b7866a06da0d6c4350359021621c8084845311049244227886e471a111c449059d08462da90ee841f1184854420d887e078a02dc38500b5014e349805283f3012489741f7888248b20f5c61f1f8d01c6038906683ab01242c241d38c6a03a48fb90510d6e1d6a0e0c461252506de236871304a6423a0d6c609254d06263048389254d061e304847d20ea4a9a0c0c4390c161fc482281d9110e3ae20bec44702e21ce41cc415b849e462a0a1c62d23290506253861d251d04a606888b4824f18940c285a30c8a1744945411d81a648fa08ac7a901d1044e3108fe6821f442c0f8410d8832103c1a182dc81fb11140f140fb813e00c415e40f7868a124205dc465041d02de88a86408143066423383ca81371074208822b05b9023e18f83230146204a043c42d0cad021630581da80f719ac0a44079808e0e0484f40758c3a0792037c6f7220d01ae28d85290be901861d984010761017e3138565113e168202dc1450e39014e0239210809b072c0e680f680970ddc114403980ce045a014c3f505150006014800100ca139403584c68057035437c40298002136403a40018052000401c806f00720004029805b00d600ac01c8001082a107c031805f00f2012c7648e5f21f20bc440b8831065e1a3c8e291470a560ab4111858d047a090413e8398809700e4015805b00be07240258e61099e0132025c0390056016c03c841b00c6108402f831d00c2012c0e4807b092e00042678ecb1d0e1a3c8a3852b042643e42c68e45102a446c73b407b8cba021482d8ad680f3106c031842100be0c740e48edb1dba396c26785350cba0214588405b811e0002026c6cd1ca900ae026802900023b7c7118ef300d600ac02d8ea30012391c031805f00c23b347318e890d5a027c0f588f48057013477980291c463b7c01c80010842106c780805300c6017c03c85b9063a0bb429a802a807313bc01c407980c6017c76690af1cc501ae0098037001100e6014800100721a3c021852d0b9212ba026c4ed00990176356805d022a1652026c0010d0a484c00086852252000434280290842106c18f804d00d601d402f92b900f6021c03c8421082a2aec554828105b5021e20a841b055a1b44042828904e901ee295800080f30214368405b824e016a03ac029000201be295803880d70004029c52b00110136210841b063e3864763804d001200dc82586c8809b3b6c771805f1cb614ec17f802b81123142014c001009a00a401586b5023900ae0008029009a13343658001021a0134029806f01fa01ac179802a80df3b24268814080570004086804d00a601ac210841b063e133407e802900ea01bc29591f30012012c03c813100ce021c40d91bb00f600ac0168e34810f1d0c38384d11d9101ee16384d10e2e3a1203cc1c902262b6c2ce82270a763bc2037c001021a050c014406b9dee13441818f0480a70134266800100521acc865404d800200a4086814300f2013407e810d000200a4342800900d6021c624810d01fa0134004806b010e012c00f800100521a1403a8e43005601ec3e2811500de01a476487431dee1b64357805280df108420d8e5f0262043c77b859d064647f2035c04b1de207e4037806b0135021e2838029014206b4004804b009a) (ReplayFast.packedGroup 6 0x369268cc5fb0bf234623a6c74d2311385637280009a771a4c8da456f8ade34ea708c2b7056a3d52707d0d7094e4414349839a9c1b17f42fc8db49c17410c3914e098bfe17ec2fc8b9a98d701246354e07888e4a6c3c54e0582f6334a547c21904360a423e1c7c3151d2ce610c8b388f8729cc0d68a9a83df18943e181ee9aeb2f7461a86e91841033e06780269a930d6c23483ca9a770d7492a4d139f763efc3b18faa969317f42ff85fb174116262fe85fb163510362c4840c94eb2abc1058a748b6f0ae423785b722250b5622182d496632d24104820b166133f6239857697832564103893292570824105892a969717f42ff85f9175d2d165a58b4496932d245e04383807e0e0a59cc21b05150c06195830090172ce44058b8c967308241058b389693081c5a448d58d1e129a167c68f059d1d4e234875311a933e60438ab899af00242fa4cd5885610a42168b6699a7189494581f099432a6c05a8a7299070d6c8e74c7f85da42aa63cc6210c7d31ae2218043008e0b622c2d0410b0901a603380690cb93196921820b041229ca62bcad906562b12628c5fd0bf63092627c54d0fd531262fe85fb1b550cce841833308450bde17b82f11f311cee33586610e75194610c821f0ca131168da92868d7b10b435e859c80eb034c03a46518ce6199c3284c438e521ba43654c41810e10b483b4c3f951e0cac5484c3d8c4a11540bac64102ea07ca603c6c103e52f461ee8bd29797114c872872317c12f0e2fe85fb0bf237725dec62508aa4a3220dc3990e321a5420d4bbb8c42167a5accca3086e34425a5cc7d086e30fa5a2cc750cae31f25a1d0a304c905e630c8222803b00740098178962b18a40c281f4962306b483a872281ef118c07b437ba4d20dea07bc43d01ed1f6e3ed886891c3185c88e8786878f10e43f89045010a0f1c05788e091eb1cb447a481b8e56206a56bc7450e0a1e5a24ac61f09292b2e0f1874095871c4c3ad450f887e143a559c147084514ee23781c7089a420c29d43c581ae059c0ef4147878a051a25dc01509752aa61c28002954f0a3414580990d912a361b8836f1edd28f6318927e828f051c1b24a3787e608bc048828a86cb1c841b2482d88b220b229cc4310c0a14e2517c1df0e5e05346a749a78c3a059c4d3431783260c5a4ffc42d07b21f444efd05f11d1271e0579092814302841859294938b0f7c6b549c1884e0dea4d5c17b115126a642e8722934f03640f04997885a1dda4c9c2e907590ece2f683b2930b0a6421787d292f310cc3bc494b88ba0fa424747e39c021f8c679406f889601ba49dc44b0845245612783ed0141229621888a4920b0f7c1fc48f5886208b443748eb8e961d9a471c72d20d9238637282de85af115c16b48df9066217a460c8df1182352246fc3df07b635d246ac3630799234e1ab837891a30cd41278465211d063e2af8fc0831711748a0400b831e002c0c548c790de42343e8481d8432086c146422d82ae207206dc22d01b60b7a462c0e9062246fa2cac4690b29230e0ab872d06f523061ee8d3a834f093c05d8321083a069a45fc8bf01750f4e0f7817b19b2056c3c683d28487090c075831c917f10740ad48a5a112217c44fc3df08f90dce21c8372862f0d840ad40a9862e02a2447c0e923ee120c001488b84b60c72443c361084521ce3fc88f310d10dce3f8904520c60dcc75c487182ae4982437c4310c0a055c0ec486b8c16055c816485990be2126228847c906710e430587f1208a20ca13ec45904f920ce042908b0eed20c60c88364905f1fc40ec482d830a18a41d78fed03e1209e343873c903b425c1bd405b80b6108a40dc60b1a9d196630584390cb2021240bc2e105ba010492c4815808200fc1ca438f888e0e3c247481387e208a2160c42905810abe38882ae86eb111c1ba878a90130c8c18f80692301201e00d801301c514a61178528900b111c39c86170f150efe22283be8fcf1eb401d8394877f05a41df88b48fc71ba46f147db8ba2168a3b9c2a5018e43f2159c2b30ee519a633786690eb51f6642488e08f9349fc3cc86310d7f1afc3ad41a78f1a069a3dbc21d04360c7a3d6c3950d2a08f23aed1930589069e18a83cc8347069c0d180268e871d0c036831c8e9b00fc020839a8e870c8c18e86bb227d1a5e23784c68977004c088438f871e07aa054c0a9097514ee30f916f0d2e1b640744173888a05cc29d4723885211fa384ca3d004d0efe34a83bf07291c1e82286568e03239c32b4695872a1a541cc46e3888a05cc1cd804103bd1b2e21b82c323261de21bac3970d220dd229bc4370cad091e0b68536848b091c12287b68d8b189c44088990a8617742d146bda0be11fa35cd05f1d711aae3ad82b88d53118410046a78e9615940c285a28cb31fe432c46a58d5e264a1c7c38f24e11a8e83a847c8d431d2c2b2810f8c52043a34fc29f066a0b7234dc61f24e20e3c3c54699833a229234bd1f71f0e03a22d7c443046616ba341c4430e6e1bcc3c246798872418a2cdc59b057113d621c84f48cbb0d6c1e5465991e61de232ad11300ce0802329c44302e6035c0ef42ff9f2a3d7417f8fa08ca31cec1cb45f386aa1f4a2f8c43920c61fe48a945b98ae217d2131c19901420f3c35f826284c33f84130879880c70c8c18e86bb00c644fa2d9c34120790cc62368330873b)) (q (ReplayFast.packedGroup 6 0x424c91f8d3d1b32363c2fe87d111e2229c7e78209181218d423791bf222603fc17289a71f0d3f3e79088b51a7a48fc6c790931b321f4447888a715ae365c6c486231e113c8e2298f229e4328347908c0915fe032c05f82e523c13f1e235810703f53c8e7648d049e432bfc0698d8315ae365c0578f21116221dc4558d889e432b5c6cb85fb0c4a02746bb82091e453c7e8218f8c95af2b5c57f4f19865623a256bcad70b8e363a56bd2791a7a184c78f862d0c9e172c2e08f051b1215146bd8d931b0613ec31384b30aca1cb43008577111a220444c853d15ae167a287c62f05ca040c0fe409d813a302457f8f19213a08346c7850f141a494c3d18d971b323c84068826d068a04a409b8d3d0a8a3efe3e890a522213c866cc8d8319863c843f546878d0e42aa7d0c45f067640f2287c50f07ea31b27b7c5d30f353d8e07f829a813b28347b7843f0c2602747b184809edf3dbc6cb4f879f0e18ea7ccc6211e113dbe21f81e30382363c6c98f6f0bf21884458863b15fe42746c48f878a92360a7b7d04508e610fc0f18d8f0bf211845068f6f1b321f4469e905d247a22d42f18d830402444c41180a31986194c1724f6f887e078c6c781c11b26159493b92711a7a0534396857a8eab1d543a886749ecb445431f4f639cc200fc1074f4b885a408c23f4ef9853e3be2799c29f1dce0ce477cc31d21023be416d4f258c5a1e94231879a9e471904790c5491b113c7e50687a10f4a18b46cc8d770c061cbc3e883df11da23c4479889110ce3c7c604846f2226195494981911b2641b40a681571712424477d8afe9e3f180c216876d038a11549598e87040a0ca45c48aff1e3231b404985c10c9a364c09b856501a621546c484fb1b053c7682086449e3318ac6c44f178f423c5622387869e2718b4308879b0ba61e72788c72b07be394a6a7c60502ae353a3ffc8910ffd1ac635887210ce900fe051803f05353c3e1008f0d881e0792785c1f90735174e35b85d29e1317e431f40fb8cf203ec0424f078aca18842d04f058c1e154c3274f03832606740674f0180860b3c25786930f15354e36d80a70a092f5e2b28bc18c062f02445c03d095120566b68cb70dd23562342c6850df5200e612843717ad1fb693687ed1aa51fee17082dd0146200a034c465053e0d6c3fd84e1039a390c40a802700d2222a77ec41d08260e52067c0c3019d3bee06590b49df31a44464404d809a00226dfcb311b7d1d4e3a982ae9b8b15342a48dc49def05a48744ef587be3b12779c8671de310ac4244eefa35249c2776c10725293bae44888789dd31d141324ee7853e0ce41914ee5885a1cfa771c62d0f2d0bde07582f69dc318d476e4edb88ba3b6a1f1c3e321cd0bfe21e908485ef0bdc17f4edf81a20b6a76ec7a322193b6e1f188189db30fd41144ed78e5639523ccc4630f3122164428e1c9dab10fc36e4ed3857e0ad47fe448d88be1232768c3eb1f0539c60838e709d9f0d1c1fa8eca83af053405781d69d9b10d415d81da9d9710fc2454ec9820e46fa763c5ff0856398a762d11508f93b0e2a486409d8318ec367c6cf11613afe1f1848e9d7b118c2114ea580ea22b47524eb78c0a238a6a7c86f1ed615ea142c3df0e5610b44348d4f11e610041424eb58e7a1cac7d14eb3856a0772758c7a309253abe3d191249d53417c95941e78c3a034c0f34ea58dfa45ba751c44d03cd3a5e38a82b89d231d6c747c46f25253a3604981be9d1718749374e89888e0e62416c35707b61d2c4164e87885a414a742c43320e61f42741c09b04753a062a487ea9cff22c482287d09cfb15543644e7b866e426273cc35710d538861f88e208cb30ad432c4e7788d64a4a73ac5e30901069e23481a69ce71ca47e24e7188d60802737c35b088643a2719ce33035939b610a82170fa5216e19f885a9cd70d0c11582de9cd31ca472a44db8e4a053426d4d6f8cc23b626a0c739103d1a063408e68966315342a58dd68e172cc43854d35887241dc36b4aa19a6a35bc1ed8d40950f31945508b0b040a2a1a734c2b72265399e59786e91631399621f81de9cc71154312911890930f744244e618c5e1184889438b888641941c546ad8d5a45b272fc4ff0e290ef681a820b0779397603883ca9cb733ac3748dda9cb32c4c2a68b189caf11043c242d9888608ac16c4e558c1618ec8528eb8903f0d6c1f3881e9ca723742ce4e518e52181c2b28621222233f44584e4f88d618d48df911303220e12726c3d908f5392e94c8a7c9c9317fc54445018dda1402723c6f10e6a1e2a722c427113d2f063e8872f22b11a9e31486a6962b10ac5e044e588b22c5218bc3ed062d091e1f9824684ff058c272404b854e09fa01ac0350095390e21080010dca10541704e3f886e4182047c7b7011d38f62248f1e824f1d2c0934189886a062205ec66b01791a8e21586a29c7710dc3ba4e1d886a076a5e0c4351c3924ae4958bc09c6f006c00980e68b0b161432246a38d46076a2b7c1610add38d626c85cc9c6742344114e318fe20214057844305c210740c04e2f8302021420e903e8a5b115489b42cf8a5a0b3a635cc6b0951132633084c89c5710d40ec4e29888e1e2a010c021002e038a713c35f2305386610c8e189c47187c3c54e21887645da70ec43919a1061e21a81869c3710ac0ed4e19843a0b7270bc5fb0bf2) (q (ReplayFast.packedGroup 6 0x1e462488a268b0b19b4333821b0432024c2e58900874b086c7ca846d08d21e443d08951137a3e944e583a507561612496c3d710b112d630486a280bb103c491805d08de270424889230cce19cc4a186110f0e0c6c42c83f30b8e1d0218dc97f125a08144a4405d8ce219b410d801f04323e6c7c98fa7131a024c1478f3100a200bc03b84b50f8a3f2c02e8fb9219e04d418d87148d371a6c56544918f461242342d067001112464b88441124619c4333821d043e27042318423092217a42f78ead068a0d1c92e86fd129224b4782868493ab19c4336903e9383248c33886671d4926be1ec83571381268e23689d0933f25947c68a489337117c19b9066877b10ac1de4995843e11442298a09122a272a088c1af022125d64fd8457137d25c60e4905491f323e448e82091221254e0708a26929b10ac30481d892630384535492b8172276232ec9a3137e2444495833906dd02e607089eb13ea251449890630bfe10ac4c588f111e6229c4338c791092279c4ea80b9130e254a070c5c101c1132e22a894884f30f7c1ee89d481c32514070820512d219b433987cf0eb63a4c49140e194de25142658279085611c4530892301c225a422a86290a1e1ae40bd818520c6197450644cb84f2132c22a845112d21f3c50644cb8856310435c8a570e4a418c0b88f4684f30f5c1ee83df099609e4156898d08e219b4333821b04322a9c1a78093151e172c3644279899619b4333821b043225c4553832912ea26544d7899b133e114c8728d490f9e21740bd894d208209e24bacea913e125c64ba89711d53110c75444cb9246263433686670436086419e8aa681c311bc338866d003e19cc27f8e931cbe477c8df84cb0cb21d6c1e08f9d1f523ebc08d8123023e3d147d580e11e4d3d1e10f8219242d385670a8e189d670f947f44ea9843e08641cb84db0729194610f82190ca13a8e30187291ca53a4e338866d09fe3a5a32ec21b043e08641f3865d081e19461ca81710ca12ce62fe820914b710b41ef8ea910d1290610485fd1316278e8528c789377188c88b49319262082c4f5495788a2114c4ab836f1379262e2fe859c90e30cac23c46b98d7211f2350c1c910e106a60c286a08173119c10d821f035202e24c4c6250bfe11f4351885d10ca02bc82088a703e6190407585450261255e22a845112ad261e31289798bfa18fa1b7c21b043a11ac1b749078f4207aa480c6c9051d23f62fe86bc90e311bc841482788de408a01ac0351ee1207630f8ea28cb327444d9832b144d00262318008893b081c4374029890e26ca004c029088200241f8848a8233081c44240098052408c00c8023003e087410f84410846002407385e900021b943c5866d0cce19cc3a08119093a413a08cc029043a087c22084231366000437281f70392408c10d82190cb20464147892d12921a16103898a8233000422085e90dca47143c54029823206f401446599d260adc74d411993660464245448794de1ba452041198052046421d843f131a19cc40e88270cda199c00c82190046418c3648487012e037a243c487057e0aec7e944879e9a0adc7a8402980522632178ca5b0e56278a08cc0012106109421d843f05e204642438b390d0a2ce44b8898f0ce2199c32c892c8233046421f843b084a27c4014892d20c6124c1f5802907ae263c4bd860b06ae1de447388ed108220e4438898711fa252410386c1131616ec4c448fd8ce6074a1b7c10706390bc60009083087610fc21281bd0032008c17880df11ee23f449386d711e21f043058901120e19c433386730432207437d882712f2416c1b749799fb23fdc15a8f5285e30bc404986858ce2199c3398975131e1cf439586fb201d0bc6338866705e22074496898f12e2196636b88f10f821bec4c7860b12ea199c33982190e561cf41b7d0011fd60dbc75942f18cda199c8af4119887e10ec3338673043225e408c892d12ea263c4b8873d0e56196208cc43f08760fd4338821b003208743398219004620747a388270d0a037c08c8f9f1f5a3e3c7cb8fc5063a3d7c1b882f1137519667d186591f2125e64bc802912e125e6014843f087610944968975131e182c7fe87f911e61cac4bc4ffd931e182c33886670432076c37d8ffc8053086c10c80289e8f19c4342867304323d1c7d68f8f1ffa209c4cd83711f89419e10e821f087a386470a8422a0c727c43958a6ea0c327ac3958a6aa0b7249c3958906a0af1bdc2258e18a0ab11842209082928724ac8ce8942a05b1ba481741118c5e007c011911f222611ac08847978ce219b43cd902d0f2d0f1e1ec83c6a0a719c433387f708921be470c504b8436087c85e503f9d921c54074485981262ce21e3c3c710b140ce2288453137940b62368714a057244410288f6a047071c22690829ffb3e2c7c782b51f3d3e2e15f82bb1f15296e4fa872d14b5278e39489e29ff30a2487a4ef988ca0a7c19181c70892108c1b083631df2031406b80269fdb2c4c2a58b1e9fd3093c8734fe39cce2b327f0c5fd176d3f46453884691930c8c464831c9f9f2a742a48a9a9f0f152458f47b786461edc1c246c1830a0f6c3a5845920a9143e36081f08037006c009850e9e430d6c1f3839895af1db430188528bbb14342ee85788a0318bc78242a7854e140204ecaff15ae365c6c486231e4202746bb8a0d116a) (ReplayFast.packedGroup 6 0x4a4c1c58371143e24ac39e875b0e961cac8034349803e288c488865d10b2115c1f689fa85ef007c1798471128a038417b89430416265217bc01f05e6038423882ad005616b208fc11f237d04ae22387408053111403a401f9246007c1a3898c803f248c338866d0cce19cc00f812b069200a47ac844d05ed00a65138923128a10ac24386670ce619b4338812b069200a400f8a4d144e248c19489d108a611fc42e90411f1a25a43d089d4825700a45268a27065204ac35089d108a60e92350c923090f0cf44c643a5928a17fc21589ba8257007c81189a312462934014801f204611343508969089e187c51383291f1a410442e8723044626ca014c01f144e00a453383a50412408c2378968805304ac00fc98d003e19c43368923067a1c5451380e9237e478408d87a901c206c4848401f92460cf44e886670ce20d0c37d8a6f149a289c194866d003e19cc0118969022e03d418d8209040a00a41a4894524f21cf48318f6886373c7c8724029805225a41028487128a047433380190b9612b2095c62d124619b433987a124e6279c4e08797025612442e0875b06360fb454749e792461aae338866d0ce647847648e8f03321c5435549c1889a27024e9c0930635121e4d98a67090e25a41048207144e42744a247b5886e208c37487b4938723b4479883910ce46b205cc43f038e02e2328c4450ca126f61ef8e868edf17f47a5428d8c361e2a01dc29300760a323a7c76f0e9d237609d80550f551ece02a809f0f65186673a91128acf029c28c91028a3f18640e385670bea49c4849851f0b1e1ae2385c5fd0e56237443446b9889a388a2b5c1fd03f6178c78644b582760e9c0c643638686404218ec1cb21c6390a060cec90181097e31186211915030619c829f017612d45e6845504be119419c92a1053e0c7412d83630182390c21184251df23b9c4de8887017615ac6308c8f07be18ac287817b079e1e347d9456b98be115439583df0d722d4225ac46506724a8414f831d04b60d8c0608e43084610f405d8c7a84bf119419c92a1053e0c7412d83630182390c211843d1df202ec12f84ff1385097e19c829f017646fc38540c188ca0ce4950829f063a096c1b190e30396108c21e80cd018203540578ef91dce26f444380bb04be12d45e681a3224512d663d856b190e31845a9845507be12d22b5c25b16a2317c4638c9302c615ac0c9915484bf119419c92a1053e0c7412d836321c6072c211843d019a030477c80bb04be270e5e68c7b040a2d4212fc1a304bd0d8e232841106c20d8c8718f32910f119414f831d04b6112c4e190e30396221a4e1c44b08ca0a7c72190ed1e6526f62218068933710ac88b498f8c7e1c1e38388b093070f7c37e497f9da63d3a4bdc1291c7925ce1799052835311640d449719b8a36fa4b6c1571d6d0cb6363832c8d63087c35843e388ba0f8a4a9c4471a81254630d8e46929302745c4451f8a3e354a2d4c4570b510916109824492631db471f47c988da1f22497c8d518d524b61048c3c924f08245de432d87e60cb2093c209024d16de31a85b68a530fcc29440bd8ce602f248ec63122020a9c3aa49018c621d543cd48f78c6221ce22084630fab1e8c7b78edc8f2b08345a84791a3be3d8c8df47098bfa327a37ecec50c7d132e3d08f12878f112c37b87d486e30ca48298371123a244410588f686e30ca4829895285d324bc4df820b01c2272a015c02b1366087410c832905d2248c34d8371144d0bce2258e1505e50dc619483a5128a038410282f3039225a2184c8f9205603844ac42f3843a087c02e893a805726cc01582e9887a0ca413cce190dca000405cc21d043e3af2015c0b91366087410c83290056386416f9039084a112c22480af125609e41848a2a84f324ac0578329128a038413c845305e6035437e83d705d221644c742e9838602bc10d82190eda02143f787f911e63ae41b5837110a20ba47c442f3928a249c30583df0d4509e64a2827913a500ae4d98329144e0f1c179802a878f0ca43728001043a087c49d802b92460ca410c821d0d3600ac4a2844312560f1c5374309926609e63058873010902e605c89b31336289a05cc9b30652248c05c8219043a1a6c4a240b98652248c1b780b904f20c241eb83ed09961c22184c21d0436119418f8667043e2164825898f0f1a112c756830884f309e41ee89570856086410e869b0e12024c3c89057126226244b647918ce2199c10e82190f2202bc16f82db08961be23c8c9570b0a1bf2384c21d0432263c225905705b624044c146fd8032007c01280230d4612d42ff870884f3255c10e8219142225ec225905710b20fcc16d8a0104f2240205cc32904320874491869b0ee200ac22180b9078f0f1c4c68a0d07da19b4333821b04322a9c4c643c788560f1a328c3f30ca11a6e2248ede892319b43338e7c805719c4333821d04320b6c0158e1885ef184449186710cce0bda1d2ca670416251217bc7a10c5a1e2478286fc80bb0bcc02e840f0922248c338866708de1e844a188ad00ea1bf417b885913190bde30f878b0cce19cc34d42f388de1e4402e844f081e1244491821b043a007c10c802308da1e5408b82f305ee0e944b9892d0cb10bce227840f0922248c10d821d04323d747b08f5b0cb22634179892da0ae22b416d892d125e270c480c0af0969)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c309860f0ef218444708791149e189c2a38a451e4a1db43a281ec8f23170451d8547148d1de60e189390a8e1de203bc0771452171c3c847bf8936125c24c86270a7a1efc2cf41ed8936125c0f647919e363c943a29253127e1e4423181c324d6279452e876d0b82294c24d84970e061cac48689610c5207b2486c5cb0c5a125c1bf87cf140a146c1ed900a920f1804480c50d1dd615e232ec49b0cb923e624880f90f0523de1068a3891c301dc5144779838624f2338c49b092e1de203bc67100ee290a451c6890b6f1a94364437fa37e0dfc2db4887933a03f44d646718ce2154c4924671a4e619c206fc0ff01be3a2a43fc627146121ce007800d000e057486d869c904f1ce445e47fb830a09f488485a08ff3126c3e885318e5e452a0f6c531219901de33892730a8a1fec4a386090b82298c413849b092e12644398a0f00ee050c4da8745016a143443a887f11321fe42d2859f1c3605ec0f691e112d521ce2e587fb128e170453185070b8e29642c1896b10b308140d448278f4219c62e386708ff7171c309850724f219c4492844d120e1e847ac91748fab129c46a86930f051b6692d85788b6b142c77585768b071e8493980e923ee1adc2ad8e5f0db203a436f866f08de47848fb862f03921844951878320de16d42c185708f6f11b417246718ce229c23d3c72d1a9d19c63388a588f2f0d6c1f382588f23182c3028a5c8ef314c444d85a08eab452c3bc475390461ba4477887b0a251cf623985788e031ca48a5448f8f4e11042308e61036a123a004c33900111aae50d882112691a8621692b28d371ca435e468590ae1c0233aca5902d6251a339c607148519c624d866d8e52180c333d14b010d194630186508cbb1ca430185768cb311a41724651893612643b6872909f313e445145d3887645aa2d6c6230df9080e10c82028b0b0d6c74445318932126c4294287885a0a1c2ce4523856e473405644cb9c2225fa24ac15f056d0e1e30884910f121e0c20784470d26461c1c344918a462352243c77106ce1cac3818fb0889f066494a81bf01fe040c073438588c6110430d8384874b11b419c908e871722b493a8d6f22dd00260048886863b002418e438580121f521c1c00910e50dc600488f686df0024480434980122472184c0090f2100fe004803e8037002400d42f780123fe2179c0091e050bc6004875485d300242e942e58012132a034c00900d10b5600487fa856f002477d40cf8012033a15ac0090ea50a6e004829a855f0024727428f8012381a144c009155109e600488e084db00241c1421f801212520d1c0090345087600482e484370024157421980120e120b2c00905110446004853081cf002485b40e180124a6a06fc00902c902e600490e280ef0024878405d801209b2028c009239100d6004911c804f002433a40238012009a00fc1df03c2103c00cc5e32225002600f821d0432002405c801912461a6c1b78659004500962fe86230a963b02011c0250c6e008c00480b90f52199c0118673131a002449186510e7a024c00f821b04323f547f88f35201200bc028807705e21f1c0b590d500690096533898d001200643178613003e19b4333821b0432161455381110902103c28d40238032209c0044019931a002401180b9003e00643d485851245008e4e080232172199c05c801f0ce219b410d82190df600942e388f901261b5414740238cce19cc328873d003e19c410c82f112e61bec8178fef00464022015c551026d009600f82191f923e9c7c98023856e00aa00cc01f00ba408a004c01f04f2263401280090032248c00f821b0432024c1478491026d006600f80e105e6006401180e701be154c9394009804a26340048933043e263410c8a2b08720ad405780850ff223cc83d8eb90cae24ac3928a1907e6153a15ac01f056a0fcc16a42b59456007c33386730432276439e872b1f463e447a482b5005500964f3821f131a0094499895905d20f5c1f683f313f627641ab882d11ea287c2df8a1885d3007c16ac859122100964f3821f004a263400f866d0cce086c10c8aa7128a0f5c16a89650856007c10d821d08fa2174820899f1492272c31581f301d63f7a16ac3d7124610ac23e8865114e17fc35180af003e024c09b89890a8a1904311895c8013007c17980090b0a244210fc21f05aa0ba448842d5843e263400f821b04321aac17489591286274c16a828b051e0fcc4fd83d70922276409a835701d63fcc2e08a1e85d3007c13cc009087a09e210fc025131a007c2388923043e2514070820b128629ac1b7885907e6182c174906107ae3a1c195802a843f248c238821f09620b564c6801f0436086416a421f803e248c238898d0436086410f894313a60a3c2489272843f248c31a846f003e0dbc338866d0ce61c54748879e804b009410f898c85ab274c8de421f803e0b5410f845112ae243210fc01f00120bdc4fd8459043e256217bd03312e90b5616a801f001224441f6885885ab11542588968843f3b244914025931a0c24012830905ee007c1798a2b055a113c33686670ce6087c0158e9b05aa3ad44954309803e113c3424025931a0ab417b8349003e0bcc10d8219004a1f3c1f6830913a60a2a012c2ad05ee0d2400f82f31456113c3368667003208740128673043e27ec22b8459137e256427f87b70392) (ReplayFast.packedGroup 6 0x286c07e89da8613427447b8823110e05e452c42bf80be18940e289130ca210fc0f1891a84ff3a3c4b5427390460cac4ef41ed8bf612640f689c70a1907b624d887911223bba02fc6250bfa101200cc94700ee006448f83090032017c48b81ed24e205340b5891b138e14f202fc9290ce6017c4868621122e07b424c863b0fd622c448188770892499c28641ed8a92246202fc92902d605a4339891b0ff2242200cc30900ee0064106816b104242e40f1923f0822103c06580bf003e017c3398a450bf629b202fc0af00ee126c24c805f14da28fc4b389b10eda071431486e910ae21d4289405f815e126c24c862100be07140f6876d080a215c43a890683db188451682090ff6284c0f6819d04e606fa0cec193033a0ada139c093132107b61eb83fc80bf0afc4b7401f84fe24cc10e81fa80330c240f68019003e1504264927121260534057849b0af2224c43d820f12b622ac4af401f80ee1aac52a8601147d006603b80190bee173c2eb8bc320ba13e453640198032059c0af805f003e25ba02fc01902be059c0a6849b00be15e44468899057e05a403b8273124627b2139c16902be059c0a684971e0e05ec4958227926615aa02fc961003f24cc8df401980ee126c24b801914aa29744b08a390c420afc0ef801f089205ec4d685a12146208a00cc07700be29b451f8967044e032c05f827300322892113c077093622d40ef89ed08921cbc4d885772292089a139c077093202bc06580bf01a208744d88fc70dd2273428982732505017e1be896f148a017c06580bf1105017e24b849903c2077c00f85e3081e05ec10080eb14a2152402f437d8c42126c24b82bf116a077c224837d113616840bd801f124625521bec49b08e641142bb872f13ba208c4ce42bf815e032c05f80d1110612644a7875312b5006610e801883db0c2424d8497038a18a40f6865d0d5618f43ff867500a6291415f8e65015e0df42d0889b10ee22ac528437d9cca05ec0c28a131daa0fac09281be857f126c24c814d02d215e436c89f71126225c1ff840b10f620fc347872d0a7a142c15f837c8ceb0c240f68a5d0cea49c23ffc1ed0ffe297445689ac8fff197435581ed00a6126c4dc805d068a034476a812d1cca284c075814d09ca1ffc2bc463d8612197435581ed0c52071424b863d11c2112406888ad03be2974516814d02ce082448e86d891c3014c4dc46ab8bf217ec51c463d861219740f6862911c2223445786ab148a28b4104868f0c791aae24d9271029a15e435582090c7d238632e81ed0c52071424d849910ae249447080531489249624b9093145a082474f8e39119a136474a88d5057e3a9a470c497019623849388a2d0412247674f84d909512386057814d00a61a3c29e8a5c8d1f1524528465d83da01dc0298a6c83db18a40e28077093612643b6865d20ba22d409485f7015e215c0f6867110ea239c3a2817b030a2384483840513621a3c51f4907893226943478a14880b1db420248e19db6280c41189a08cbb1dc43b68629038a126c24c84f91786241c42b8671111a239c0c2865d13ca10cc5028ed5068a396c3bb44f980ee295427c89ec861301dc30e88e1023a4274069905d03ca424c74589a70822103c0af84af0612259c536891d14aa27b40e284f886130534492892b061112be0f2840f126607ec7878197095e0872499c10301fe008a495c49b12c22f044aa4309861225ba492c621029a165c24b81c5120e297451686d904123a7c3fd84d9036206ec72e8a12920f07143b685fd080a2492470c907121a1884495820d11c224a43b685fd080a244a470c92b11f6269c470923e925724a448d923d124624223fdc49b092e1fea492ca1b09f2276a491c6030ff1247603b8627149513e63b6849b0932180c39784f8920f247448346d9893612642fc86d8923b0834938814d121a126c24b8a590bf215e4446889917761d2c487891187d608a2486c077123d241e2d28a291042241c39e8a58920f0824849929f11f623860638883843a478239ec621093617e4784873d07fa22c43af8cfc90ff040c9484405893612640e28209243d0ff624d84990c7e101445783ff07fa215a3dfc5fd13c621a2202c49b09321bf42028407243d1a3e374851281bf037c8df44c9841e25821c1c617070512be2f6852281bf040c06f4053889a187c780881d008e014c257868f0d71019603284c922890066230801922c91e462a4895e8ef30534745473d8936125c5dd90a71f31169603b8a688a8301dc4b3820fa3c2424c938803f237d01de47085c100ee083c92989408a7b126c24c8906841f238492988e10a2a1c143bc8f250e8a1efc49e8077841e150403b860509361cf429e454191c201dc2e0815724d627a229ec53d041e170447085150e0a1de44418a47092e12642a0862b01d646fc4b1453d841e17044708f1b14ca145438281c30ef201dc24d849709322b5c441853d148d083e107862900ee18140e188e10936125c78d8f250e8a167c0f6889b0eda11cc2bc926b02ae27da107c77911c21e44470820f01d601dc24b8779093239840bd805f0c0a126c79287450b4a226c239857902ae49ac4f047918a2a3c9438287450f7e257a3bcc8e10a8a1de42fb920a8ef317042e58779146615144708f1b1e4a482c51a87450c261db449b81c310fe07b23bcc54511c2)) (q (ReplayFast.packedGroup 6 0x3a3c023828681030a7c040488795e62b8454a87fb88aa3912143c5af050e189431f85af116222e482288670ff611544438e4515e1221e8ad859c8f6718dc3fb8e590a821ea43d94287952e0a1c552487995f22bcc5698a9501ea249a43acb210a922c6a439c449090105d6312817490af0cc404746df8dbe02ac28247b38f663f0242ac6251839213631183aa909746446a687291a890a1e54f8a95050e2a4a3ffcb170a922c723fdcb09161e1f4457147cb953e2a5c0438aa48b5f17f42fc8b2680f301e4297457b8e5215ea101c46b0405067e14f833520e202242d787ca81130fcc19a822b011249f20cac8b910ce391206bc19f0329031606280d68ff3109c77a86408f9b0d8449d47cb818a008a2d6c4510b591f1e20c865522fd1ec62fc85fb183d0a1e1ec872f050d15062a087b10f73081c54447b38b8615823d8ce8f15451e46394872b17f51d4e2a69110832b065401145418ea615043c8816907e215bc45a80c50046067c0df8089156d1e463a98ab10ea608345928b2f15de1fdc3c887ab9f0e2c623c8c7d111e2229c7478aa30c4a44423b0d17f08451d7e311854922211d4e7478b0d0e9f0824551473d8c4615247df47218a922c1a38bc4491ded13e63dc84f88db33bf446b839a8d9f08ac83882df0ef60e22183c25d060d1afe2fc85fb1bb1035e06b80228d57093c6a4468f8de61bbc013467586ae0f6c47a46738ffa410442e8671885a0dcc95943c387861c8435f46198322057c30c465f8862076a32ec3c5055d196e34992888ca32ce46ab463d8c4637b2257c453095d0f1622483c48baf269c15745a587ea0d0476544998c4a12622c2c3371c41160e3f88e2e8af342847c6456d886e0eaa2b5c66b0cde3a5a2a0c16701ae3992003c00711b914f600387b281f7001c07d4245800e0912008c0070021144e00387aa89f3001c32f44d9800e1ec225ad0b1250112be2288d00893717fc5d944998c4630a21e9c24f034e03ac1e944978d9e261a0e9c46f0392110477087a303a602a48ff91f681430d6c05043ff8e5626f201fd271007e424a051c653116a028c10e43fd88ba0fa47654141a0820502184c5fd06110eae32b90a51e110e9e84488b0864b03ac1928383915e25e2184c823214a3b0a0f6c3dd0df9036622a832b1c16050203bc60b0fde239c76686d680331adc911400da4e6172c2a98582800f003400386350a7a00642d285ff149e188c1fe83dd20a2283a006c00d1451001e003896a801f3bcc45c400d800e14f4231800d01b225bc3d1800f0c620e0c4b084f9249e2552007c00d000e03644b787a30a7a00642d285ff0386126c24c89630c42487c2578076801b14f400c85a50bfe070c24d84990eda487c3108623001a0704523400d8b4a00642ff849b09321db429e81c30612487a003c0070a7a00642d285ff03da1db453840078a7a00642d285ff001a001c1ff81ec801b14f400c85a50bfe101c0f64007800e1694312853d003217fc24b81ed0c7e334c45887f103b23a7c2d884d90a7a165c75583a71d3a125c74f800f001a06f470984b5031a0eac8e58e98896b46843e5802c874f003432d83a7096a1f343a740078b4a189429e80190bfe126c00381ed0c7e0ffc45888b90fe211cc43381d9029a15042b585131442294c1fe88490aee0f5c50387250b0915ae29e80190b4a17fc0f683ff0c4a18fc45887f103b205342038cd302f622e44338473115e226424d84970ff62eec3a2856b143628141fe889f08d20f5c40c89e48ad714f400c85a50bfe126c39e84f90aee27f44ed8725088e3c822a0c5a5000e14f400c85ff03da1e8c03bc077092e38d477f400794c612bc2b985a50c4a14f400c85ff0936125c3fd8c7903da22bc45888b9080e0ffc44c87f110ce2eec0ec800713fa11f444f875f13ae25f44398739121e024c7164007895e1694312853d003217fc0f6840707fe31e445c886711621fc40ec8497093622bc44c8bbb19a6076c720857312a6001c44f8a28800f02bc3a2817b01d60ffc203853d003216942ff800f000e125c4ed815d08fa445c86d83d70ec20ca43e383d112ee1c5c484809304aa389470f90eb026112be30b858b095d14f600c85a5040e25ac2d28019041628a406cce8f14c647840bd85a50c42036453881b50451147e30b80350f05144e52989e909f3006424d87a68993185c3c3878308221bc4376816505ee460c10d44af88824912205c42b040a0614314850e86ef15b41bb4141840a3e3206cc0190c161db40e1867080a7109c4244047889a011c0a080531039031e06380d900450ba63c682e8880b02bc91f437d8e560a1a184c6250c46257a00fc1e3247e104420780cb017e007a167ce8b01a618744d3815f095d0afe1ec828680bf11244264047808e212c84f86b880a70b3c35c40198b4a014c2fc8a59057e251c029801900be0c24318851e861317e42fd8a4514ba047449440538032251c02f805314e107b624d8499038a189490f4053857e251c30f8371057e251c1848053041207b474788fa83db113493a820f12b6078c4b0879103d9014e4a3844d03c6244c93a8052861328a41849277128d0c2618483fd0c4618944af820f128d0c261ef89f2857f0064531405f80be298a13fc6231d01017e2d285fd0eda126c24c827f038a189402f885511e20afc32888690612) (q (ReplayFast.packedGroup 6 0x1dec13a402d83061f1401648df87ba102a3d3d2b308fa114c5f642178aca1e9a008c01102b9085610a821710a115ee2b2857a8d0b159434246d98466008a2d4c8e910ba20a442085a88b570ca409b45778aca15da286c85d10f10e3e30084fb0a8e1432001c79d0f36122435b80030eb616ac95142e5888e0b920d3c455038a0d5c49841458f460e3a01fd27121260cf40d38105007e0adc0a2815a8d9f237c35044db9cd6136c37283d71a69136e1159071061e136c77e41d78d9e075c36c49c18672420205dc33d017526fe3048e1a8f9b0a7c23287cc937b1c0c73940fb827603ea4ddc443067220cc034885f07ae1a824dcc1c7089202024cfc45112790aae3a5870a81c70aac8fa899e814b029407149b58bfa265a4d9c5fd1bc926c631d90a720d5043e22c874b021d26b682188718852114c438438f88c60e3c1c54937926e2e3a4d2c8250589268e4848bde8237046c84943e588960f9235dc6e520050f961ad84ef07c90f8e00187150d760f8a255c63508de12aa43ec5491bd9123641188f1114e21f21dbc46306760f4c246438b887e118c0e387a322de49c484987af04520e2c2c982cd0f32108c1db92269343434c15c499f8cd20ae2112c54904490f961ad846907ca08ec070875704ae439a0d1c1a323c126761528976932b1074209839893234114216898b0eee1bf439286e507ae3a0c7188b46931b2b040d68a7e835f11840688223068a39942f18ecb035e444a1fec34707f92626115830f03ae0e6a3a1c1070e863f1a03bc85d00ee1c8a42ac62310a9261e2148427195d2606458895887df0fbc246497f97be1ba461c497d9fc63ef24bbc46522d51be622480d10672420437c8449053e034417149758a9230aa3e2c5130f8925ce080896f820a008a42bcc151de230223d9c44b08da0ce414f84e10f6617a40008e430dca033481c878b011e08d4399821a8f6711b419c829f0f66495c81c80cd046a215a4b5c429166525a613f8bf890fb17ec31f45118bf6229c43e851092cf15245d349658c3e0dc24b1c6230ad9258659788231599257e61c882317bd19de21c867692bb0d1c81e42a38aae3f0211bc0b90d1e0b8416f82a322fe08dc013495b951206b456649598c46256207bc7a301ed04ce1948132818b45fc06240d9840a0362205c459081525662fd8ec2902315244084957888644ea38bc3f30e2d174e22e85d289bb011c594406589ba01924aac4651d65253e10589888b5311bc2d4493187be24c2287c4550a1d251e1048e6280d3110c034421f889a087a4a2c45308aa2f9a4a1c45308aa2fba4a0c4511e4524fe2fe842d0df924f62ff842b0df924e607a8e40926f06b466449359b5215246d6492f8bf624ae2fc8dda925317fc2fd8b6c924b188c5f4491988a62462491c8671211247e3118c2a8fcb35e44118cba80231f94008491d9f1a36b248dc6230c4a303a112c45b044902de05b847c92330cac374876e922f110c2c1491387ae243e1948582921b3bc4682490988a60cac39149038852212247dc3d906ae28ba43cc4291e3121b61ee8273885a09ca40ec087214a1d7a120c0b920e101163908b048083090402280411039160e8228582808f011c55b483f887218941d5482b81d605ec0f7476188ba3afa2c1c9810b050d961b287608ec73ddc7ba87631ee51ad635a868e9023188c41547818f021bbc1c946ad88363b6a2cac41d029645fa1a0c6310b29011e023843d06821ab489846f59dfa41c236cc22b0db11b5e8e586d68983130403946d78d921ace35982928d930a4c364828a85970b2c14546ad87ea011a348c6d70eee19de2198b7e866f0cdc14f843d1e8239ea319cc390dae2cfa2a0d041115e3f9a1c4c1cb10210c3e115838920e10b8e170869105b5031601180c501590a1e41f88b8808f011c586422581ea05d2064c6330336080a023c879008e28f42a0804710f20a1c7568903031e0cc414f8443055a19dc11a86f505ba23dc17180c91f26133475683670b2e0c3c18683331f3613047dc86ad10da435411248f7888641a243cc047050e18dc3d488f70c6e0a1c02387a90a8215743d58ea10f66201447d47b38c621bbc379833105e24402023c541008e39241438e8f0f6618fc45c88670f2e21e4483cef11511063e31b8fed031d240e14385bf11f7170c2538693125d23de45e87370e66221a47ac61b051d14fe31184fb0a9214fa470cf09164923763f888b11e11225e2fc886f0fe222c431f872d0bb2353a443c21b06910a1e2e180470a8239241438b0315c629fc583854b0c46190445887f110de16fc58442879fda0a1a3ebc5130fad0a1e0238e490a820a1c31284550c8222e44338e451c92189432088b910ce24b4075845503d229ec57488971d8e03d4443832915a20a7c05d8aaa850f011c724854111ba238414387b30c8222c43f8886f0b7e2a7a143c8e10a82011c46e85bf008e150432188b111721fc4433886f25320a1a470c541008e237454986431172219c778929915c123767248a7b14e62a0c21383df0c461bf42288e4a91af410c72248ab8bfe17e45d6489f8bfa17fc5cb489b8bfe17e45c846c98d161b2244bce451de229ea449cfb51f76134c01e8f2a850f2c245428ef115f5011e2df8287119e18dc3d485c3008d1ece312862315390a1e14392770b861eca143c5c30a82) (ReplayFast.packedGroup 6 0x1bc4398821b05ed0d263388de319e634bc2be83751b2e0d2461b83dd08a610a474788bb23c205ec8df80eb08de07246cb8d2f0afa114c67988291082463c38282b90e8a19a41d788a9057a0d543b28d6a86930f7493a8bb5040a0d244384141828221721bac375096230da1baccf31a5e15f422986711bc649d45da8205135219c46f19275176a08141d08d2e869308141d141658c360f9c1ad81651c520dd4355895482cb111c236873702c90ba64b6904906d10a9e82386a50da90a4e027869c851b012c264851f0e6a1c4c17b428b8a5e128c281802284f309e437686f1110e0bc4399837684f3186c714804b11ea1cdc389834884bb0fcc0df41658e66059410d90e7054e0974070406b87da0a2a01ac9510c361c4438982e9043609e401a856923061e4c146841f00d50a2e0ad84110126093c19e8cd905260a2c34581658c360ba415381648d9305ec74646c787be3172355c6ed0de205921cfc6f111e90b0614c8909073e0b02338c4710a0e00fa337c1e91a5614a46f5460985d21e6a020c44d0c3e478c020457d865633ca29cc6a722121392294cf1f0f4d143620b84db883a0d7c464447781fe024c3d981be889f024c1f6844e880726b47c6436f844e1282147c339053e0a3c4bd431d87ce0c720c4c3e7031100fe01f8de286630cf44e5422786720a7c26d40c581a224cc1138197018905861f98160851f11241e280d103be1fd40af897283c3059c0f04237833a06fa0b0c08902c2255a11ac3ed0686112c115835b04760e543998161046d00fe01f8dba811f112c14f82dd210211b42708235011e1c4c38883310bd20a3a1b4c431118508b621885390e5a08b2139c70d0795090629c8f6b12d900fe01f8241080609cc7648c371c02181c1b48339053e0ad44bd8bb5040a19c2139c6e504e6128461b427384e6365c700860708ee2ed41b78d2e84e7327469783ed068612c461b8e010c0e09cc46d90450b3a21a43928e831ad5136e7e38eed08d6041c0c881970e8602e43fa440388063272260c205186d100e700860708063b2461b82b506d30da45da82050d550ad604983430569100e2508c371c02181c4cb88ed11e223cc3de87c110ce100a250c7a903ad100e69784530686380430384031b2e11dc5da8205137e014c05784db1ad511de0bc8449025203446fc88fb1ad5100e69782738f5209cc5da836f840a0dba139c22302f204a48cb8df904e635aa1d2c42d0c0e40a21b4c44902521be44dc80d10cde04e40ef42b5836e0fb412792a511a21b2436382b484e71d144444241807e1f8c37f8cf304823b2461b8e010f523f2464e833d200a11dc80983ed07e6365c0d38d6a848300fc6798d2f048230dc2588d9710da3802120ccf31a5e00fc70087e3038a0a6419584530c0e1db421482731e96265c3da820511ce23bc5da8851104a0da494182411ad50cb60418022863b0d6c1df4241815e22d20ebc63508de223a0c4c0fd06b641740b484450836465a01fc03f115a2ed40c48ec9186e08140048d9708da090419641899a5e22b45da81d7186e3a3c8df91e1096237f408180ff02f6064410e8d97017206246b587b30dea32720c4c3dd011a1d2c2158189115237e4422886111d20ca409b84a10aad075e4568bb503d208140eb41898e9622248b0818881130ce414f8088801311b419c829f08960024082831d0f9a43b411b825d0e260e92128c4ef0eae03820c4c1570f0d00fe6f884031d9230dc315845508da33cc214803f176a182405a8205035a06243f787f12082217c58886a310920ca41eb89c6807f3b2461b861f212649c406580bf20ba2084057814d092a35ac6fc8083020a1cb4367803f1b2e26bc41a883b108221ec360838f1bfa374464e80d704a100fe64e83ed007d100e6978df119e6100c5da80d9186e18d474791bf23c241446fe80ff02f608746cb874b07ba13046b584470a1a114c42083af193a0d5429444c1915221144308878880733cc697829908a610a430f820f24e241744108c37029a35ac6fc81c50c021cb42018d97135e0d5c41a883d10a222542ef857c8807187c82e8d6b104237e439683df24e2053484980af19e634bc19588790806217c37284730d7240dc47192970e2a0d046fe425184a213023fac093067a04b234ec4d90d391ece0b0816d00451e1e39689ae8ddf187c82e88210d9f45bc8b981ea8d5711b470083390482296c36784431ad519c622a89bb114a35aa1b7cdf11c0218247c6904110ba1ff48228997063614b433886e506520f5c7188d6a865b1154215847d11be217c6fe87f10f6635ac43785bf1bf1075e61b84551be218246978f8d01ea1ff482087f110ba26fc4a680af029a075c64e86f51ad60f7c437832d1bf2365c1ab8ff30b7e37f2196c44b08560f7c43784791bf20ca430b8c9d0f121e1c04983ed0dde1bcc39882f722ce47a414941d7986e1154225842b08fe1e9c19483d707be32740eb8d6a84830ce414f88c107aa1384044c089048106260d687ef20823e34697846d0c5611540f8817b03e603ac3fa887b016a1aac6cb827d07ba37f40c48a3d06523274388836f0b7e37e433a838f1ad60cb46e846ab939a0f5c1ef8d6b0d5632724e6c189065232744e5c3ed117d271e64e83d31b2d1bd61a1822b07e61bd23e2cd0311be2fb23bdc44b06860fcc0eb41838736)))) (q (q (ReplayFast.packedGroup 6 0x2cba2f2c06116190fee31a846f0efa0fec15c45b9968618e22cacb97171e2d5c4b18b9089732eb42bd8bb687c70f8c37085d287f71a949074301915e22641328b2483db1f946b84183a31e2d9209ec6230a9618ea077c7f10cf20534785408b88ae17ca030c06119f6018423886371d1e12c4250820f16fe114c2ff820b0856022c31181ed1a7903161ee83008117082c6ae8d370c420f7449e405f80be088c1e2815f0bce0312030c13d01de16540c1812104c624a45b68b6908a20f7474791bf23c22dcc5b780eb02f618843a585490c7622bc45988b91102210444c86c50f7a219c29f8061075e0ed43b3876909720fec33d808b08f516560148b750307082c1318e8f030622e4433890c88ef122436f85b8830717fc31f81130c463472077c13d08de18d47478121096246fc8f0865501fe06443d980ef030602e437a8b50830747840bd85e481df03bc31a846f0caa46fc07f87b323c208740c881d70c6e11c42508e8f08a617fc105842b08ee02e4119818307ae11f443288a718f216546ef887d0c8103be8f091bf032218dc23884a11d1e03bc37b880507ca1732077ce8f024203bc8f0817b096217962cd8453174e25245b28bb10b2a0f743a5842908f6217444c8265076a2eb412fc5c9173103be8f081910c6a11bc32a80cf0c6e11c425091bf01fe1ecc2238e8f08a617fc105842b08ee1bdc37a80ef0652097c88b4477841612c474784530b2a16a449e832b07ba330a233c6211761098e233835b252a0f9c0cc826310fe11da2d4c20b0a3d166e1958b648b2b188431e4583865633da1f2c49f1265048682e88b5019602fc090413d95ba04f457743018e963a8a09ec13d24ee0c042be83e4860349dc238884f060215f61058a88860349dc22983010c462c7a1f2c0471652188493b8e49039218fc45c8867156e2a24778846f07ca2bfa292c3dd15590c06724851f222e10a453b413d8a4a04f2122c4bb231104f622981c9165e10b409e820b048a29dc0238443165211bc31a84b123c212ac2638a7d02f6108c1ee874b06aa0ebc420885d11ce11ec4da83290e1d09161058471085a18dc19584b114fa0f743d485a8827b2cbc2168e4908a604f426e84430c4215f41948582827b203c597842d1c92114c23f88fd10ca229c34d872718f22ca40cd91230f2e03ac09e85bf150904f6216845308fe217c3f8885d11fa1dbc33f876d03860ef470d80310b7e2b2457d82990dce02c41808851027a09122c7c32b222d160e1d58c79116224fc82283d707ba262c2c189910e4a207c542457d8c4210b472491168ad309fc56d452f9162243c88b4529a47a1d3445a451f8bfe266a277c3790442132614a86c30ed5113e4d38e8b00ea057c208869909dd0e3e0e4846f01d247dc8df838f23c10436305876d085e02d4086882311ce23c442887c123f10ee61ab8457130a210a1b9c72b0ece236446d8899208a1f6a181c45b1e85037e1ab842f10be037c41b88d285eb1b043ec88ea856748fc0b58236821b1ba405a875d1045037e3b6885d10be214482282b2807f0c0c6dd8d6b007e01ac700403f81be0d0c36380df0672043401f82f506523a141a191e1237e03fc10e84a31921037e0868ec9021a00fc194834b01be0f642588d9681bf0dcc69784531d0a037a1b9c06b06e632945b1845319ea0ffa17ac4b105e90dce3b684271a5e2ed422988e90532070c742885d10a237e41ab844f1b2d037e06f8df8821b00fc1948c9d067a0f7c08683b91d0a1322086c3b9084e11fc42f90450fa2043408e8df8821b109c1dc847f10be04341b98bb489df008c0808772821b109c08644c9986e37e4102811d17691306301868487ab10448cf43a3802e004c0d543a1861a166a091c123237d0e3e0548ab2807f00fc181c347193904366978529186d026e1a186fe804f1a0c1a1822b08961e243c2809b021a178c2f4873309de1e743cd86b7004d0a862f485ef0c120ac2136c877071d07760ee814d03fb06fc0fdc0950b9903be16f82e104661064150821d222607ec2f581030f661652035c1fd01de01ac03787a31b7507f603580f7007d052e1a286dc81df03bc1d183a100d61bdc06a851f237e47840c8893300d611bc747844b0dee03544e088bd03921c74277814b09464a5a0a5c7151341048610e85e50bc6444c0fe8417020624cc136814a81df0e8c1d08c3709820814215806b0896035437b89c10a0e0c0c15683d51a3e272468187c50c560f74778866f0a1e217442f90410fe207cc07785bf1a4a181470d81d902aa001c09043d5840a10ac035844b01aa1bdc4e084c91cd60f54294c5291be11326102806b0896035437b89c10991130693a8bb4874712c41d1441f86821e5c2df841e87470e8c1d084c1186e01ac0048d2f00d6002437b80d50992147e7358c9c899310ac6f889c50a51107e94b80590e290e8e5da88ad00d50e86238803e86ef06fc04987e686c3040494e416386c2058c7bd406b993a01ac6dd834724c50dd604983ed0b1e06fa1a4c78d1c4e086a0e9c1d3237d0bde1a3818a812f025c2a8813080d70d243388de300d6365c17b83dd24ea2ed4102852d10ba410413e8dfd04f216fc6b586751bf101ae1a4806b05ef3b2461b406b8ce2378c1a48df119e610a43158c9d24ea05940358bb51ad605ec10283df0a1d0a3614684c90dda) (ReplayFast.packedGroup 6 0x1b163d586b58aba25f2350ce410be717fc5db43b1804e01241d88c2307e208a42df923d167e30e42e186cd185e30ac39486230be51a6e046832c87631a6c1d8846312ba2f121d8d23d07e2118c114903b068a0ec234ed277041a309440183ab183d1a6e6118631070a48f402383b1987230ac2df862307622ccc3458bda876310dc3118355875630ba162c8e711de2144412835507620b1234bc3d7037d079e21c86251c82079c669468b88720eaa341c12909b919ee560856d161119c67788797180514be49e83d70a5d19be07a8b208c7b227c22d86251c8218fc66980f511622e3c6d78a170fe22c5407d46198bfa17fc5a0460990be41143e545f38a9639522f7c43712360eaa2f4d1170b5225aa2f3c5ff0bf22cf224dc5fd093513664b38b9e89af17f42fc8dfa872f00a412e426f8bfa17e4618425da47a3192013c04909ae009c1378209186609bc105820904ba2cfa137cc151b6e081c5ca825d888a03f403a88b50196170c254402789ae15a4024825d0bce189422d83971b6e2ec452f85ff0856009c1378dfe804f17fc22d86250a3e18fc19588b11932009c67743978ad2179c02484d704ba13641cb85e88bd741047c68ba6872f116c31285eb0bfe147c493832b01ea37cc1cb8ce48bd72edc49f83dd0f2e25222f4c5691b7a17f42f444d98bce01242b484d704ba17bc2f5418d831a1fa426c8797141517be2f98ba70bde03d45cf85fb124d17ce22d86250bfe147c493863f065603d44588c8d19ca009e3f880268bdf2e9c7c680f52082249c42e85f912122eb44138b648bd7179c024856909ae09745ca85ff0bd3116c2e945e7809230cc024856909ae09742df85e7185e2cfc2fc842b1856114c31186fd07ba1e5c60445e7809230522f2c54b18550976094825d0bca49dc6db923d1bfe33bc48c8dde8bcb189493b85e50ade05a407e88b5247a2f0c06580bf056e035c041863f037e22e41eb88670d42160c1fc45e5a4ee18942b7816901fa22d491e8bc3019602fc15b80d7010618fc0df88b107e641145a245d39c8216e607a8dac84bb30cc93b825d025216ca12ec1290c6e1ea42b78169116a032c05f82b71f4e035c041825d069516ce60a832b17bd135e0248637165216cc6329277247a135a2d9c5691652011c42785a3165216fc5868b2508b617e449380f50c4a011c88b8429158d135e3d484d68b470124551456980c233ea015c0950055158e0a682568a5f10b422185fd0a5e25e22afc35b088a05a445a84b7833a0dda0eec5ff08aa189445788b120821fc40ee44898fae12da0eec64503e640d470d815502a214f2030c04903ba01842448add081a329c56e8bef040e2dd484e8d1b04fe3482284cad90ad22aea244c06103ba01245f7862515ba1224206820d16ea329c1f885fd227210ec2fe9045030238ec20b872512ba03ba244c40d0c4a118c4ae8c530ada30ea206c345236501860ee804900c21034104820b166a03f491e8beb17ce20745f4440d97ca081c5b58ad5088a01d40948d09194609fc6854397888610b422a86250bfa18fc39f893d122622c2030c04903ba2fbc31285fd00c2273c6878b7508aa10b4137c3830756410432281f303cf03ec3f888b112f103ee02a80fb03b1018656e8bef0c4a1dc431b87a9088a05a407e81e70252018437f842d1f920eac72d41dd84de0772154ca91040e29e2137c8131a6109a621d87a308c60a842e9835b07e23ac476d8d490eae09541349219072e1ecc15480e084af0fc421d81f103e605ec07581bf06ee020c046841d21fa14220eec04903ba095c10482071a2249dc5b5425797ca2fc41058488802300c4008423587ae1bf20eec04904de2fbc69886250c6e2b7493b8d0f1a5a2dd422a85ff11be10ac08985a9127a249c6698d0511620ca41eb80eb02f6254c3f88c5503ba352404980af04aa095c09882350b9a329c2a880b51a3509be024840d04de34c226bc637008e213c1a785c30ac239647ff426f8b7e135c68c87970c4a18fc45c886724ee343c6828ef116e9009e1f980930ef60d0c4c490dd04de009c39986b489af1e5c2df86251a1e349c68284550bf20f7449e86fd16ea10a43fb8ca6881b10345f84489a4ee2cd2206cbe50f2e2f8c22883dd24ee2cd4492893c80c32f94312806084f717f477240619a1a34445ac83aa80930184024827b08de47842068d4b03ae1e8c2448d5f1ada32dc13f8d58881b09ec0248061081a352a244c345087a06d4245440d859e10345bf43e587ca46fa206c635070a47848df80ff043a05ec2588e8f1ace34f46b6874b0b72128c6b243c5996e35644118d6c854f07241e284490c32414432a86970f8e0d940ef84230572122409c427b95de012603081c908de18d413d91bf23c2195407f821d0f660a9c21d83f1207608a41a280a90846012415ec39b0b1634ea153c46f0c6a146c131846f237e0ea48f080ff043a18d404682a718f502a68df863508de0af40548483057109ee237827b0bca16cc55b427b9d1e1794594846f20760d348f0817b237e074c25883f10c6a072426b84c705a202ac2f386370b92157c7f681710c4217a42ff863b115e226413d8aff0e96168c2b185f50c2a1bfc7f18f5503a307447bc427b881a153c13d8d128bd325243a58621176e2e9c5cc85fd027a429c1da45e795122bfc3a58b250b72)) (q (ReplayFast.packedGroup 6 0x25e0b28c6d012e17320c6c5970319107655b88bf1de22bfa1f7c1dd083a0fba235c97105450fbe2928b0907de2ada20ec6251e12077420e846b11621fc40d691d31b5236dc0b281a91aed11ae45887f1035a10748e982791b51107631288dd020b2adc1f7810504f2059459481a915e50fbe3d183ee83bb028420e81dd17b602845f086f901421a2c59941dd88d6189420e81dd14ee2d7c8e98b5719aa0eaa0eec46b083a20fc675400788aa10e43b68625038a18fc4938cd311621fc48228e6d03b2076c07d87750eee07740aa809f0cfe15d40038ad7119613f427d86ea88d7107456791d319a211545b38b150c4a2d2c350873f19a61bf4075832902f60f5c1ee8c4d117e331220ec0a1083a11ac59e8b41086e213459d446b814210742358aa323a612642f742f9969618fc85282f8893310d46178657075623cc31084990c46219c338446b883a028461c441d883a2edc20e8b4b165e11ac312863f1172219c4579041124e1914075817b193e3bc41988d9888d7474c6de441d9696189421b841d0c4a18fc4589045086e1ddc3f88ecd0e7e11ac5928525a3a636ca235c4370c4a263a20ec3ab17590f0e11780228733474c1f78ab6872b189431f88b1038a1db421c83ab1cda079a1accbdb16662f8421c86f90755056e1ad89550e1a056a199c1131f322d7a189c5fd0bfe2d9a186c5bf165209f457f42b1a08a03bc39282b0860f05a4222835b07ce1f9a182cc110ada2f5217ccc2f0c722cfa158ceb91c762cca13bc1850a1d094e0fc865b073508f61ad8699039a1eca026c21b08da0134183832084730c3418286ab05620bba0e6c1cd133906ae3d6823d1889008645a923d0042201c0d540e18cf62c3a050cec9014206cc8f040c9888e18d423586a50d620382050c635014211ac31b91bf0a36032493b844503c63a3c828852918fe137a064c4b10c6e028417c84df0c6a11ac28d91bf0472032415782470e321d6c3528252819316fc064822f048e42ac34390c304ed08e631b80a105f2137c8df810b02121ecc31a846b0a3608e41cd8efd0e320c4c3ad83530a690c4e31b84df0b7e1a4c85542398c6e028417c84df04720bb411e8b290c421ea4362870918f6128c31f8c931162411467c42398c6e028417c84df01921d4411c821b02290be68df810b02121ecc31a846b0a3602840e484470dc60c4c17c839507363bf41af873704360ae420e83c30cd20d4c358829085f318d4235851b088e0c4c17c822f055d0c4e1ad831285f302843718b29088e46fc08581090f6618d4235851b05f20d4c19987250e721cdc3998533043622cc15c87bd0e8a1492199c46b039226541cc833304720d62292c7670a4a2aba371c63508d6146c13c85bf0b86383a362c6ff0c6e127e3d5855d05c73f8c81240c98ade0322082c98d1609028623583f1207602848e981c108d62ca421d83f11f4240ec15781d3237e0c4415c82ed0cd21bec08281e321561b8a082c6370d8a0fc4170810516a10b8624f8fec820b17fc3108641157222c421c90450eea1c94077408188da1384221833901aa04147218080820b110c14f833901aa02b42b182e105c6041401145ef97aa17bc608470d82f63ba237cc62317b1136e5c085d1197502b615281010a06030c0564105820a136a363cbb304fa2e2a18ac6210931018e18c831500c604d21cfc6610cc60e7a355c30d0f910d565e7835517711a0e41788b0883b11ac0e4841d07860d622e8c4350bfe0762163c7ab058d14ce7cc811317590d6620e835f04360c7a070c46b03920d64070839885f30c6429982f884a7094c82343ef88760fba2b1c339053e110c701449b84fa061482088af18f21744087440d88761d821aac43706a90f8e231843b0c361e8c150925d07c61aac3cc43b18762009c2b4804909362ca42068c33040e116c0e2843b07e2204c6778dff17621db491e8169116a377c057870c8937009c24d840d09b9126e2b48049004e0ec4619845b038a10ec24d83f1102633bc6ff82990eda38cc5d88169116a02bc363449b809215a401383b11866377c22d86250d06204c594849b19de2ec42b1863e8d07427459443b1804e15a402483b10d061be4103870f07e21b9c231895d16a11c3e37c820715120fc4114804708b6071421d8169116a02bc5978acd0eda1c3614c86c68df30fc421d8aa30df20d1489846f990262a8c1f886e708c640ec19485bf17be17ec14c8b3f016a30e46218c2e8d8f208c21b86e905891a0e1d8802708c6204c34186c712ba40ec1a286f196a2327c7198c4a8d8f011c4b0908d12b51a0e01383b11026141c1f886830dce1b1a35ac46312ba2f32337c5070dfe18dc4ba86b48763009c1d8866f040e0fc43788b190dce2e7a378c207247a2a24231895d247a1bb61038b508dc32a2c3708a848cdf009c1d885690cde0fc4373843b08c6122c1a286ed0b7e08a431286f11bca1a2c6ed46f196b62e842b68b9a8ddb0fc421d846309160d144ae82290dce16fc5a58b5108b61894720863f01ea379c45890450ac618e4673456391621fc44579041086a38740ec80af0ac51b9e2b78169116a02fc06582b701ae020c0df466f8cde2c62367c0fb03e119be01383b10d9e19bc2b446e18ada29da337c631070a16fc544866f107e2c92337c45b0cde1a82367c047247a49dc363c6ff0c6e) (q (ReplayFast.packedGroup 6 0xd9c026804906b1063e05085ff06ce01341d8862100c2116c0c7835b07ce09a40898cd3116222e40bd87f110ce38ac484814d01c210ec3564269839e0ccc4588ac924f62b3a0c7c45b0bfe044c66988b1030a4114580863915f502860e78367009a0ec402480610142063c08988b111721fc4433818d12122a5c1f187c2831f0d9c02683b10c42018422d818f109e147c586418f81420d9c026806108b617fc669817b07ce3ac4134834c81430d9c02683b1009201840508aa2831b0d9c026804917bd02862ff845b0936390407a8af880ef116c6698185157d013603b804d014203f459f804d031a063c2df80bb07ce09c42ff80fd00ee028461c82b1116210720c7c18f00ee02841788c090bfe3bc443288a7083909c60508077031e01344a985bf046a09e4604423597ba2f445e98621133d063e03b80a1031a474c60a418d80ee0284551417d9d5e2f520bbcb8b09362eca093c8e711e241043e0817682031fc40ad40ef84e236e203bc04d01fa049c4a980771fc2013409380ef01fa04044a9817d031a01de026836701fa0404077812712a605f431285730bfe18fc66a88b10fe201dc64f417d96ca0c4c31283670ae618fc1898cd5115e22c482087f10c8a313422a862502b60e0a093c0ef05e2040402680fd0c4a05f442e88651132229c31f85ff1292049c5d8417d96a23bc463640ef809a063c07e91d30c4a05f44a9889f0c7e01340c791d301fa04040be895307ce333c44f88b1208a36f471d872501de2e520bec2f1009a063c07e91d30c4a08c42ff817c84632e0424d8b9282bb07cc0f88055027605743f0851313f2061450e40778bfa1154312807702b63c720bbc1f102b741043b681c503e6085407d410186ce01340c780fd23a6189417382f102ee02ec118810102b625e4312823910ba41047f386c682b7115445888b90fe241144338723047217f44cb8ecd0319040631283130c7e22e44338235000e056a05dc33d07e60d6c12783170d3228dc0118101054a02ea118c89f0c4a05f631f88af208235dc13e8db682ef0cf41f981710e7220140be81770a9e265420b835f06ba08c410d88c906c225ba178c5bf009908e65db8ef11b3108d65b38ef11989063e55b82350c4a01340c7817304720bc418684290b7e2ca463c85fd1b3206141ee850e861b013411a8ab7031e05cc11c85bf165231e42fe849b19890bc610685bf165231e42fe8271893635e20c7c239156e0fcc11a804d02e218dc0c787a9087616fc5948271243207341ad83170d320f0a138cc790bfa17fc24d8b8a831f063c0264239915e410455b83f3046a1894026863704e208e43d4818f8b92063a138c8af20820c34026423988760eda11ac04d224a1ce43128171156e0fcc0be854f132a105c1188097115e08d482084550c8a07cc0bd834901d606fc1918271064d08d602685bf1652254c457904104fa3abc57940978c8617247f640638f56190a026c04d0472025c11a847100c6028431b87a905e22f340ee83f31f662f44481809c85e305a4745885f208a257c6114239812e01340b48445156e0fcc178823887332f845ed8bd1188108e60508063181202840318097046a11c45ef8609120505ce1f9844506b60c5c0e6869902e6008a11ac0630142025c11c91d3046908e604b806301422adc7d082358bde305a0c4ce05037d018e312804d02d218dc031823508aa0624214823920ba17dc2e68cd30dfa02540bd8696847308d404b8189009a05a42228ab7073208e20c4c23508e2018c312804d0c6e025c0b287a90c7e22bc4589041208a0624151827d19d2021c67842a3998a021c65f42358c4a01340b482a3012e08d48e98e8b126a36a43f58dbc87330fcc178c35b08362552151c3ef046b013493b839880c71894026879705461154031842924ee08e482e86e70bee08d211cc5af0852189431f88b910ce212404e40638546115423886310f2e15bc2368625009a05a42228637012e05943d4863f124e334c51e879b116222cc075817b0e221d1482287bd05e2126439284fd156e22d474586e7056e06f42e185b100e6155c11c806289fb0fcc11892868933167466283dd0ecd0a8e02681690c6e025c1cc91d31d161ea449a85c305450fbe8e98cce8733189455b8fa101c107761f3855e82cb17f42fc8cec812f49dc026c04d0142025c5ef415b96c2041624d8b54809b025c5b286250bfe18fc45c886711621fc40ee8447020a11542158927206a4acc88b80eb029a0f5c194815b06b61a6479092190d2a1ccc026415b9172219c04b8ef11985041604b81dd02b6333a04bc0a1012e2cfc08280a1012e179c0ee839918121e5c0b283ef083b31e461943ef91621fc40d68c228733028413cc45107ba24f40c3831504f2308a082c09703ba02840ad8c14812f025c0828bad0bf2063622a84290c4a18fc39f89270dfa334c45c832901d60f5c0bd886716a222fc4248948820b07740ad8097020a2e420adc7a30731041604b81dd0bf2189431f88b10fe204148e98b94812f0fbc04b8455086a17fc312863f0e7e249c37e8cd311720ca407583d702f6219c6498ef1117e363a04bc3ef03ba115421a85ff0c4a18fc39f89270dfa334c45788b111720ca4075805507ae05ec44c87f110ce387471581ad015e02cc0588151083a212431b818d012e377c6c1815b1909) (ReplayFast.packedGroup 6 0x124079820b09623a3c0adcdb71b6635dc082c35707b60ba2079cec9237e03ac5ca804916ea166c213845307be11ec43087bd10ba20a45d688890e8a0ae438281828117166c5ba407780ee17dc82e8e4900ee17dc82e85ff0bfa0d9c045804901e604140ad8eaf176d056e03b85f720ba17fc5ca41059696204c44d40f3802201dc2fb905d08e2021a045c0770bee41742ff91d3172a004403b91d31d9217dc82e80878412038203bc07701160d9c764804880ef021c45a923d24ee01dc5ef8c23015e30e441186e911e225d42884087810e004403b80e081db2cec1058c0e81c32cfc1058c148193305c1058b4081232bcc1058a7c8117021c00883670c6e022c024834f109e319412e92770dfe1ea47f190048117021c31b808b24ee48f43d486ff093d022e008863718ca29d425882af08da4a4c123808b0f52137c07487191585022e157809107e608bc123816d23c218d423687330e6e086c15c848301920844148408786ce021c0458461009240ec8e9836700924a4c8df82af23c20c440bd82b901c22ca43108acd01da10dc3b8863b116241143bb84a31ccd03b63a28621060218ea070c2e10f55022e03b86b500ee2a8a043c3f106ce021c02491d304522cba043c077102630e203bc0110412022c03b80fd1b6600441048077011607a41cb8625010e333c49a84370e0e18ea043c01100ee022c0438209161e07746bc820903d20e5c6d580fd1b6a0384353889d11661d7c6d740e1872e36ac07e8db5116a02bc6dc8daf0b861d7c366826d116101de00880770117118c21d808707e2022c4ae80e101fa05a412940e181160044231895d0dd902861038bb68117022c91e81691cca02bc0438fe308c640ec19480a1159a10dc3bb88ef104a0b0c1b3829900c23e8455b40a1810e2cba045c7b90021021e93b8011102601de103804d84122e52008c07701fa02841b3804d0092021c00886190762018463c88b910ce242460a807702e210ec1f8808b24320414070408b86ce01340248011167e028421a81c306ce0fc421d804d0762012404380110c3231e44588061053230e43b6818101163022070c367009a01240088aa2814300440c6408780ee03f404385ff00220d9c0268049167d021e03b80fd01420d9c008804d0762188402480610c7e22e4433808712123052050c36700ee254c008804d0762165c0248b33046a05f2008c07701fa00442ff85fd01c202841b3804d00c2227c189890910ba41047c68ba8802301dc07e8367009a0ec4310863f1172219c45887f100c2116c669817f115e390407980ed01ea038405080770ae6057422d836716ba2c540ad81d903b626dc008415d921218f2070c36707e210ec03b820d014205c402683b10b2e03842fe85ff02ee4864724810585ee07e2070c36707e210ec03b820d01420134030845b02e20ec43108e410c7e334c07a88af02f6061482080e103120ddc049841706b6122c09286f104ae35f2070c367009a0ec4310863f11624114030845b1c8203d421d8077041a02842b980e1103e1c940828e3b164104165678a7711fe079a070c45b19a6061458082691216079a050c0a106ce01dc07e8087100a1b944a98739088e0134030845b038a05c41d885970baa17fc1188105053224241958429058221744288221073902861b3807701fa021c4a9804d00c2116c2b983b10c42165c720863f19a603b445788b11172061482087f110ce02844848b8109b63874059815c814301dc07e8953031e2d52043ceaf00ef0d9c02683b10c42012403080a104e201dc137863f1172219c04380e1034a114c5e58909187e07741cc40e186ce013402483b10c4209c403b80e108c625741aa40e186ce013402483b10c4202841388077010e48f4337869c810f2cf4599856d168101de13882a500ee07f41b3804d00c2116c13880a10762188431f8cd3116222e40c2904510ce021c0b48e8b03ba07b448482a2810f021c4848594810f2d9c5af808716ad01de13885af06ce013403083b103fa01dc1f3835b04e20284310863f11721b840708867049224243928a41159d07f613c836704e20a94026806108b602841d886210c7e334c458817b08e618dc1b383b10b2e07f40b4814d054a12e213cc27104f20a962788b4a84f30d9c1f8804d00c2116c13880a1076218842cb86371c82334c07a86e1030a05a40c485cd01320c1c57c427181420d9c02683b10c4201240308271102649dc2f38b371666114c19585e884e302841b3804d00c2204c93b82710bf2226c5af890910ba41047c68ba284e30d9c02683b1014249dc409806108b61884720863f01ea22e4433827112122e3a138c367009a028493b806108b6390407a8b5c80ef01dc2fc849b15f501de22d862119a618fc03b81851172248c579426988b6334c0c28a7c834b0c1460b40a186ce01341d88049014206940e7862105f230e20d2c367009a0ec402480a1022622e44338061034a24244098c14834b0d9c02683b1022622e4433804900c2204c4d18bd481430d9c0d285ff009a0ec408988b10fe238ac0a686370b2e0284030845b19a605ec0fe88b910ce24242e941fd87e207f20d2c367009a018422d85ff034a39020c7c367009a0ec4030845b0bfe334c0c28e4101ea32f2050c1cf06ce01341d88621009202840c78269086a2a7c1d58aa484d3))))) (q (q (q (ReplayFast.packedGroup 6 0x74603b8bfc831b0014043416f88aa1894213873f19a61bf40bd83d902d904ce057813282db022c5a883311291024603b8d4a800b0724048816d0c6a0764002820d03a6070459491bf08de05bc16880ab0c6e15743d58381031905be002816d03822ca40ec8091041a074c31b82af0aba1eac0b7818d8dfe039403b818d1fc63d540e88fbc821324dc6d1400582da076404885c9000a18dc2ac87ab0dfe1ea417140058212012431b816d03b202442e485590c6a11bc28d80770f560d3c4278ff503aa162c2c68a8d00090426048816d03b246fc2e48635041e16fc0f087ab0212039430b86370ab2072403b81d50b02162c00285f50a0a19a436d878b082224541a984cb1895078630b863503920ae436f81e083b3024430a846f0c6a05b40e481d9076607862c085f483b307640484199833220c20ecc4a3055d0636724862114f63b045454187865222fc55b418380ee2dfa0b6c16d096202442df8d93012205b4764804923c205ec8df80eb0b7e007c1ab818307b6063422b818703a62ec46ff81c308621db493288e71102210442883ad05320bec66e881119c5061e5d88cef1b6e082c0c38dde832f47848df80ff094608720c6c09102da16fc7648d2c82db024400f8ec903060124258816d031a065c0e985c9169225c43108ec11b31065e6618621129235dc054c453015106360b68ec9096234120c1d1e1237e03fc10e84a3012105b6764804902fe024400f8ec923c205ec024816d0306333c0e98cf68307060c0e18ec923c205ec024818d031f115c1ab862107b61d2c1dc83af0bbe3aea0c6c091003e3b248f0817b009205b468781d31a61060e048801f1d9247840bd804902da2e540e98bb682db188422883d902da082c49e416d96ca0f645ba887920fa217209cc7df108d03ce10581ad1ab1031e105805281530cac2d440918272024474780f3165218841078637018e2f0c0548b270f563b0209cc0f3015201dc57540f3812247840c891bf1266059c23786350caa0adc73280f30c6e083c25040a98c6e024406384b11d1e060c054818d165247840bd91bf01d611bc1078635039201dc263816d087e39942118139028e15aa0c6c6370306024410791e1032246fc499816708de18d432a82b71cca12820b6c621009217e40c7818d032e07645908ac702da2be20cbcb1b15ee315c4ff418d8a122b7a0c1c6370122031c10780771d921c0c31b81830e5a1bfc2ae87ab1fc64082063d1e1032211bc31a86551d1e083c0e482cf0c3a175c1d980c70bea426c38f84de830701dc55e8ae915ce09fc578410d821a18ea0aec14d1781043625e88e281e739c47e381070bc617b40cb8191056e148c0f08022812302440798b24812303cc048815d0306063444b810c831b060c07980910319069603b8cb6831b10ac0ee886f0fe61fc441c885f07be11f42008368830703cc544417d8e5a06320aec09101e62ca47cc88b10fe201dc544886f15dd043603b81c115c503ce74780f3021a05746fa84710bfe3a3c7648183045905760798e8f1bea04340798ec900923a3c258809102b63b2402484b11a4e114c3108d8f07b224f2086cbad01e73b240248e8f09620244079886f118e1fc442f88b11f3204340ae81d3030637bc4ac821082bb3b24024886f0fe2217c2588e8f11623e640868db681e717e47478ec90122119c07981d302ba06945b08ba517660c245ce415d81e6074c2fc91bf01fe478410e808d032211bc31a86551d92012474780cf02f904360298d0112123302048c10d01222b240ae80e50c6e07b41058b170ffe2c2405a81d30aba1bfc7f18f5483db04345428091a3c205ec8df80eb1d1e12c4086815d1c1202441058b2903da063e3108b0503b22c1a048d1e102f63a3c258810d02ba382404881d3165213640c740919d1e119c2588091165247840bd874b09b226c2022c0450c7504360ae8e091d9212c4747804903f207f40e1820b043608b46c68ce91b62348c22b81d3053204346fb422d8092086c8f0817b096236cc0e9822d0c4208c40bf8d868463152476b422d8c4237a46c88d290a920d5c22b83db0e9618ec7e883ae843712c46d28dd91afe074c0bf8ddc83fb2eb40fccec900923a3c258815d1c1207e410581fd042236dc0e9821b246e1cf4671421b99e2365405a835707b608b2108c4b11b4e36040e983571bc20f6c43541fd9d9201240ab91e1237e05ec07584b10c4215945e081fd03b208440e981051b1508460828d7283fb01240ab8565178212c40fe81d3020a36120fec049020a35c20fccec91d1e05747048bb1034b119c8f0817b237e03ac02484b1034a07e40ec8b8f170a074c0bf8ba883f312c45c68b8303a605fc5d041a5a3c205ec8df80eb034a2e9c0ecc54909f618ec45788811132150c2938264834b01242388b5b034a219445384d90c7506962178b6d171a2e0c19583d911d1057603b815d034a082c2588e8f165207645758b0915f6074c0bf8b2683b305740d2820b1d1e2ca4258807703b207b60e9856503ba055c5e081051b31077603b8aee83b32ca4571810515e506960ae8a88831f188403b863b115e22641328b7f1f7e1d2c5c5418d87b623aa0aec15d030747840e081910c6e0f942e6417f87b60aaa0bec467176e1f4447888a70c76151409b834716a105de19583fe82db0cac4ff415d9d92) (ReplayFast.packedGroup 6 0x358a08bc6511bc104260848455041218942148077022e17ec0af89831acd057e08b85fb085204240af8165085215a4195873e82bf045c2fd810902be17ec0b7c42902cb115410481fc82bf11541048625085201dc493873f19a61bf4075817b030a0f5c69e81870662317a08bc10908aa08243128429004601dc08b86bf1306355a08bc0310046115410486250852045c0af847f222e21742fc8d1920823e346ea415f80460cac68d4117839e24ac22a8209124e334c075817b030a32144a48331163104260028023184630cc0848023000a01dc31b87030dfe30e43d48c2f0e5240b2084c023000a1ec4018807712ea49c40a686210c7622c408486210c7622c423988e3185d04262398877212602bc938814d17f641b439286b90dca092c5fc409188a23932011c02301222c32056c0770305025e7228cb08123045c05680910046042404b4117815a024401181090c4a2382084c45500ee22e44338e4515dd02b600280231545024604880231619024601180050e9d008e0189275023a008c7068e8b029a01dc6de8db31a96022e39787d111da22442bf4023806201d420984251d16057c4d3927501a6047430e8005011602443128455015a059401180eb12e607cc0ba90410a8a217423f8329005604dc04190c1022d02b603a8413084a3a2c0af89a724ea034c08e84550c4a02b42fe802301d625cc0f987fd2082411442e87751212349c3978568815b115431280ad09ae008c07581f3208221744848d30804743f408480230a8a020c88c8329025902b60568973004604240418545025a0ca426b894681230014018811d24ea09bc045807508261094745815f029a269c069816f012230e403b8c2f17fa1cbc4a186bc82df00144b981090fea15140c9408b8062001408e9275041209bc03a8413084a3a2c0af814d134e034c03b816f12e602440d6808b185e2ff439783df138506b61048c3882df0014104826f00ee04242a2816f1871064e1378077179e05be04588f1114e30bc88885d90c462f045fc4109a1fa0cb4097408b80ee1e443ba40559a8e126c699403182de022c2ff81c300aa00c4075800500ee246c0c9822d126a05d432081ef080e22bc45888810fe204240f081ad198e13ec29f85bf10a61664666422d845a05bc045805500ee352c6d68dbd118e36cc11a805502de022c03b8d4b045a36f4002891b0bfe0e9c320422d80aa2c340c98055000a246c0b7808b006203ac03b8d4b1b5a08b42a58d9f112e094e2e48db2845b17fc0ba864108b622c468787f110de08b46d942358a9617246cf419380aa094a0b7c08b040e05ba0c7c1c5030a063a045cb9500ab022c02a85ff006203ac4934163800a2f7a045c26500aa00c40b1808a831b337c2a48ce483073c24659416381d617fc493409f8326058a045c055000a027c048809f03a6082c2ff80050306022c7b28904813f082c2ff800500ee2ff404f885f10ca1fc4453886f031a309c63c85bf1851027e0028c2b041617fc311863f041601dc0028bfd018e027c2e48c09179a30641ef85bf01260cf41f686d7186612cc7d4418d8c4619042a58235185d01560c680550c4a00c4075845503e6410442e80771c8a2dfa0f6c7ab0ff100c60188b0d000a00c46328a8904ca01dc22a862503da2bba132c00515450896112856884bf36bc68882311b4109762fd822484af2fdc4ac8bf884932ce468b40f386560c6a045c5bf062900c601880f30492189404582570bfe18fc4579041123a343a018c2570bfe03cc1248625011618fc45887f10062333c0d6c1ad1b5100c612b85ff01e60924312863f11624114045803100ee352c11692651b7908b62ff86250c7e22bc42090410b7e36dc3608d77051a08b463d425781162e52116c46d067a08b2079c249011603ca129c00518290926002808b1829086e59c8bb682db17fc054c5fb173d022e0c6816d0436115405485ff01162dd45b287230bd62172054c18d0152086e0b6818d000a024459f8943123e147a0b6c18d006201dc10d80a90bfe2d945bf816d0c86097c2ff854b174d02a622a86250c7e22e44338e4500ee2dfc0548cb6843700c40c6821b000a08d62e48c18843700142f286431172219c266800500ee2ff40298c09179a024c19e821a8463116c07a854b02e908b61f683d28437093c95283ed05960c82108c6731f1907f6312898283f30f6413b416d88aa22bc45c904110ce1914029872302f605b20e8c9591845060e002805512860ef40ab8c2e812316cc5f74031830602440188e09000a01dc60a86250c7e22c43f881d103c30784665886f195507860d685d11b4a055c6a141d181222e520c1c091000a3054079c207172902460c680311c12024431284550c7e22e44338e451c1218fc45887f100ee060c0798cb6812306340188e09000a074402a809f0c7e190c4ba8854806300c444d81e1000a3054312863f11621fc40fc8091093a36ca0f0c1e1040e07e60188b9483c300140188c1482df00140704031831a00c40f084550c4a05bc0f6c3df127905be455816e83c30634018800500aa225c617409f91621fc44378c2e80ab001459f403183a61154312850700ee060c2ff89270c7e334c45880550fe240d470d813b0062027c0548999091102a631285ff08aa334c0bd893d015215a462f833103b30f7469e41d3800a)) (q (ReplayFast.packedGroup 6 0x41ec0a680af1bba37dc4168d9107d600b40208d2880e72eb45d880050016008c03b803100fe18945a5810912920fac5a8834701262edc5cf8ec117ae15140a68073026d01fe6178b3f1866055c5eb8c3880e70bcc0df403196962ff43128b7f086a081c0af863f02ee126c45887f1208a17440ed814d015e00c432b8d6480632d2c31b8d3f07d601cc016c33f00561732011c00b004600c403f8911085e17fc10386250c7e22c43f881db016217440a78153112e002c23182290f460fd43d782611f3606f40da82131e623e040168c6880ff00c4011800b122201fc5c38bab031e476c5b8407f84520fd44a48109169900c6011800b000a2cfc4888005185e002c002822907ea2f240828bbe8047002c220800500ee2ff431280230bfe081c31f88b10fe217440a6807f07d600c409f8151027634e40878d6280ff18dc92080738ad2010622d81fb031100c621a85ff040e189431f88b10fe2076c05980b10016118c11487a307ea1ebc1308f9b037a06d41098f3105263e02011c91116fa2dec5bb87a30a721ebc5bc80f50ad1002e0058ccf0046002c586402380e616fc03b80050046002c020803100e6208404b8c4902d63f6c03f863f116241144118c1701de027c15b808305660fb463e4097989230346a184971b5501ce020800b00ee18dc039870310961ea47e64073812e002c01892712126053405780730b8636cc0c38d9e80e702b404b404180162c34005802300ee18dc0208771012e1ba403985bf0e06212c11a4073800a002c020809700e61dc401180770dfe1dc431b87a90dd2352c2e4872b0e0640ba039c07f189e1b32020c00b00e6025c020802300ee18dc37f87a900a616fc06b4073812e01040058031000a208493890930b86053405780730d99025e00580231b510106020809682131cb41ed82f4808301dc00280310046002c0208637015a1bfc3d480530b92035e381884b205d02b60058031104236cc03b8005001600c4938814d004601fc6a589350bf618ec458847311c636da04bc0050d9a001400580770062008c020854d0c6e025c37f87a900a6481204bc00b006220849389093029a02bc039c1871b65010631b8c0d1a8636ac6d38041104249c48498e171b4a053424a88e30106223442086c11ae231c40ce824d07da095408d829100e6138c2e6407f8c42189460940538dd236f2005c0d700fe014c104800b012e02b422a82090329025e03f800b012d035e03f800b00462b12056c959158d025e03b8abc80ff014c0058023006201dc03f80970bf608243128f6501ae01dc8cc84550412189465c83ab196605ac7ed85bf196a126c654893f013e0f5c15b80830565025e6578b3919c101fe01880530016008c41081090bf601fc213816480ff008c00580530062208408485fb24e2424c057814d08aa08243128077015a32cc03f88b11172170c43b847310ce32d483687250d721b941258096821301dc4c38caf19b617e40b2407f80ee32cc0c38cac80a7058c005c16f00a617ec005802300ee01fc57740d788aa0824722407f88aa082431281ec80a70014551800b82de01dc06b800b0c4a014c0c9842904120f7c9598865114e25646f940538c4a064c6b6400b81ae05bc08485970046001403b81e103f2089441188f111e6229c433895900a608b42df8703178e024c613872903fa3dfc797807f2412002a116c1a11805089621483df179e16fc61887030e5a3ec41f685c31816306c424911503f90786084800503c208b42df825b044a0094613425b81ae01dc08485bf0e0605bc11686e9004618dc39482358dfe1ea4817422d800a035c61c41e181ae00c40b78109000a01dc5ff88230dd223bc478887b03c208962e186cc83c3229c2a681e117f6101428841fd8a9a190a0fccbff104623c4453825683df14c441141e18a9a17ec3a985db0a15035e018816f021210a403b8041104249c494f9093029a02bc05f849501ae07842e181ef0bf605920f7c455041218942fd842903de249c39f86fd01d60ca419583d707ba316c2b488bf1a7107be22a82090c4a17ec21481870e7e1bf41948aa1049a31620f0c03124e2424c08480af029a20840b780050b8630bc60c81878bf615340c388b10c76176c2ec8900830f21dc23985dc82ef356c1d58d5482df04242df8177004624bc03b816f1ab105de0118117800a308a084c429004600c40028077021205ac08b85fb030e05dc7ed80af03c2189410484550326260c6b441e1986a35d441188ef10f6092c6144177830e045c03b81770bf610a422a82090c42064c6b681ad8c42260a0c9c209091905de03b8005022e061c0bb86210bf630e44ba8ec082ef25a45ff41178046001403b818702ee045c6104177830e042421480230062001403b8621032625140bb8209035a07e40f081ef013e05ac2148fdb056e020c15983d707da1c2437e41ad8c4210a46ad85690bfa163a0bbc94518a22fdc612817717cd064e0c380310212008c0028077032606b457381ef96722c6a0f0cb391b0906b6018810902d63f6c06581e300ee001401181870326082431084290c6e1bfc3d48fc9102a07e46c1809f033a0adc4b9808304b60f5403985c90b21064e0b58c5117ee30940bf8f11153630043a281e31fb6027c0ce82b704b60f520c3c031104204220c1c5fb044a35820afcd690756) (q (ReplayFast.packedGroup 6 0x367a08dc14f182a022e043800501a211240ef814d217204a4456814f0412046c61c808b185d046e1048bfc810f2e540a7808680030ce4236811b09c2023c4b986e50de614340009064829f001402f8b950016001402f84d9003a478474784b102f6119c5cf8bb1129217ec09cc74b027222a2005c0050fee2e5400580050fee021a005c507000a1fdc0058771029718dc1b7408b8c06022a0a2c3e7047904fe31383b48277180c2bd41258c0640c203fc07f16550246213809082470814296411b819a158a08cceed04c5045e20a82a0821f10f40a5410d83961f3203ec2ad00f904261b383b080c30d9c03040ef88da0f4a072c42b129d036e27388f881671e841c3400b8016082c6d482070416001431b80b301ae0dbc60b40d7840e082c07080050dee035430d844b138222f48df91e1012e03fc0818191043a0a2c09180db18f502ce002804d86ce0074070400b80162e7c5db804d01c202c600286f701aa112c4e088bd032e025e02c846f252e3a3c25886350e2a434c3cf400b800a0d9c00e880b00162e5c10480c8803b089c024400b81aa110c1b386f71382012402680e0800b025c312801d000a01f4005820d015a02c403b80b3196e21a447888a7031a1902059c0b300fa33da059c00b0f46001400e80ad0c6e172423540b18bfe17ec5ad40ad812e189405685ff000a01f403b80b119ee18fc458904510d232da058c0b10016007430a807d06e233ba058c097001602b4002807d00ee044c457904104fa02c467b87bf196d02c64888cc2800b01f400280ad040e2f7a056c07d001600741068b6481431efc594407d803a172404b80a1040e01f43128077015a17fc57787bb20f502b603e8b2f00163b6403e8ab68143002c03e801d041a2a2203ec00b012e1894050834707ea024c03e85ff040e02b42a28137015e2212056c2070bfe189432088b10fe2174470e814d015e06fc415812c80fb002c00e820d1732002c03e801d041a01dc5db8b7f004a2e9a050c07d012e007403b80a1040e02b46e98d510f7e16fc6e640ad814201f40568c9f004a3232056c097040e17fc0058625003a08342b980771ada27bc0f3863f08b622c42b487f1208a0cfc0ea8e1d1f161a42050c00b0f2a007203ec00b012e007410680770882185c93187a300fa12141b88347014217fc1038c8118aa08c464640a196fe25245d8818f16e9025e0028aa3003a1724002800b00ee2ff460c8bcd07c21e8c018cc39004a30aa00ec01d19d600740188acc808310cc1d5403180820074005909d014200c467b8cdf0e7a3392018c0410062002a020c041003a025c050c01d0349025e0398b64808300145ef801d803a2c94056807700160284020801d0b862ca404b8aee815b02b400e8b2e812f17e42b28bd7029a07bc04b40ad8016028493881bb0451028600e800503ba01fc44b8a88810717e4310810c808301dc020801d000a2a8c577862501422cba020c00b008218dc4b285cc8083010400e800500ee020c058843501661894056820707562bc2059ca93154a009454e40b180ee29ec54580251505020e2fc8a8115322b9421a8082815b17e4041c1570105010600585f9003a001403b8637015a1e8c1b8861b0ac239640728f571942189431d88b10fe2010424e8a888083010453d40ad8c6e1732050cfed1f7d025e8e88b1880832a4c0208ae680ff1ee4551402d9526081c53d4023874606fa00ec01d0bfa00b4005802308c6001403f909d1d9e025c93288f1114e2f34312863b190a15342e18c80812f10dc2fe8077000a20543bb88f1114e2ff4312863b1ab215342e18d5080ff007421b85fd0016118c0118005012e0d1c1fa80930916104412c80a10e56499447688f110721ef4453807f015a189431f8207129102b6231848b0822096460440a18046002c04b83f508c60d1c245841104b2007421b85fd00ee074c3128b7f040e0e541d584591a71025e00e85fd000a01dc04b926511e2229c05086250dda18fa050c0051799025e5fe8d650c4a10dc1d5820716fd0076005802d08c600747678c9e803b008c0058077012e0fac0d083410eb209641e884110dba0bdc84391210039025e002800b005a01dc6b68c391696025c1a383f5012602845a5842f116222cc41b80ad0f7a116403f872d175e081c041814d0311025e002802d00ee35b461c8b4b014222c404b8dfa815b1fc44a4849d1b21028631280a10c7d025e3f8849d16a5020e31282070d0618fa03fc3db06ae13ba00ec01d037d01ce1038896805b002c011802d028a18c4114838507ea32140208b50805b002c03b838b0046002c00280770c62118c11487a3070a1e6c1eb874517fa308c617872d0ece236c3f885e1167d008e011802d0bf6002c039807f08c63b3c64f8c9303de159464c407f804600b42fd850700ee35b41e28d6711da22446b287290aed01ce011802d000a01dc039807f00822eb42fd8bb703de15945d8407f967e30e491b8c2e80e701cc5fe4023801601dc1c5802280e72dfc020c6250bf602d408c402d801600b484e804100e6377c005909d00ee01fc6ed800b213a042404e8ed507d637945eb814d1cca049411b407fa13a3562039c00b005a427408b4041801600b4018c077071500b603b80231696002c0028637006210bc03f862500e6081c31f889711621fc482285d103b6) (ReplayFast.packedGroup 6 0x367c2b480c902123542064c00b040e17fc46f8c79116222e43f88867027a354202ec0251a2a367c013845b001601cc2188625040e00942ff83df035a017407a8dc30b7e3702063c10110bd02e649c8dc6809b081c2ff843100e6013422d80891b42366c3df85bf1b39022659c81ad1b9616fc6e7404d8492341a013c025000a009c1a2810f24c63064002801d1d1e35ec6e6817f1ba5009e0128005004e007460c4027804e00940268d9f001610c42ff9059035a30647478dcc809b12c460c4027804a002c1058d9e804b009c0028339001617fc01282070c4a18fc45887f1009a10f4931858505fe20cc04480af0cbe35b2044c43d053e0ce41c882da809b0094013846d009a031c070800b040e17fc312863f1172219c002833900fa02e406484e1011103860638027004a01340058005067201f415a80c9840e17fc312863f11620b9c0648dbd09ea352a064c2070bfe001c64f40c7804a013400582070bfe189431f88b910ce22c4822907b0ff636f2026c027004a002c10385ff0c4a18fc45c8867000a0024000804d0173352c7788d3c809b0014225829f06720f1c598800b040e17fc312863f1172219c45888770fe2197c05789c10ff600c66d486bb1b5900960028027044e0ce401292630b0a00c45fe4025800a009c113800b004a013405c81cf17fa03846048c2b182a30e422886230a5d02e611382b5179900960028027044e002c2ff81cf009a02e406380250e5603b460782bf1805031e21885ff039e032460b8c2d18160f7c2d640b98c6e1ea4034c005044e002c0e788cf00c3038461c87bf186501360028027044e002400581cf01c2031a013c005004e118c1a2903b24c6002c2ff804d040e01842b4845b020501860058027000a118c02682070bfe189431f88b1208a1fc41a2843d0916498c32f907b015e34c422d8e4101d606f4096404d800a118c1a2903b009a00745fe404d800a0d14931810f009a01a40058431000a0d1421e846309160f5c931810f038601f4030835708ae02e43b6872b20f61c2c40d88e711da1d1c3a48153042a214441c87bd053a47ac3b588b70cfa13e205ccc391d1e37fa034c005068a118c8599263021e01840bf8c9e80c336640128d88809b01345f78e8f1a590136698817f1a09009e00585ff009a01a41b3802700c2044c45887f1023602e422d839504be053e00585ff06ce116c1ca80051c3640d4057814d0dea327a08dc00b022622e443388b10fe217fc08d849b0462052e6d6813d801617fc22d8cd302f60014221842b25661cfc70d903507ae0ca4057814d1c861bd4636846906b63c8412888188237002c08988b10fe202e60028367003a305404bc00506ce007400585ff1c3640d4057814d0dea2f32034c04d0016001404b80b900d2046c6a5800b0bfe189431f88b1208a41ec6de411b8bfe189431f88b910ce10ac959845507be040e1ca8d6c80d3305461c894300d22ff205cc00b009a02e408d81030bfe189431f88b910ce10ac9598ef107be34f208dc0b9000a013404b800b018f031c45c886710ad031e00585ff027a30aa05cc04d0172031c081c00b0bfe343c1188dac818f002c2ff86250c7e22e4433842b25660f7c2b482311abd02e6002804d012e30545fe83df001610ac2ff8005017222f420f831512861bf205ccb310c8622e443389431c89025e31b91bf23c23a3c1bf84b1020603fc0c8821d0172023404b8b310aae224c09b834307f5025e8df80ff23c2087425088bd0946025a026c00b039e0014103804d018e035e058800a818f002c0e780050c6e07240eb84a1237e3a3c31a844b01ae03fc2e6858b0b02161c3c0878a816f188476040b1839e081c070408b90662602043d115018d01a6722905f24c9017e1ef805d8412301a020c3e700d1002e002800b068a10f402e80050016043c4a48041087a0d145db876d08c640ec5bf867706ae05fc39592651762239c47688ef038220e443d8b3f23d6071422c822110a20a5c16d82dd015e03543728b9f04962e9a02ec0d103be118c0dd8eca8083001407b800b800a002c043805f025222b485c805d182a18946d98d4b008236f202ec087000a034411185f70fee42e4456828f02520174005808b016e115408d814b04ba37cc6f380b10e5e15142d586bc829734846988d271cfe256208dcd1b1bca376c6eb85790fa102de2b48d59015309746af408b810e0014068844903be053411185f7115a04a402f800b17fa0a1461c4087972a021c0458b3f0152086a058c5fd0eda115431281c5084e24b44a3864105d622c445c87d3208a219c2ce836b256502a60458b3f010e002c002844b016217ec5cf80d50dee270405440b1800a02c4054cb7508aa2e9c46b8f8c8117021c08d808b015202da08dc14b000902de002822716ea114c043842700163a3c0d68bb081631154312842706720a7c1e383df09b202da045c3670161021e005808b010e2e7c0a78b7f000a11b4270808916a1021e005808b08aa021c5db8b7f0c4a001406a80810212290449f827b0e4a0f5c194830f16a1021e5bf800502362e7c043814f8ad209745d3411b8886035437b8827138201844558939174d022e002801d167d021e0008004801700140058087115a0344094844903be42e40a6808b1a96046c3128db31b7a36a43e88bd711e236dc45387530b86)))) (q (q (ReplayFast.packedGroup 6 0x2c0443a85890271009e01c80410cba17cc01c8041004e0f7c0058001008e2ca463c88b910ce0fe4194863709be1d1445987bd0ed21b0c444865d047204546fd8c9f237e027c388831905120fb401d4041807211bc31a800106ce0a9c0008e490002011c5948027084e01f46984039804e000401c85fb0be61fdc58d4039808e2ca421381ad08aa30e2013c00b00022c3a005c001000a002c2c28aef0016009c3d184750009009e00580051da200140238027165100c619d83e923e2062a016c7f7000900ae00284dd0f7e2cba005c0010062012400587a308c6045c220802b1026498c016823f03d645bc9389093069a0b344a5805a8057002c3d1863700560b1a018c001001600145588a8906ce002c3d18463022e11040188ee123ee000435b822924c647848df838f0782051c02390d312760b2472b40318002073c31b807f00562b7458c8aa304ba2c7a015c00b0f4601bc056400f8bfa02da005c00b00920d9c002843d08c60004258800e804f2cbc0bf8afe801f47840c886350caa46fc0e484ab0976108c1b2856b0331002e002800b08c616940008ab680170004002800b001e0aa42b48001008e0282007c0010c6e01fc007401d8bfa0e52007c00500022a240008047165218840008b1f154615047c6400b80022cba004cb250cea2bfa003d275115a1bba000c00b001e001400e80070002043c2c280090b86081c69e849b1acd00260048005003a0004003802b087a003c0058207067201cc0588dfb1bb6022c6f34009800a0074000833924c500060008009001e18940058207000e36f421c83ab04a50026007800b000a007419c8007012a115407283dd0012009c0b08c6c804f002c0038095001e001400e8339007100260058007012a003c002801d0672115407283d7004e00043128207056a0104060832518c10006005800f040e001400e80070002002402680310b860152018c00b001e081c2ff8625003a001419c829f078e013449a8641116221dc3f8844b0cbe02bc01889c0809b001400e8009000e0ce4000800f0016025401cc455004e0764072400f800a00740078585044e2ff4002801d0672003c9318007012a089c01c8f8307ae043c00580b1019230243118357011230ba007c005003a089c003800b009a003c5fa8051182e020448d89351cd21724608400f809a001400e82270672002c105842b0162003c02f84430102010402e8ef110be20cc61c405d980a302c601881d1801003e005820b009a001400e8227053e0ce41e380090002095c0078bf280830ce40204051809a001400e822700022ff2026c04d000a00741138c14809b001400e8227001617fc31b820b07be225c02687a900d20144618837d1809014600e804d000a089c003800b039e16f4030404d8016001400e8227053e0ce41e38009041630ac604808703a100760268569003a116c0058207000e02540028051068a118c01592632076023402e8625040e17fc0f981750ffa15143f8838d026d02360c18d5a80a301342b4801d08b6189400582070bfe01441948e410a3e16e202ec0f51abd01460268569003a0174084845b0c4a002c1038007012a00140468d5901aa154409880eb00a207cc82083831ad901460038551000a03542e486f7117a0f1c2798059252e106402887150f3d023600582070151017622d800b040e17fc63c83951c8222c407a87f11abe01740a78dae80bb002c103845b0bfe390407a8d5f18f222e443388b10fe2126c0a5401d809a001400e805d068a118c81d8bfc80bf2fe45ff884d17f50176026805d000a007460a8005003a017c0848bfc80bf001400e800b0bfe31e445887f1012e2ff202ec005003a035a026c00b00ba01cc003800500be01341a2802b24c602342e48de6811b081c7c6825d0ffa42246f2404d80ba017c0058073086202c46d9804d01ea379a02fc05d001601cc0588d26804f1154013405d800a001c02e834524c6002c04a85ff00be00e404680b880570d1406a802a8193300c6168e79184d02e62e18c32811b18847608c3880bf0d1421e8463091606d48f0405d8016017402f808d112e30bc058c5c9000d023602e805f01ad0226888828706d1017e003800b1d1e172402f88971be9017e005820b1b6d017600585ff00ba0ca402f80b118f222e443389051829017e0028343001610c400385ff0962172402f820b128206b202fcc63020a31d202ec00b086217fc02e80d717de01f460a405d8c42002c2188007012a17fc00291bf23c212c407f817b043a033409b85450c7622c4239896d00ba172402f8db300fb114c0d6405f8016082c6d9405d801618842ff863b116211cc4b680070b92343409c8cfe807315144ba813701aa308a013c3df01c9009610e8038800f0094002802700be001c2c28d51000a001c17f8585067210f402e8625044e1b3400585ff1ba641ec41988f111621f04320865f0a8a02bc09b808d066d001e02e80891b3e001411386cd05ce002c2ff807d000e374a044c05d1b3e002c0398431000a089c36685ff08aa022202fc025004e01743128005044e1b3414f8339001617fc0048001078e25c432088b910ce498c55081231b3d0176002822718310136312845500bd009e013800b004a0174026800508c642cc640404d809a15a422d82070bfe0e5405c405d800a03dc013802500ba) (q (ReplayFast.packedGroup 6 0x25b4473884100d21f3c2e38d8f23c21d2c4d5406987be018c83d88f310ce048c476889112da171c617406380022ed42e3872b175a018630185650ccd017e394864d1f99015e0208d6d1ace000402b8d6a80bb081422a860b0856048c28780c710b9015e02b8b7e80b71f3c69e80c50b8e359202bc60b0856171c6b287292509011e0498362801b0004006806a8083000403585c7000201ac2e580b324e500ee19488bf109d00de2e08b28806b0014010cb29003b17040084005806a007400283f120ba178c22f903b0b0a011c93b820d0b2e0084100852906221cec4d04021800200d493c8005041a00742229085247a49dc1f88585008e1bfc3f181691cca165c01081bf006e06ac1768056800b00d493c805b0076001400e8041008f05cc18e400580b600d493c8445003a0a7c002803b0083000458580470081016e93b8035806a2bba02bc0570e96027202cc60303dd00d601a9253002101461ab83db06f61b0201ac0110b8e00440078035165e016402d8afb0e96014202dc0c5013901660088035001e2cbc58484330cae23b43de817d15e5015631481c50eda130201ac0110f9e2a8c02a8011161a00d40a185c70e8a01461ef8ea3164900d60088b0d00aa18a4213801d07be00d40288ab6806b184c0f18481006a2c92028c413082211541f691f100a20ca482088ba80ab00440078b2e80a3119412783ed07960f340bd878d20fe07d2026c0011939012e0008cf280930004700404589ca090c1d64039800230da00ec03924f20074577403b80022cb201cc039237e478401d923d116a028c122403b8002007457640398076007401c8041800203f4591403b803a165c2b98045009200e40b48041008e008401d846307e240ec2e681bf01320d32024c045003a071c01c844502d20d6c64183e7243248f41df88b5045e0292022c001003a010402280470076118c2d28ab4808f00040628afc808b00043b8857308d235ac224816906b60f9c790871708360f3439d84bf10310106000801d007249dc596403b80022c2a01cc00115d900b60008d6a803b165c00e801123c2064423791bf0c2618bc0e384c705a248fc05585f50e3e15ac2b8401d8022171c01d80110c2600b400e8c2f128600e201dc0110b8e0044309802d08aa0074592803987be11c45eb8e85029a21cc4274035829a2f5a016c01124a62c32015c0011b2d007600e8b2e804f0004697401d80220d9c007c7a1001d00460008b2a801f424c41081eb22de1a3430f81c70c5a49cc94b80590e82087c38d85671dc5002e0008dba800b071c4bb40018022001403b800108de003c02484e11d92002c8df82190ca615f458640018002004400280770886002c31b8047150e078c59487f724ee1d3c5878b09160a1eac72840058002003c0058027003a0014007865d00910076007800b0039009e53d820b15c500765718209152500460058637002211b4013807709c2110c14f8001008e00ac016803500160044013807708da138400084dd005a00ac57f8039001e012c03184510fee00745514039888622bc458804520824114115819f0d3e09f43728632805b0044013807708da1384015800b0002137414f84430072072432e804105de013401688b910ce2bfc5868ef116a100e60138077002211b4270802b0002137401c8aff008a018c3fb803a809b05b463c404b89363052022c8af208209f45e6403583920bbc01a4041853e110c23681c905de00b431a84e10dee0e7c02588f7011e04441d082028077209c2994039853e110c236822b066a41c4016869f101202f417740358f52137c56180e8805b110c11581b70d1e1a7a015c44307ce07340a2835b24321a6436c40278002003c57740118002003c2d1800f0ad2009c2298005002200ac3fb801d965e0074544402b800a13740158c790bf626ca015c569000a13745778453115e410413e8b2f15fe007452083e706b613a45444011800a00b4007802b0bfe00443fb8b7e80230044724402d801e001426e802b0bfe17ec6ac892f1512254c24d809c8057003c2b4800509ba31e445790411f1a2c7a013c001005500463fb8010801f000400780270afa00aa007c00f004e0004107844d0c3e12040b5874f001e113430f8481029a424c0058b09000a011c06e8b29160a1c840414027800200e401d802d001e00ac0138005117a1c9426e86f708960f7c2138e4900fa06b463c8401116222cc45c87f1106e1ef443383790ece0fe4110874506520b7c15c80af006a386c53c4027800a003c01d8027165200ac1ef8427007200b47248c7900fa06b445888b908a21fc443b886707f20ca456e86170f56392422583670082252457c8af70cbe02bc35d908080830a7c29a844b08de07248df810d21da042c347878b05aa205a01dc00100722a2444b8b24807300b4107800e805b000401c802d00562a8c3fd8865114e018a01cc027165200ac2138e49035a1154551402b80162c32013c0470009003e0058001000a011c0138b29005600e422481e306ce10cc01d82090fee003c0bf8fcf09622bec57b873d15f100ee3fb844903c600040238b290c4217f4425877511e2229c02240398016000431b8a87096200e4105817f14f900e60bf8af2805700040154027800a009c0058001161e00040238b290c4208241058aa51516478425887f702f6) (ReplayFast.packedGroup 6 0x3a2c2088079037206ec0d88503025e113c13940518a0e12d201dc5530969008600e80210076171c5d6403b8aca19b201bc7290ccd008600e92790b8e3d64216802d07be008437f86130e0600dc5eb80c500aa3a8c0a689490e8a4244240819d0822103c1e783ed190a13ec64640378e560f7c6ed8ceb1cb6069c807894907da324a010c02d0e56154c03a811d1d1610442078703029a06e42e581bb03622f5c0288f371b9240344a484d1079e1644805401d8c520714034806b00921db4216801d20ba48f407e85f7012e023c34284fb01310076035804908e21ea4016872b00220184047401180d601242168455038a04740bc816b247e025c05686ff00963df40578823126223bc204836d134900260358048800b00245978005154600443d0853b151211bc172802d0042032c59281050f9e2bfa004c009161a007457f83dd000a2a8c8f0817b006e00b4395803b16521d2c1b985cf1ca500ee0028aa30022478400e8aff017e00245868005154603140cd8b28806f0024586801d15fe0f7422880cb164a031462080c91651007600284b11545002600480cd00590026008800515461f3c57f81c1165202cc544810501a9001600880050076007459486290022001401b8f250e8a171c2e58b25162615944b6888d1132167c2598b1e800b00145948b0d08aa00dc0f48011006a2a248a188a5165e1e8446785bf00110016008803703d200145449143042e03562e38b248077494c5444037805a07a400880d5006e032401d8b0d0f4a3c94206871923a900ee008847101b900de016801124d649e45868a890076004401680d5088e1ce432c8b2515fe06a401b403b80762cba06ac02d01aa033458640d5802200b406b8b2f03d211c406a80dda4f2450a06bc6111e2d03560168011007649e454440cf8c223c52066d26b0021032600880c924d62c32064c01108e249e47479142817f16ec592403b88aa10e4064803b08fe217c3f8885d2082182c49080cd165218a405f81f105fa03ea066c0110b760bf459240c988aa229201dc60b087200b401d87f1208a021433c8eb90eee02bc15d814d0e4a1b9456682d9156d00ee016845508e203240e787fd10be032c0918b2507ae03340f881f302f603ac06791570be22adc0a68e6f0075033e467890715fd03363158b1e8197171c00840c98c1610e400887a5161a296c01680cb065203343fe885f1092048c57f83d706b62adc12c8b290c5203bc42780c91cde05c459240cd81960ca4008860b0f4a2c3452d802d08721fc482280850eee18e415d8b25159a16ec48b8b2907ae18a402e40cb8022182c3d28b0d14b6115421c892105fa11fc592885d10be16ec82087f116520a0c31486ce8193231c01680110f4a2c342f88455188205341eb83dd156e39bc57f401b801a46fc07f8e8f09fe18bc0eb85c7019100368df80ff23c2064434d84ff004a1f3c1d4800d1d1e11bc00d862f0392154c28082cf019e171c28d81b100ae04dc0668521019609d41a540cd859203342218233057a108a066c34b1fca091a065c521094a16dc14840c98c96031e8f08191237e11bc0e480c708ee0ae2063c1c909061c7c1c940c18c9a3ee205fc455077502f60a68124817325fc61140b796ca169c5cf40b3838202cc0028b28816710fc05980b703ca178c82840b3a37e02e40d78107019602fc49980e3016502e6230843f03be07942f186a9222603fc0b3829a816f032c05f81a28167118421f81c703fe118421f85e307124592058c35b116a05a40948445096d022e01c8069040a002a044c69b037d021e216902880e3130c03886b28107009c7c6809880b718042da403f89f618042a385b4805b00b401f8bfd003235b402d848f1a95016e00c8d6d00b62dfc01a8083000d016e01f8bfd00b6073c238859700ae2bba00cc03f17fa006402dce8f1acd0066016803f17fa006402d8d4a80330224016803f17fa1f3c31780871a960704230851b09263c9428a88c50031021e016808b005a00fc02d8bfc807f021c5bf803f040a352c577808907c2317a01fcaef007e352c0438081005900fe044803f15de00b4078862d1e36482c7828d6d0c1a1bfc40a89bd1ac900fe016877f15dd0006000803e80d7000403540ad80021f8a054c001215902960008dfc8147000464b40a18002324204ec001169d02660008df0812f00046f1408f800237e2046c0011ba1021e0008d6b24a6021a045c5c11acd020e00080831ad5022600087a51ad5020e3d280011ad6020c043c00f00022bbc6b580831a96171c0008d6d1ad6184c1118cb71aca14dc394860311da224462f8093010e359c062906d1a7a05341f682372121021e00085c11ad5020e57780011a9635ac040c5c100ad01fe2e288cc80fb189c2b284b30b4101de764800100d61282022c18520822104022406980022ed2031c2050421015e02b804100c637fc0008dfd0eda0f7c2138bb1038641ec47388f31082219c0918c330f9e13fc8f08d93095e34b40bd835705ae264c04840638002010403180691c0101be3148f8d09f612cc2a380f5100101a6031805700822edc03487cf1b324784082874b1be605ec6fd88a9108e1724450813f1ba501a661c8205042e171c6fd406380ae0104031806900de01ce76484a080df00041ef907b11e6219c0918c3680d3018c83d88ed1122))) (q (ReplayFast.packedGroup 6 0x3a005c021001a11b4318800900d600041eb83f100161ea43cd87451d4600041f8800b06ce00840068e7700720264315800907ae023c02e80fd00d100360358001003200ac052801f07e2002c006803a803f0004052801f004b0094005401f88e2007a010c0270002008400c802b001201ac00083d70e5601341fa800b00e600e40e2802900960264031807100d100a622b80df10f100961fa804c804300b41f9804c800300840028001004e0cf40264001803200ac012800b08a20014010800100ee00e40e2803100d21114014804680630014010802500a2012c00c802b00160f741028403013100361ee840b001900960108005068e0132010c049000a01ac010800b003200ac3d484ea804300c40168019004211bc764863523c246fc169804d01fe28dc012402180120084034860b006200b4024800b085a00640158451011601144248d350d46217c15d891700950116024800b00320f740154021806200b403580490016073c3738121014a008401c40318092002c004842d0eda0064015845106ae0f64037806900e2012c01888e711da23cc41c8867012221e4013846d1d9200e40e28851052e099c022872f014a16fc04740718012006401580d102f211240ef80bd011d01be00583670012073c30580571d1e00e40458a5a8093006401584631d623b2c02480690872001481d802d20f61cac1ed88ed10721ef48f5804d0442024c26440318012208c3e8800f023a023a00cc00500fa0024037806900fe00c422e8019004e01d401680010e56124c2458411082a096483d80a511ce23b4820889112da023c2e4808d009a024c038809901ea0c0c259817b241a0f3c1ba81bf04aa1e3c7b380e701560e0203ac03108ba2574026406f80620ff4026403180d600c400587a900de00e4102802100f101be0059299014a00340e781190062002c02b9299011500c6002807500d201bc2588039006200b403f800900d6002c3d483df0022121a03ac009096200e4037800b08aa00c4452802c80df00c40168005001201fc22e80011d9601a42588039003201d483d4031800a002403f80b100d2182c25880390f2e0294314803100161154216835b06ce001c2b981271d72013439280bb0476009c02580f3013100c61ad800900fe00c421d84b1016200e4037806880ff0fb4026407d896200e203cc8cf014901d64739041010501be0c087fd010500c619f826b00330fac19f845f00ea00c4004874510b63b2c00c80690e564892018c33f07ae124c018800910b6006419f845f07ae122c209806f09263b2c0048075013a41ec47688910eb21e340518361063e25b41e480a1013e039c044407587d60cfc24987a508ca490420883cd049e0132037c4651ed9018603f90d680ab001c6fa405180aa01441a1834518f617040038c9880bf001c6e6405b8b223f5c771405186720d1419485c700d60004094807300a1016602b884a80ab0d0c026405180720024045800b004e0c6c04c404780121db4035800f116a05a409480af015a012c14c8823086e0b1201fc5c1003b2e540068bb080372eb43948bb6801f025c00d80051b52003c003801c8037025c00d926b0059007e02b81cf0019006e1b3801b1b5202a427b80048037025c002801b001a00762e08dde803711c40e780570b82025a007c5c7012d0036003800d001e01a400f8038801f171c003400d800e171c00e4007800e003422a81e9001e11c4034806b011e022c0248859042e310417e85f1005600b41eb814d009a02ec73780270656012a003c00d001e165c238862d0036015c0038205007e216402387a105ca3c14234846d1b0636240378d04808f011c006800f000e00fc302885908560814238859700ae006c266862908aa071402a876d0cae17c447388f100a205540a89041042a1f0402f828103e2021439d853d098612cc06040559a62366405d8c9e808f0034314801b001e11c42cb8057000e00fc42c8565008e133402a8d9907ce383a02ac60508561c0432b40478c0a10ac10284550aa6014431c8df3028211fc64f80470b050146215820508aa239c47888f320821f0443382811c3611fc0758132807f0034007800708560814238859700ae0d9c00d862908aa00fc6fd860b00ba049c46f83d71d72363c649872506b602ec11d8d2719d603646f3403f8c5a1e841728f0508da349c6ed806f1bcd006e006862908aa003c2cb847100ae001c102842b0b96372442c8d7b08d20f9c1728dd30cae17c4473814d2082320436481f0801b00fc00d85970c5e13fc23881d7237e03fc32585cb001a031a01fc00f003630bc2b284710b2e015c31680511812031461c86110f42035c22385cb1e0a1c943c48c191856308c372803e80a32cfc21584710b2e015c23482e51872195c47388ed1132224409d814d00a205ec2e58c1900fa30aa028c3e7037e024c5e6401b88e20142007c47100aa014402a84710b96003c00d8c2e801f49e4007856524f200b47ac847100b6006c5ef8c3900b2308a02dc2cf1d16057461c4055839e001a028c06b007701cc01c4007803a0084308859708e200ec2a2864d0aa6001c5d68057173e2e9c2b28447019e13ec3c487250dca016a01dc02124e60072010c01d03d200845db9279038e184c01683df0b8e37ec396862d0b9600ec17a894908d201446f2807501a6) (q (ReplayFast.packedGroup 6 0x17400680110a42145c00c806d00020a54009802b039212c401685f500f642ea000c00d00ba00440078015004a00245948007002e000200cc00d00ba1484008800f002a00940048b29000e000c0da8017052200060098001005600842588c67191e32240628c7280230174011400f8052017400690ff000e005c02e800e8007000c02e8689001a00640024003800e0044001805f002e0174009c01f1e6100460018009002e01748f0802a8007005c02e800d004a0054013802f000a000c09b80110186034c0578883003a006c1f98012805f017400684a900220012013c05d002e009a015c05f002a00d40128b29007200ec01f401f9f86007c7dc4017800a00540de809501261b4400b4023805e008c02740298056015401b4015802a0012013c007005100560138014805300a4019400780ba001a014c029009a01247db40339f6a01c47dd402d86160cba005c005036600340058043095a19940a490b1000604d4033803300aa1472014cf2d00963ca2007c02d001e00a40268f3c805b407c80a801f1e7500a6025800e8037000c0344019801200442564017801a01740048011209a000c0358521004a06e40328e8b0736011c0168dad172a00a46db815700421d8a00ac00d00060174004806a80270094023800d007a00a2003c025001a001c26286610035003e80b80491e7100260048019001e000c0068025094e12a43328663002e15c40228031002a004c2828cd6807f0084000403d807e36dc120802c801300640078003101a42c486b80430a56198c01e8063008a16042fa81c7082a108401982dd1c6d00060048000807f00fc000404f9dc60002022c647000100f63068000806f193c00040318c920002008c003007a0042017c6890da50046021813680133ce400490150092405c34486d50da61abc7714009800a002400184930c8e3c1432485c70b8212d407c87d50022016480e400980063fec2e38f39036a3e1402784910a42406c0048fdc80471abc8cd40198aa60002007c5550001002e0018136801300bc3ee8680800f218c000400380120004001855324e6171c0058051000e36cc6678dbd0aca14dc39486032295002600080030aa649cc2e385c10012002c1948db7186637d46ff845505fa180c10283ff007e49e401640038006003c00c80010b96192432685c7096a235407c80db0045006600780030002171c2e584b5094e23543498019004700042e385c100160164023800900a600747e2400380060f9c0088000801f000c00083ed001e00462e585c71c1d003e00085cb0006003c0a183ed01262bd40188061037e0f24148400f8002024c2e0800b0f42026c00780530b96171c32687031096408479f80310092409a007c0010b96000402d8046800700042e385c1001e004419e800100a249cc3d080028023008c007800b07ee111c000800b0f6e0112007c075004600042e085c700a20044029804707e6003c02b86e916ca311c0048051006e30bc46f8cbe806f181c2b2803680af014c64a8c9b00a2002405c8051016e21646374011800217042e3800b002201bc5ca8051001601bc6de805700ee0fcc0394077801636f4305807718ea1594394875480ef002c63b406f87ae0144194804700de11541f98077040a11e442e90411a6a0814637827d193501de5a98455065201dc1d28b9a80ef11541948603010d004600883f300122f32008c0090002171c617800b00a200446de8b37181a2f5491b8bf480eb00042e5805b8b8e12d201dc05b0001000e30886470076103c20a80028077184401d87892032164c8b987330eb63b8a011c023012a00042e3888a807719ac3308d6f0075008e0048001004a172c2e384a9220a008a039c1cf008e056c016400980ba12c403980010c5e3b24004811f08de478447288a30b8e14840da829080e7002c764804480e3007c7954053801601446678053001d01be215842916c901ae858888b026d018e053806280d3148414a40638a32141201cc0391539017e326800080bb172c000401b802612b2005c00b00020d1c031400b804e003c005834700020ca43b8806905321ba421b882311de209402e82c3015e056490d805f0c1a006a034c051068e312a031cf1b193d017e30386e905321b2c05780b502b22d42005c33f00a2017c000800b194e494c93585c71a4e003c016923716e9017e000833f00be07dc698405f80023c6c000805100161bfa02ec4352499015e21c843716c901563168000803b007463d82051799007e269801e809b134400f404b899e007a024c4d5003d00c62768030808f11c402b4045869601441a8403b8f1204ac3c14039960e081454140318b8e43fa015c60f000100a602a8db2804312cc00fc01f0042367a013c00b0001008601080258b820002010c00100421f3c366802524be009c1b385c70e061fb47e64021804e00046bd85c71e4a1d1478d83670fda0f6c0108b991b9a04149128dca804f00049358d50804b1e940004021803e367c9298000803f001400085c10002171c02f4019a4e60002008c471010100362e380008017183c2a9920a8013478403391be800300140008025001600b400c802b0042003473b803908b20024238801100d2022c452401180d611c43d4800b005a00840068e770072002400083d7003200ac14780110096023c0d381250ef2) (ReplayFast.packedGroup 1 0x100820012000c00300ba000402f800a8003003c004805d0ab6003c02280310012001c00181b5002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37941 : (runProg 6 (evenMask 217) (s37941,get4 s37941 0) p37941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h56 h60 h64 h76 h80 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z7679,(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4478,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z5249,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3680,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1031,(R Z4758 u8 8),Z1031,Z1031⟩,⟨(R Z1631 u64 64),(R (R (R Z5378 u20 20) u56 56) u120 120),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2529 49),Z6242,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,(R Z3990 u8 8),Z329,Z329⟩,⟨Z1169,(R Z4847 u8 8),Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z6606,Z2785,Z2785⟩⟩,⟨⟨Z528,(R Z4274 u20 20),Z528,Z528⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5674,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z3198,(R (R Z7306 u64 64) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7809,(R u65 Z28 65)⟩,⟨Z883,Z4531,Z883,Z883⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5998,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3722,Z218,Z218⟩,⟨(R u93 Z1076 93),(R Z4779 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1753 98),Z5418,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2579 49),(R Z6318 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,(R (R (R Z4033 u8 8) u56 56) u120 120),Z386,Z386⟩,⟨Z1197,(R (R Z4881 u8 8) u103 103),Z1197,Z1197⟩,⟨(R u98 Z1961 98),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2934 113),(R Z6686 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4323,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨(R Z2211 u44 44),Z5715,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7430 u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z4606 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1530 93),(R Z5317 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2459 u64 64),Z6058,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z276,Z3774,Z276,Z276⟩,⟨Z1117,(R Z4802 u8 8),Z1117,Z1117⟩,⟨Z1800,Z5448,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1238,Z5071,Z1238,Z1238⟩,⟨Z2000,Z5598,Z2000,Z2000⟩,⟨(R Z2996 u124 124),Z6876,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,Z4385,Z618,Z618⟩,⟨Z1396,(R Z5197 u20 20),Z1396,Z1396⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5761 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3337,(R (R Z7467 u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R (R Z4678 u56 56) u120 120),Z984,Z984⟩,⟨(R u93 Z1582 93),(R Z5350 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z295,Z3864,Z295,Z295⟩,⟨Z1145,(R Z4826 u8 8),Z1145,Z1145⟩,⟨Z1850,Z5479,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4227,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u120 120),(R Z5630 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3061 60),(R Z7078 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4439 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5220,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),Z5805,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,Z7541,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z7686 u64 64),(R u1 Z8 1)⟩,⟨Z787,Z4494,Z787,Z787⟩,⟨(R u29 Z1477 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z5954,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3689,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1035,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1035,Z1035⟩,⟨Z1650,(R (R Z5390 u20 20) u103 103),Z1650,Z1650⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6270,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z340,(R Z3999 u8 8),Z340,Z340⟩,⟨Z1179,(R Z4852 u8 8),Z1179,Z1179⟩,⟨Z1940,Z5533,Z1940,Z1940⟩,⟨(R (R Z2809 u56 56) u63 63),Z6622,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4290 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1346,(R (R Z5134 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u108 Z2174 108),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3208 u125 125),(R Z7398 u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7835,Z35⟩,⟨(R Z907 u20 20),(R (R Z4539 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),(R Z5286 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6014,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),(R (R Z4785 u8 8) u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5431,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2589 49),(R Z6334 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z395,(R Z4043 u8 8),Z395,Z395⟩,⟨Z1201,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1201,Z1201⟩,⟨(R u98 Z1967 98),Z5570,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u60 Z2958 60),(R Z6784 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨Z1374,(R Z5170 u103 103),Z1374,Z1374⟩,⟨(R u108 Z2217 108),(R (R Z5721 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7435 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3579,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z957 u20 20),(R Z4630 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5322 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2472 108),Z6082,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨Z1125,(R Z4806 u8 8),Z1125,Z1125⟩,⟨(R Z1815 u97 97),(R Z5456 u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6414,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,(R Z5077 u20 20),Z1248,Z1248⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,⟨(R u60 Z3008 60),(R Z6943 u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4401,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R Z5202 u20 20),Z1406,Z1406⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5770 u56 56) u120 120),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3353,(R (R Z7482 u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z4695 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5356 u20 20),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z299,Z3874,Z299,Z299⟩,⟨Z1149,(R (R Z4830 u8 8) u103 103),Z1149,Z1149⟩,⟨(R u98 Z1856 98),Z5488,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2754,(R Z6490 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4238 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1309,Z5103,Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z5641,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7164,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,Z4447,Z724,Z724⟩,⟨Z1444,(R Z5227 u103 103),Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R Z5821 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R Z7545 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7725,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5970 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3710,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1039,(R Z4770 u8 8),Z1039,Z1039⟩,⟨(R Z1656 u80 80),(R Z5398 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6290 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4006 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1184,(R (R Z4860 u8 8) u103 103),Z1184,Z1184⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨(R u127 Z2828 127),Z6662,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4307 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1351,Z5141,Z1351,Z1351⟩,⟨(R u98 Z2180 98),Z5691,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z3244 127),(R Z7408 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R Z7848 u64 64),(R u1 Z40 1)⟩,⟨Z924,(R Z4559 u103 103),Z924,Z924⟩,⟨(R u29 Z1506 29),Z5296,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6026 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z255,Z3759,Z255,Z255⟩,⟨Z1101,(R (R Z4789 u8 8) u20 20),Z1101,Z1101⟩,⟨Z1765,(R Z5435 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6354,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5057 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1982,(R (R Z5582 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2978,(R (R Z6792 u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4351,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1384,(R (R Z5179 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z5732,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3320,(R Z7441 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z968,(R Z4643 u103 103),Z968,Z968⟩,⟨(R u29 Z1554 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6102,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨Z1133,(R Z4813 u8 8),Z1133,Z1133⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨(R (R Z2679 u120 120) u124 124),Z6434,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4198,Z466,Z466⟩,⟨(R Z1252 u120 120),(R (R (R Z5084 u20 20) u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2069,(R (R Z5613 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u127 Z3037 127),Z6979,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z682,(R (R Z4406 u56 56) u120 120),Z682,Z682⟩,⟨Z1410,Z5208,Z1410,Z1410⟩,⟨(R u45 Z2298 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3363,Z7504,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R (R Z4715 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1606,(R Z5364 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z316,Z3878,Z316,Z316⟩,⟨Z1154,(R Z4836 u8 8),Z1154,Z1154⟩,⟨(R u98 Z1860 98),Z5497,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2777,Z6570,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z501 76),(R Z4254 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1322,Z5108,Z1322,Z1322⟩,⟨(R Z2133 u97 97),Z5654,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3158,(R Z7237 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z747,(R (R Z4454 u56 56) u120 120),Z747,Z747⟩,⟨(R u76 Z1451 76),Z5233,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2324 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7577 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7789,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4526,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z5982,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3716,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1044 29),(R Z4774 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z6299 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z380,(R (R Z4019 u8 8) u103 103),Z380,Z380⟩,⟨Z1193,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1193,Z1193⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u113 Z2921 113),Z6678,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4317,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1356,(R (R Z5153 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2204,(R (R Z5703 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7419 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4595,Z929,Z929⟩,⟨(R u29 Z1510 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2450,(R Z6043 u80 80),Z2450,Z2450⟩⟩,⟨⟨(R Z269 u8 8),Z3764,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1110,(R (R Z4797 u8 8) u20 20),Z1110,Z1110⟩,⟨Z1783,Z5441,Z1783,Z1783⟩,⟨(R u113 Z2613 113),Z6370,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,⟨Z1230,Z5064,Z1230,Z1230⟩,⟨Z1995,Z5591,Z1995,Z1995⟩,⟨Z2991,(R Z6855 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4363,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1391,(R Z5193 u20 20),Z1391,Z1391⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨Z3328,(R (R Z7460 u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,(R (R Z4659 u56 56) u120 120),Z972,Z972⟩,⟨(R u29 Z1565 29),(R Z5342 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z6118,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z291,Z3858,Z291,Z291⟩,⟨Z1140,(R Z4817 u8 8),Z1140,Z1140⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5471,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u113 Z2708 113),Z6450,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4210,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1260 29),Z5092,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2078 u103 103),(R (R Z5621 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u127 Z3044 127),Z7029,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z694,Z4426,Z694,Z694⟩,⟨Z1414,(R Z5214 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z5796,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3674,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1026,(R Z4754 u8 8),Z1026,Z1026⟩,⟨Z1627,(R Z5368 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3982 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1160,(R (R Z4841 u8 8) u103 103),Z1160,Z1160⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R Z2781 u120 120),Z6590,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z510,(R Z4265 u20 20),Z510,Z510⟩,⟨Z1329,(R Z5119 u103 103),Z1329,Z1329⟩,⟨(R (R Z2158 u34 34) u44 44),Z5661,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3183,Z7267,Z3183,Z3183⟩⟩,⟨⟨Z768,Z4469,Z768,Z768⟩,⟨(R u29 Z1468 29),(R Z5239 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R Z7642 u64 64),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7680,(R u1 Z4 1)⟩,⟨Z776,Z4479,Z776,Z776⟩,⟨(R u29 Z1474 29),(R Z5250 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5907,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u76 Z172 76),Z3682,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1032,(R (R Z4760 u8 8) u103 103),Z1032,Z1032⟩,⟨(R Z1632 u64 64),(R (R Z5382 u20 20) u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2531 49),Z6246,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,(R Z3991 u8 8),Z331,Z331⟩,⟨Z1172,(R Z4849 u8 8),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5527,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),Z6610,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z529,(R Z4278 u20 20),Z529,Z529⟩,⟨Z1342,Z5129,Z1342,Z1342⟩,⟨(R u108 Z2165 108),(R (R Z5676 u56 56) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3205 u125 125),Z7312,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7810,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4534,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5281 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2384 45),Z6006,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1756 98),Z5420,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2586 49),(R Z6326 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z389,(R (R (R Z4034 u8 8) u56 56) u120 120),Z389,Z389⟩,⟨Z1198,(R Z4884 u8 8),Z1198,Z1198⟩,⟨(R u98 Z1962 98),Z5566,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2942 u125 125),Z6694,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z550,Z4326,Z550,Z550⟩,⟨Z1368,(R Z5165 u103 103),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R Z5717 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3294 127),(R Z7431 u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3574,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z936,(R (R Z4607 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1531 93),(R Z5318 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6066,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z277,Z3793,Z277,Z277⟩,⟨Z1119,(R Z4803 u8 8),Z1119,Z1119⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5450 u56 56) u120 120),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,Z6390,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1239,(R Z5073 u20 20),Z1239,Z1239⟩,⟨Z2001,Z5599,Z2001,Z2001⟩,⟨(R Z2998 u124 124),(R Z6900 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,(R Z5198 u20 20),Z1401,Z1401⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5762 u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3339,(R (R Z7478 u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z4679 u56 56) u120 120),Z985,Z985⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5352 u20 20),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1146,(R Z4827 u8 8),Z1146,Z1146⟩,⟨(R u108 Z1852 108),(R Z5482 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2731 u125 125),Z6478,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u76 Z489 76),Z4231,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨(R u60 Z3067 60),Z7087,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4442,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1440,Z5223,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7702,(R u1 Z9 1)⟩,⟨Z793,(R (R Z4497 u56 56) u120 120),Z793,Z793⟩,⟨(R u29 Z1479 29),Z5256,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2339 45),Z5958,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3691,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1036,(R Z4766 u8 8),Z1036,Z1036⟩,⟨(R Z1653 u80 80),(R (R Z5391 u20 20) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,(R Z4001 u8 8),Z343,Z343⟩,⟨Z1180,(R Z4854 u8 8),Z1180,Z1180⟩,⟨(R Z1945 u34 34),(R Z5534 u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2810 u56 56),(R Z6626 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4294 u20 20),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨(R u108 (R u98 Z2176 98) 108),(R Z5685 u103 103),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R Z3209 u125 125),(R Z7399 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7844,(R u1 Z36 1)⟩,⟨Z920,Z4546,Z920,Z920⟩,⟨(R u29 Z1503 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6018,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z4786 u8 8) u20 20),Z1091,Z1091⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5432,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2590 49),(R Z6343 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z398,Z4122,Z398,Z398⟩,⟨Z1203,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1203,Z1203⟩,⟨(R u98 Z1968 98),Z5572,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u60 Z2959 60),(R Z6785 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,(R Z4338 u103 103),Z564,Z564⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z5723,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3317,(R Z7436 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z88,Z88⟩,⟨(R Z959 u20 20),(R Z4631 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1535 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2473 108),Z6086,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,⟨Z1127,(R Z4808 u8 8),Z1127,Z1127⟩,⟨(R (R Z1817 u97 97) u103 103),Z5457,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6418,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z455,(R Z4191 u20 20),Z455,Z455⟩,⟨(R Z1249 u120 120),(R (R Z5080 u20 20) u103 103),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2035,(R (R Z5604 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u60 Z3009 60),Z6951,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R Z5203 u20 20),Z1407,Z1407⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5772,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3355,(R (R Z7485 u64 64) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z4702,Z1017,Z1017⟩,⟨(R u93 Z1593 93),(R Z5358 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6162,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1151,(R Z4831 u8 8),Z1151,Z1151⟩,⟨(R u98 Z1857 98),(R (R Z5490 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2757 u56 56),Z6502,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4239 u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1311,Z5104,Z1311,Z1311⟩,⟨(R u109 Z2116 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7165,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z729,Z4450,Z729,Z729⟩,⟨(R u76 Z1445 76),Z5228,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2318 109),(R Z5823 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,Z7558,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7726 u64 64),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4507,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z5971 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3712,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1040,(R Z4771 u8 8),Z1040,Z1040⟩,⟨(R Z1657 u80 80),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6294 u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4007 u8 8),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1186,(R (R (R Z4864 u8 8) u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z1949 u34 34),(R Z5543 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u127 Z2831 127),Z6666,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u76 Z541 76),Z4313,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨Z2181,(R (R Z5694 u56 56) u120 120),Z2181,Z2181⟩,⟨(R u127 Z3245 127),(R (R Z7410 u64 64) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4567,Z926,Z926⟩,⟨(R u29 Z1507 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z264,Z3760,Z264,Z264⟩,⟨Z1102,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1102,Z1102⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6358,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4146,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5058,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1983,Z5587,Z1983,Z1983⟩,⟨Z2979,Z6798,Z2979,Z2979⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4354 u56 56) u120 120),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1385,Z5181,Z1385,Z1385⟩,⟨(R u108 Z2224 108),(R (R Z5734 u56 56) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3321,(R (R Z7443 u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4651,Z969,Z969⟩,⟨(R u29 Z1555 29),(R Z5333 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z6106,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨Z1135,(R Z4814 u8 8),Z1135,Z1135⟩,⟨Z1828,Z5464,Z1828,Z1828⟩,⟨(R (R Z2680 u120 120) u124 124),Z6438,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨(R Z1253 u120 120),(R Z5086 u20 20),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2071,Z5615,Z2071,Z2071⟩,⟨(R u127 Z3038 127),Z6987,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z685,Z4414,Z685,Z685⟩,⟨Z1411,Z5210,Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3368,Z7509,Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨Z1022,(R Z4751 u8 8),Z1022,Z1022⟩,⟨Z1617,(R (R Z5365 u20 20) u103 103),Z1617,Z1617⟩,⟨(R u113 Z2519 113),Z6186,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z317,Z3879,Z317,Z317⟩,⟨Z1155,(R Z4838 u8 8),Z1155,Z1155⟩,⟨(R u108 Z1861 108),(R (R Z5499 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2778,Z6578,Z2778,Z2778⟩⟩,⟨⟨Z502,(R Z4258 u20 20),Z502,Z502⟩,⟨Z1323,Z5109,Z1323,Z1323⟩,⟨Z2136,(R Z5655 u103 103),Z2136,Z2136⟩,⟨(R Z3180 u64 64),Z7239,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z748,(R (R Z4455 u56 56) u120 120),Z748,Z748⟩,⟨(R u76 Z1453 76),Z5235,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2326 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z7625,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7790 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),Z5275,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z5986,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z190,Z3718,Z190,Z190⟩,⟨(R u29 Z1056 29),(R Z4775 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5406 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6302 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,(R Z4023 u8 8),Z382,Z382⟩,⟨Z1194,(R Z4874 u8 8),Z1194,Z1194⟩,⟨(R u98 Z1956 98),(R (R Z5555 u56 56) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2927 113),Z6681,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4318,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1357,Z5158,Z1357,Z1357⟩,⟨Z2207,Z5710,Z2207,Z2207⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7422 u64 64) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4599,Z930,Z930⟩,⟨(R u93 Z1527 93),(R Z5313 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6046,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3765,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1111,(R Z4799 u8 8),Z1111,Z1111⟩,⟨Z1787,Z5443,Z1787,Z1787⟩,⟨(R u113 Z2614 113),Z6371,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4158 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1232,(R Z5065 u103 103),Z1232,Z1232⟩,⟨Z1996,Z5593,Z1996,Z1996⟩,⟨(R Z2993 u124 124),(R Z6862 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4370,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1393,(R Z5194 u20 20),Z1393,Z1393⟩,⟨(R u108 Z2269 108),(R (R Z5743 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3331,(R Z7462 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z4666,Z979,Z979⟩,⟨(R u29 Z1567 29),(R Z5345 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6122,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨Z1142,(R (R Z4818 u8 8) u103 103),Z1142,Z1142⟩,⟨(R u98 Z1847 98),Z5474,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2713 113),Z6458,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4219,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5623,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R Z7069 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z695,Z4427,Z695,Z695⟩,⟨(R u60 Z1417 60),Z5215,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3675,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1028,(R Z4755 u8 8),Z1028,Z1028⟩,⟨(R Z1628 u64 64),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z6214,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3983 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1161,(R Z4842 u8 8),Z1161,Z1161⟩,⟨(R u45 Z1873 45),(R (R Z5517 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u120 120),Z6594,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z512,(R Z4266 u20 20),Z512,Z512⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨(R Z2159 u44 44),(R (R Z5668 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3195,Z7285,Z3195,Z3195⟩⟩,⟨⟨(R Z771 u80 80),Z4470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z5240,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R Z7659 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7681 u64 64),(R u1 Z5 1)⟩,⟨Z780,Z4487,Z780,Z780⟩,⟨(R u29 Z1475 29),Z5251,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z5935,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z173,Z3684,Z173,Z173⟩,⟨Z1033,(R Z4761 u8 8),Z1033,Z1033⟩,⟨Z1643,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2549 113),Z6258,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,(R Z3994 u8 8),Z332,Z332⟩,⟨Z1175,(R Z4850 u8 8),Z1175,Z1175⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5528 u56 56) u120 120),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2787,Z6614,Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R Z4282 u20 20) u103 103),Z531,Z531⟩,⟨Z1343,(R Z5130 u103 103),Z1343,Z1343⟩,⟨(R u98 Z2171 98),Z5678,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3206 u125 125),(R Z7369 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7811 u64 64),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),Z4535,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6007,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z4782 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1757 98),Z5426,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2587 49),(R Z6330 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,(R (R (R Z4035 u8 8) u56 56) u120 120),Z391,Z391⟩,⟨Z1199,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1199,Z1199⟩,⟨(R u98 Z1963 98),Z5567,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2946,Z6702,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4327,Z551,Z551⟩,⟨Z1369,(R Z5166 u103 103),Z1369,Z1369⟩,⟨(R Z2213 u44 44),Z5718,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3300 127),(R Z7432 u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z953,Z4615,Z953,Z953⟩,⟨(R u93 Z1532 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6070,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1120,(R Z4804 u8 8),Z1120,Z1120⟩,⟨(R (R Z1813 u97 97) u103 103),Z5452,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6394,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4174 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,(R Z5074 u20 20),Z1241,Z1241⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨Z2999,(R Z6935 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4387,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,(R Z5199 u20 20),Z1402,Z1402⟩,⟨(R u108 Z2279 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,(R Z7480 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z4687,Z986,Z986⟩,⟨(R u93 Z1590 93),(R Z5353 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6150,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z297,Z3868,Z297,Z297⟩,⟨Z1147,(R Z4828 u8 8),Z1147,Z1147⟩,⟨(R u108 Z1853 108),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2734,Z6482,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4234,Z492,Z492⟩,⟨Z1304,(R (R Z5098 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7091,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4443,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1441,Z5224,Z1441,Z1441⟩,⟨(R u109 Z2314 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7709,(R u1 Z11 1)⟩,⟨(R (R Z798 u8 8) u12 12),(R (R Z4498 u56 56) u120 120),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u29 Z1483 29),Z5259,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3707,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1037,(R (R Z4768 u8 8) u20 20),Z1037,Z1037⟩,⟨Z1654,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2553 113),Z6278,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,(R Z4002 u8 8),Z347,Z347⟩,⟨Z1181,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1181,Z1181⟩,⟨(R Z1946 u34 34),Z5535,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2811 u56 56) u63 63),Z6654,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1348,Z5139,Z1348,Z1348⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5687,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u127 Z3242 127),(R Z7403 u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z7846,(R u1 Z37 1)⟩,⟨Z921,Z4547,Z921,Z921⟩,⟨(R u29 Z1504 29),(R Z5290 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6019,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨Z1095,(R (R Z4787 u8 8) u20 20),Z1095,Z1095⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5433,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2591 49),(R (R Z6346 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4126 u20 20),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4896 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z1969 98),(R (R Z5573 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u60 Z2962 60),(R Z6787 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4343,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1381,(R (R Z5174 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2219 108),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3318,(R Z7439 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1536 93),(R Z5325 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2478 108),Z6090,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z285,Z3818,Z285,Z285⟩,⟨Z1131,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1131,Z1131⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R Z2677 u120 120),Z6426,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R Z1250 u120 120),(R Z5082 u20 20),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨Z3015,Z6956,Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4403,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1408,Z1408⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z5775 u56 56) u120 120),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3357,(R (R Z7487 u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,Z4703,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2514 113),(R Z6166 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨Z1152,(R Z4833 u8 8),Z1152,Z1152⟩,⟨(R u108 (R u98 Z1858 98) 108),Z5492,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2768,Z6514,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z499 76),Z4246,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1315,Z5106,Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7207,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z731,Z4451,Z731,Z731⟩,⟨(R u76 Z1447 76),Z5230,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2319 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3430,Z7559,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7775 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z5974,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3713,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1041,(R Z4772 u8 8),Z1041,Z1041⟩,⟨(R Z1658 u80 80),(R Z5401 u20 20),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2557 113),(R Z6295 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4010 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1187,(R (R Z4868 u8 8) u103 103),Z1187,Z1187⟩,⟨(R Z1950 u34 34),(R (R Z5547 u56 56) u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6670 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4314,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1354,(R (R Z5144 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u98 Z2182 98),Z5696,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3246 127),(R Z7411 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z4583,Z927,Z927⟩,⟨(R u29 Z1508 29),Z5301,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6034,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1107,(R (R Z4794 u8 8) u20 20),Z1107,Z1107⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4147,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1228,Z5059,Z1228,Z1228⟩,⟨Z1984,Z5588,Z1984,Z1984⟩,⟨Z2989,(R Z6828 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4355 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1388,(R (R Z5183 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2225 108),Z5736,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3323,(R Z7453 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z970,Z4655,Z970,Z970⟩,⟨(R u29 Z1556 29),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R Z6110 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1137,(R Z4815 u8 8),Z1137,Z1137⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨Z2681,Z6442,Z2681,Z2681⟩⟩,⟨⟨Z477,Z4203,Z477,Z477⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z2074,Z5618,Z2074,Z2074⟩,⟨(R u127 Z3042 127),Z7011,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z686,Z4422,Z686,Z686⟩,⟨Z1412,Z5211,Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R Z5789 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3370,(R Z7511 u64 64),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1024,(R (R Z4752 u8 8) u20 20),Z1024,Z1024⟩,⟨Z1620,(R Z5366 u20 20),Z1620,Z1620⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6198,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨Z1157,(R Z4839 u8 8),Z1157,Z1157⟩,⟨(R u108 Z1862 108),Z5501,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2779,Z6582,Z2779,Z2779⟩⟩,⟨⟨Z503,(R Z4262 u20 20),Z503,Z503⟩,⟨Z1324,(R (R Z5111 u56 56) u120 120),Z1324,Z1324⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨(R Z3181 u64 64),Z7259,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨(R u76 Z1456 76),Z5236,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5839 u56 56) u120 120),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3455,Z7635,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7795 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4529,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5277 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z5994,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u29 Z1057 29),(R (R Z4776 u8 8) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u98 Z1749 98),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2577 49),(R Z6307 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z383,(R Z4030 u8 8),Z383,Z383⟩,⟨Z1195,(R (R Z4876 u8 8) u103 103),Z1195,Z1195⟩,⟨(R u98 Z1957 98),(R Z5560 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2928 113),Z6682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4319,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1358,Z5159,Z1358,Z1358⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7423 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3569,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z932,Z4602,Z932,Z932⟩,⟨(R u93 Z1528 93),(R Z5314 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u44 44),Z6050,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R Z273 u8 8),Z3767,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1112,(R Z4800 u8 8),Z1112,Z1112⟩,⟨Z1788,(R Z5446 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4159 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1233,Z5066,Z1233,Z1233⟩,⟨Z1998,(R (R Z5594 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2994 u124 124),(R Z6873 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4374,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1394,(R Z5195 u20 20),Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R (R Z5748 u56 56) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3333,(R Z7463 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4667,Z980,Z980⟩,⟨(R u93 Z1580 93),(R Z5347 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6126,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1143,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1143,Z1143⟩,⟨(R u98 Z1848 98),Z5475,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2714 113),Z6462,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4222 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1286 93),(R Z5094 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5626 u103 103),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),(R Z7070 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z696,Z4435,Z696,Z696⟩,⟨(R u60 Z1420 60),Z5216,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z5800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R Z7538 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3677,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1029,(R Z4756 u8 8),Z1029,Z1029⟩,⟨(R Z1629 u64 64),(R Z5371 u20 20),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2526 49),Z6218,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z3986 u8 8) u20 20),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1165,(R Z4844 u8 8),Z1165,Z1165⟩,⟨(R u45 Z1885 45),Z5522,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2783 u120 120),(R Z6598 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z524,(R Z4267 u20 20),Z524,Z524⟩,⟨Z1332,Z5121,Z1332,Z1332⟩,⟨(R Z2161 u34 34),(R Z5672 u103 103),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3196,(R Z7286 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z772 u80 80),Z4471,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3462,Z7662,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z7685,(R u1 Z7 1)⟩,⟨Z781,Z4491,Z781,Z781⟩,⟨(R u29 Z1476 29),Z5253,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z5939,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z174,Z3688,Z174,Z174⟩,⟨Z1034,(R Z4763 u8 8),Z1034,Z1034⟩,⟨Z1645,(R Z5388 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z6262,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,(R Z3998 u8 8),Z334,Z334⟩,⟨Z1177,(R (R Z4851 u8 8) u103 103),Z1177,Z1177⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2803,Z6618,Z2803,Z2803⟩⟩,⟨⟨(R Z533 u12 12),(R Z4286 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1344,Z5131,Z1344,Z1344⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z5680 u103 103),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R Z3207 u125 125),Z7390,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3533,Z7834,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z906 u20 20),(R (R Z4538 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),(R Z5285 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),Z6010,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5427 u56 56) u120 120),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2588 49),(R Z6331 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,(R Z4042 u8 8),Z392,Z392⟩,⟨Z1200,(R Z4887 u8 8),Z1200,Z1200⟩,⟨Z1966,(R (R Z5568 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u60 Z2947 60),(R Z6782 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z555,Z4330,Z555,Z555⟩,⟨Z1370,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1370,Z1370⟩,⟨(R Z2214 u44 44),Z5719,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3306,(R (R Z7433 u64 64) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3578,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z954,(R Z4627 u103 103),Z954,Z954⟩,⟨(R u93 Z1533 93),(R Z5321 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2466 108),Z6078,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨Z1122,(R (R Z4805 u8 8) u103 103),Z1122,Z1122⟩,⟨(R (R Z1814 u97 97) u103 103),Z5455,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2670,Z6402,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4175 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,(R Z5076 u20 20),Z1244,Z1244⟩,⟨Z2031,Z5602,Z2031,Z2031⟩,⟨(R u60 Z3003 60),(R Z6941 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,(R (R Z5200 u20 20) u103 103),Z1404,Z1404⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5766 u103 103),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3352,(R Z7481 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,(R (R Z4694 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1591 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6154,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z298,Z3873,Z298,Z298⟩,⟨Z1148,(R Z4829 u8 8),Z1148,Z1148⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z5486 u103 103),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨Z2743,Z6486,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z496 76),Z4235,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7142,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z722,Z4446,Z722,Z722⟩,⟨(R u76 Z1442 76),Z5226,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7544,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7724,(R u1 Z16 1)⟩,⟨(R (R Z802 u8 8) u12 12),(R (R Z4499 u56 56) u120 120),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u93 Z1484 93),(R Z5260 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z5966,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,⟨Z1038,(R Z4769 u8 8),Z1038,Z1038⟩,⟨(R Z1655 u80 80),(R (R Z5395 u20 20) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6286,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4003 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1183,(R Z4857 u8 8),Z1183,Z1183⟩,⟨(R Z1947 u34 34),(R (R Z5538 u56 56) u120 120),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6658,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4306 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1349,(R Z5140 u103 103),Z1349,Z1349⟩,⟨(R u108 Z2178 108),(R (R Z5689 u56 56) u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3243 127),(R Z7406 u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7847 u64 64),(R u1 Z38 1)⟩,⟨Z923,(R Z4558 u103 103),Z923,Z923⟩,⟨(R u29 Z1505 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6022,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1096,(R (R Z4788 u8 8) u20 20),Z1096,Z1096⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5434,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4134,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4899 u8 8) u56 56) u120 120),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1974,(R (R Z5577 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2965,(R Z6790 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z594 76),Z4346,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1383,Z5176,Z1383,Z1383⟩,⟨(R u108 Z2220 108),(R Z5730 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3319,(R Z7440 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3586,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z967,(R (R (R Z4635 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨Z1553,(R Z5330 u20 20),Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z6094,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1132,(R Z4811 u8 8),Z1132,Z1132⟩,⟨Z1824,(R (R Z5460 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2678 u124 124),Z6430,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z465,Z4195,Z465,Z465⟩,⟨(R Z1251 u120 120),(R Z5083 u20 20),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5610,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z3025 u63 63),Z6974,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z671,(R (R Z4405 u56 56) u120 120),Z671,Z671⟩,⟨Z1409,(R Z5206 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7493,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1020,(R (R Z4714 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5361 u20 20),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2515 113),Z6178,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,⟨Z1153,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1153,Z1153⟩,⟨(R u108 (R u98 Z1859 98) 108),(R (R Z5495 u56 56) u120 120),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2769,Z6526,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z500 76),Z4247,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1321,(R Z5107 u103 103),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z5653,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7235,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z746,(R (R Z4453 u56 56) u120 120),Z746,Z746⟩,⟨Z1450,(R (R Z5231 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R Z5826 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,(R Z7565 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7786 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4521 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z5978,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z186,Z3715,Z186,Z186⟩,⟨Z1042,(R Z4773 u8 8),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5403 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6298 u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4015 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1190,(R Z4869 u8 8),Z1190,Z1190⟩,⟨(R u98 Z1951 98),Z5549,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2893,Z6674,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z543 76),Z4315,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨Z2189,(R (R Z5698 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7418 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R Z4590 u103 103),Z928,Z928⟩,⟨(R u29 Z1509 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6038,Z2435,Z2435⟩⟩,⟨⟨(R Z268 u8 8),Z3763,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1108,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1772,(R (R Z5439 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2612 113),Z6369,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4151,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,Z5062,Z1229,Z1229⟩,⟨Z1987,(R Z5590 u103 103),Z1987,Z1987⟩,⟨Z2990,Z6836,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z605 76),Z4361,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1390,(R (R Z5188 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2235,(R (R Z5739 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3325,(R Z7455 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,(R (R Z4658 u56 56) u120 120),Z971,Z971⟩,⟨(R u29 Z1564 29),(R Z5340 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6114,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z290,Z3857,Z290,Z290⟩,⟨Z1138,(R Z4816 u8 8),Z1138,Z1138⟩,⟨(R u98 Z1845 98),(R (R Z5469 u56 56) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2682 49),(R Z6446 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨(R u29 Z1255 29),Z5091,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5619,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),(R Z7015 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z693,Z4423,Z693,Z693⟩,⟨Z1413,Z5213,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z7514,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3672,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1025,(R Z4753 u8 8),Z1025,Z1025⟩,⟨Z1623,(R Z5367 u20 20),Z1623,Z1623⟩,⟨Z2522,Z6202,Z2522,Z2522⟩⟩,⟨⟨(R Z321 u8 8),(R Z3978 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1158,(R Z4840 u8 8),Z1158,Z1158⟩,⟨(R u108 Z1864 108),(R (R Z5504 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2780,Z6586,Z2780,Z2780⟩⟩,⟨⟨Z505,(R Z4263 u20 20),Z505,Z505⟩,⟨Z1327,Z5115,Z1327,Z1327⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5659 u56 56) u120 120),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z3182 u64 64),Z7262,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z767,Z4463,Z767,Z767⟩,⟨(R Z1461 u124 124),Z5238,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨Z3456,Z7638,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R Z7807 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4530,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),Z5278,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z5995,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z4777 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1751 98),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2578 49),(R Z6315 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z385,(R Z4031 u8 8),Z385,Z385⟩,⟨Z1196,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1196,Z1196⟩,⟨Z1960,(R Z5561 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2933 113),Z6683,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4322,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1359,(R (R Z5161 u56 56) u120 120),Z1359,Z1359⟩,⟨(R Z2210 u44 44),(R (R Z5713 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7429 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,Z4603,Z933,Z933⟩,⟨(R u93 Z1529 93),(R Z5316 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6054,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z275,Z3773,Z275,Z275⟩,⟨Z1114,(R Z4801 u8 8),Z1114,Z1114⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6382,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4163,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,(R (R Z5069 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1999,Z5596,Z1999,Z1999⟩,⟨(R Z2995 u124 124),Z6875,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4378,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1395,(R Z5196 u20 20),Z1395,Z1395⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5757 u56 56) u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3335,(R Z7465 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,(R (R Z4677 u56 56) u120 120),Z983,Z983⟩,⟨(R u93 Z1581 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6134,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1144,(R Z4824 u8 8),Z1144,Z1144⟩,⟨(R u108 Z1849 108),(R (R Z5477 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2719 113),Z6470,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4223 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1287 93),Z5095,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5628 u56 56) u103 103) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3056 60),(R Z7077 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4438 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5218 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2307 45),(R (R Z5803 u56 56) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3385,Z7540,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3679,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1030,(R Z4757 u8 8),Z1030,Z1030⟩,⟨(R Z1630 u64 64),(R (R Z5374 u20 20) u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2527 49),Z6238,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,(R Z3989 u8 8),Z328,Z328⟩,⟨Z1167,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1167,Z1167⟩,⟨(R u45 Z1886 45),Z5525,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2784 u120 120),(R Z6599 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z525,(R Z4270 u20 20),Z525,Z525⟩,⟨Z1335,(R (R Z5123 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R Z2162 u34 34) u44 44),Z5673,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3197,(R Z7304 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),Z4474,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1472 29),Z5245,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3463,(R Z7666 u64 64),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37941 ok37941)
