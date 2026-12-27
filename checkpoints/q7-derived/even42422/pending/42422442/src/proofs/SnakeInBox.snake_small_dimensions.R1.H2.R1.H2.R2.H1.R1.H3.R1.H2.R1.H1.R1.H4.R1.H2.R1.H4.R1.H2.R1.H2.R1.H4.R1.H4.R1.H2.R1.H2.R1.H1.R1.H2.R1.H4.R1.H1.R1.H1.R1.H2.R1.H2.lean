import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212852977692) (lf 1107993268392067104) (lf 57349)) (node (lf 158331889221656) (lf 1135002773809905688) (lf 158331889221656) (lf 158331889221656)) (node (lf 117661100425350) (lf 138550679552054) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257833) (lf 138004682817646) (lf 15638257833) (lf 15638257833))) (node (node (lf 1188989885655097350) (lf 819741998096760862) (lf 134153707094064) (lf 1188989885655097350)) (node (lf 11745452171) (lf 1008901984511967260) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 7986896983) (lf 1107960283042938888) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 963865983540813870) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 138551351296030) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 972862741596012564) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178773) (lf 1071934784021987342) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 123158993141827) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 123158188621868) (lf 1466523) (lf 1466523)) (node (lf 1013431976714764496) (lf 1062940781927301158) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195205) (lf 8707836061681529323540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 954846689523949592) (lf 891803996690628644) (lf 1597579)) (node (lf 125905424130181) (lf 918839887301017624) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302231115) (lf 116561118134350) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 1044953871208480856) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 94569275613228) (lf 972886384317235268) (lf 42334217805837)) (node (lf 130304812884109) (lf 138551351279644) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632852) (lf 828747552983023628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974905) (lf 972886380290703368) (lf 974905) (lf 974905))) (node (node (lf 117108257235077) (lf 123157382455348) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 1008923974879068190) (lf 34638307581975) (lf 34638307581975)) (node (lf 778333) (lf 1130517865746268182) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 1044943974731415566) (lf 3408159) (lf 3408159))) (node (node (lf 84628054252200188107210760) (lf 123159664312387) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 138003205521456) (lf 1925351) (lf 1925351)) (node (lf 3244369) (lf 6789140491931134230550) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 1071965573972082724) (lf 10000343173)) (node (lf 100616656707719) (lf 123155503497240) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713566560397) (lf 138552827101256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960233) (lf 1099008061853302892) (lf 16040960233) (lf 16040960233))) (node (node (lf 1171471) (lf 783720896249823267) (lf 9076843027138708570180) (lf 1171471)) (node (lf 131404458746023) (lf 783718704742776862) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406036) (lf 85221680873486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 666609712812425228) (lf 2056427) (lf 2056427))) (node (node (lf 47832447000599) (lf 138550680248374) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 105565331456054) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 114359611818016) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 828743699054985236) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 6420178589958019465240) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1008906384169156660) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 1062958373777801238) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617434119) (lf 954870333855924252) (lf 8707745999584586399782) (lf 2617434119)) (node (lf 128105521160359) (lf 105564391833628) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806735) (lf 698140414741495816) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 7969660047360073564168) (lf 2007157) (lf 2007157))) (node (node (lf 14026907785) (lf 123156846370860) (lf 1108016363505369198) (lf 14026907785)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1071941932995690510) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 1044943974597197836) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 16913006755) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 116559507521614) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 1044916484390125588) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873428) (lf 92369177870360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412161093) (lf 1135024765921837108) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079)) (node (lf 3162479) (lf 1062939679260966944) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878296495538143256) (lf 129755660517408) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 810731501045317656) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 138553498976310) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 138005219688566) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325703) (lf 86866250981406) (lf 9002893914660080746552) (lf 92919001325703)) (node (lf 26941055131685) (lf 1008905283046899740) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 9002749773083725561864) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 83418980732527781374738436) (lf 138550142591022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 963857187447832606) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 1062934734143586324) (lf 5973385241) (lf 5973385241)) (node (lf 3211543) (lf 891802895702589454) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301641) (lf 117653516173379) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 138550008414252) (lf 2056347) (lf 2056347)) (node (lf 123709958062288) (lf 1130537658029604902) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342661) (lf 9076861015148939018260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 123158389784600) (lf 1098968476816900132) (lf 1089541)) (node (lf 8412526037914533249156) (lf 123158188458008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 123159530963028) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1071975468972752984) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537246859) (lf 98967322124340) (lf 1098987173883838532) (lf 10537246859)) (node (lf 1062952877763674252) (lf 123155771883548) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470319301) (lf 936833944040112140) (lf 134704470319301) (lf 134704470319301)) (node (lf 958553) (lf 1098987169857306632) (lf 958553) (lf 958553))) (node (node (lf 117110136348821) (lf 105565331415094) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 105564660367404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 1071941933532561430) (lf 778323) (lf 778323)) (node (lf 3522847) (lf 8781623034677966864398) (lf 3522847) (lf 3522847))) (node (node (lf 119307280507029) (lf 138552827994198) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 123158188638254) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 130852286480432) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 9076536757075279380502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 819744752848519196) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 127005875364007) (lf 1008923974476415000) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1008922878454431820) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723298000) (lf 1130538762238869612) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961448981879698046982) (lf 810742501865848876) (lf 1062963874557165648) (lf 9961448981879698046982)) (node (lf 1071952929991475342) (lf 123156577894430) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 85221681004558) (lf 1761367) (lf 1761367)) (node (lf 1139548160517701820) (lf 738667307118886924) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84022336846697872777953286) (lf 112163273834572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 112163072311372) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 130852286480416) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 972858889278324756) (lf 3375405) (lf 3375405))) (node (node (lf 1302683) (lf 711652308840333336) (lf 1302683) (lf 1302683)) (node (lf 12953567420) (lf 954868686199095348) (lf 12953567420) (lf 12953567420)) (node (lf 15906709733) (lf 1130537659237564472) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 8707836062781040951318) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 123155771842588) (lf 8707800042780114944038) (lf 13355786375)) (node (lf 128104447385737) (lf 138549740666908) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 747682759421771784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 6051207670890045292552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13959807116) (lf 138551552737324) (lf 9003074071839315427408) (lf 13959807116)) (node (lf 1482805) (lf 7527091324072197799966) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 698140415546802196) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 8707836057283482812428) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532423) (lf 112163272884296) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 16913268904) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 91269867372582) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 9076626827968315326484) (lf 3408183) (lf 3408183))) (node (node (lf 18144022421519) (lf 7527046284777389129752) (lf 18144022421519) (lf 18144022421519)) (node (lf 97926681079912863791333380) (lf 954868686333313078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (node (lf 3375481) (lf 1071947978161569824) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 819744752580083736) (lf 1107999865461932064) (lf 1335429)) (node (lf 10773132750418740527108) (lf 864791194214252568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 117660629778504) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613))) (node (node (lf 11342651529) (lf 89620801503262) (lf 1062958376059502648) (lf 11342651529)) (node (lf 59926403915789) (lf 7896026204447548293148) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 1098953083654111240) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117108257235091) (lf 107215270084660) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 1135019266887221278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 738675561106538518) (lf 123709622509721) (lf 123709622509721)) (node (lf 3424537) (lf 9002749776382260445198) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 16913031246) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094074909) (lf 138550008463404) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 138001057775664) (lf 827459) (lf 827459)) (node (lf 3440973) (lf 828744798566613014) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 734173611149213724) (lf 7674728330355460833316) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 963853888912949272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551661581) (lf 16913268928) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1130538760896692312) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 13087801512) (lf 8707800059272789360708) (lf 11610988677)) (node (lf 26941189316623) (lf 954848888547295260) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 1062934733606715404) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852466233) (lf 8707800026287440527368) (lf 7852466233) (lf 7852466233))) (node (node (lf 7822230218758660702340) (lf 100066497511478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 918829992770109486) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 90170355646496) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 7231799298206673846292) (lf 3178789) (lf 3178789))) (node (node (lf 101715094446217) (lf 5829873772398985314328) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 123156979843118) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 135250333057072) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 9076626829067826954262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 107215269888028) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 6346391615862070296604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886822541) (lf 123159664312398) (lf 130305886822541) (lf 130305886822541)) (node (lf 15973810384) (lf 1108016360619688046) (lf 15973810384) (lf 15973810384))) (node (node (lf 11745222795) (lf 107213927022636) (lf 1044953874094162008) (lf 11745222795)) (node (lf 167129056133164) (lf 7527046288075924013086) (lf 167129056133164) (lf 167129056133164)) (node (lf 12617996333166656897046) (lf 138001998004238) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3162371) (lf 1107962482066194444) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 116561320345684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719513) (lf 16913006760) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 90170355744804) (lf 6241820701) (lf 6241820701)) (node (lf 3178801) (lf 1098959680723746836) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 7895918115857467949080) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 954862082686779444) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 936856485035114564) (lf 16443613413) (lf 16443613413)) (node (lf 3178857) (lf 9003056025554968707094) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 138551552606236) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 1044928033423917192) (lf 7527046286976412385308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513254010252525640) (lf 882790748243132424) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135041812513980596) (lf 8707538817509052563464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675923) (lf 105564793757742) (lf 9076843038133824847960) (lf 1543675923)) (node (lf 64324987297813) (lf 1008906382692761630) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 85222083657748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 9076861010750892507148) (lf 3326217) (lf 3326217))) (node (node (lf 7895918115861830975622) (lf 15033983048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 810742495758942252) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 108862792491046) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035))) (node (node (lf 105014031999119) (lf 1135001674298261528) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289221) (lf 963870381587365942) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 138002669551696) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 134148203610144) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 83567716098072) (lf 1108013059601661984) (lf 1335431)) (node (lf 95119098552453) (lf 7896026202248525037592) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 954875284074168396) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484331) (lf 1098992668690514000) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 123155906060318) (lf 9076734934150581715000) (lf 11476770955)) (node (lf 130303739125925) (lf 105563585888284) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132995510293) (lf 85221546655756) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913369) (lf 7969876220142187741192) (lf 7986913369) (lf 7986913369))) (node (node (lf 86321931657349) (lf 98966985883700) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 138549068939294) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638552) (lf 882790749182656534) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3473693) (lf 7231952417295469838350) (lf 3473693) (lf 3473693))) (node (node (lf 48930482233353) (lf 123159530987604) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559197) (lf 1008905284254859310) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 16845946928) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 972859988789952534) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 107213659275292) (lf 936857585150722084) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7896125281440327368728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 15033024584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 1130534363923857512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758734477) (lf 15033761859) (lf 8707836088069808390212) (lf 13758734477)) (node (lf 34637770711055) (lf 1135023664799580188) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007206549) (lf 1107970729880502284) (lf 134705007206549) (lf 134705007206549)) (node (lf 7047159865) (lf 9003074032256896827400) (lf 7047159865) (lf 7047159865))) (node (node (lf 17044108140563) (lf 123157516566563) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 98967321378868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 107756703186971) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 8707538824106122330132) (lf 3309861) (lf 3309861))) (node (node (lf 828746454143238280) (lf 7895909108658213191704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1008922876441165870) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 108864000450616) (lf 7852597349) (lf 7852597349)) (node (lf 3490135) (lf 9076680872263355498518) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543577607) (lf 89620667285532) (lf 891813892429643814) (lf 1543577607)) (node (lf 101716168335525) (lf 1008893188418813980) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 698134917183275016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 8707502788712033533960) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 107213927071788) (lf 1062977068696698984) (lf 783713206178758790)) (node (lf 3691421747) (lf 7822203200455068467230) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1130522263255973902) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 9002749775282748817420) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301511) (lf 15033958435) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 117659019165768) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 138001998184484) (lf 16980386013) (lf 16980386013)) (node (lf 3309873) (lf 8707601874500905631764) (lf 3309873) (lf 3309873))) (node (node (lf 85837127663781805736280076) (lf 783718704340123672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1008918478797242420) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813)) (node (lf 3342697) (lf 90163174998048) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188963496369373188) (lf 783715955963707422) (lf 108864805044272) (lf 1188963496369373188)) (node (lf 3154485291) (lf 1008900885000323100) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 972852292208558088) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 918829986595848227) (lf 9076897090125446414440) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 105563720106014) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603593) (lf 108862054236180) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 9076473702282449567758) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 112163272900684) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 972868789379727398) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 1098987170662613012) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459918) (lf 7527055291976643887128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 1008918478931460150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 138004280164456) (lf 16577781927) (lf 16577781927)) (node (lf 3441023) (lf 936856480001851424) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90117) (lf 734173610880778264) (lf 114362497499168) (lf 90117)) (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 126457193447558) (lf 1008922876978036790) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241449) (lf 134153707413620) (lf 15638241449) (lf 15638241449))) (node (node (lf 1188989885655097348) (lf 105564056305694) (lf 1071975465952673840) (lf 1188989885655097348)) (node (lf 15772016811) (lf 864790094971043868) (lf 15772016811) (lf 15772016811)) (node (lf 7718215763) (lf 1130531058946473992) (lf 7718215763) (lf 7718215763)) (node (lf 7986667575) (lf 891802895299936264) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 123156979802158) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 918821190503039006) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 1130522263658627092) (lf 5973401625) (lf 5973401625)) (node (lf 3195157) (lf 1107963581577822222) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768329) (lf 123158994116684) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056371) (lf 138551351410732) (lf 2056371) (lf 2056371)) (node (lf 1013431976714764496) (lf 1071947981182058534) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227973) (lf 8707908119275567382548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 963853888912908312) (lf 7674593222366639472676) (lf 1335443)) (node (lf 6641602578041397330052) (lf 105563317452824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 117660629778510) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1130531064315183192) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997285959254020) (lf 107213927809068) (lf 1044943978355294276) (lf 9887652997285959254020)) (node (lf 846771849111306380) (lf 918820090991411228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974708232082422267924) (lf 882790748511567884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815065) (lf 1044943974328762376) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136316053) (lf 123158390014004) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 1135024764445442078) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 1044920335768289302) (lf 761939) (lf 761939)) (node (lf 3440927) (lf 1062958373240930318) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107194376) (lf 123159665205334) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 1008906383766503470) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 127553751547952) (lf 1990887) (lf 1990887)) (node (lf 3342673) (lf 891802896239460374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 810737553593761820) (lf 1098987171736354852) (lf 11074084997)) (node (lf 127005875314855) (lf 138548666286104) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 16913268808) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960209) (lf 1130537662727225452) (lf 16040960209) (lf 16040960209))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 9076861041537218084932) (lf 25840603750411)) (node (lf 131403384938639) (lf 105564391850014) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 738675560569667598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1139548161054703836) (lf 7231790286609372577804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 30238650327059) (lf 12885491779) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 100066833006646) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 127553751547936) (lf 2056403) (lf 2056403)) (node (lf 3260711) (lf 882786895388737556) (lf 3260711) (lf 3260711))) (node (node (lf 237595) (lf 6641539518842936737816) (lf 237595) (lf 237595)) (node (lf 864796144030826654) (lf 105565196451892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549)) (node (lf 3473755) (lf 1107994370051588118) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 963859940924637212) (lf 936857585284939814) (lf 9597689991)) (node (lf 128104447402121) (lf 92369446305820) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 1130485978969063432) (lf 61028197556239) (lf 61028197556239)) (node (lf 7852433461) (lf 8707529810309797806088) (lf 7852433461) (lf 7852433461))) (node (node (lf 9530605704) (lf 123156845584428) (lf 8560262142076933308496) (lf 9530605704)) (node (lf 16308953267) (lf 1008905283181117470) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 1130534357884059662) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 1062958373106712588) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 16913006659) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495894168) (lf 123159530766420) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353229) (lf 1062939682415673380) (lf 16980353229) (lf 16980353229)) (node (lf 3506485) (lf 1062930883168043028) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873420) (lf 123156577845272) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734143692805) (lf 138553498959924) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1098968476816801824) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 783715955561054232) (lf 135253218738208) (lf 1106053)) (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 112163071557704) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 972891879123910736) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 107212987498526) (lf 936857586492899384) (lf 10268778629)) (node (lf 26941055082509) (lf 1135006072613273628) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259766) (lf 891803994811580424) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 83418980840614172431630340) (lf 819754099167117364) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 123155906101278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973286937) (lf 1071941933398343700) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 7674584203072756809742) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 15033024579) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 918828887218683948) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709823844560) (lf 1107976778201088038) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457353) (lf 9076870022348193775636) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 138549405089816) (lf 891813892295426084) (lf 872488965)) (node (lf 8412526040113556504708) (lf 138551351246872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 138552693751892) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1130534362850115672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 100066833752118) (lf 1107994373138595908) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 138548934672412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 972862741059141644) (lf 117112149942421) (lf 117112149942421)) (node (lf 958521) (lf 1107994369112064008) (lf 958521) (lf 958521))) (node (node (lf 6641530511650192507012) (lf 105565330628662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 918828893258481708) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 1130534358420930582) (lf 778267) (lf 778267)) (node (lf 3178785) (lf 9076861011850404134926) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462601) (lf 16913268899) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 138551351427118) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 134150821412912) (lf 1925315) (lf 1925315)) (node (lf 3473749) (lf 891803995751104534) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 819740898585133084) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 127005338427527) (lf 1135024764042788888) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306155323533) (lf 1135023668020805708) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973843176) (lf 1099009161364930670) (lf 15973843176) (lf 15973843176))) (node (node (lf 9961593105863866925062) (lf 107215270019116) (lf 1071971073811923024) (lf 9961593105863866925062)) (node (lf 1071961176664260750) (lf 138549740683294) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 1130504671069667342) (lf 65426915254295) (lf 65426915254295)) (node (lf 9335178535360133824700) (lf 76969035431948) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 84023517438318590189256710) (lf 12885540931) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974313) (lf 116561118822484) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 135250333057056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457325) (lf 1044916484389994516) (lf 3457325) (lf 3457325))) (node (node (lf 1269907) (lf 7526983234382605828120) (lf 1269907) (lf 1269907)) (node (lf 12953567416) (lf 123158188687412) (lf 12953567416) (lf 12953567416)) (node (lf 16443580645) (lf 1130538758749208632) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 9002983967960930648086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 123158389817372) (lf 8707836071577133973542) (lf 10134610055)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920488879339945998) (lf 1130494775062216712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 675614714117668872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13959807112) (lf 810743601377476654) (lf 9076861048134287851600) (lf 13959807112)) (node (lf 31339638464533) (lf 819741998834958366) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 738675560972320788) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 8707908114877520871436) (lf 3227913) (lf 3227913))) (node (node (lf 118209782210711) (lf 116553870278723) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 6641611587432091074604) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054863) (lf 1130504672680280102) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 891820488291549204) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614550798358) (lf 774702704026288152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926681115941660810297348) (lf 963875885588070454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1107993270875504708) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 1107976775717404704) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 105564056256536) (lf 1062968266563715104) (lf 1597573)) (node (lf 10773348923200854310916) (lf 819738699897421848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 15033958472) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639370194860933164) (lf 1062963871671484496) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 756688309476966532) (lf 954849988058832926) (lf 1071965575314260024) (lf 756688309476966532)) (node (lf 90671650296583557193433100) (lf 1008906382558543900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734814781461) (lf 698136016963354636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 891813890416377864) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 98960878886964) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 954849988058923038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493337) (lf 747682760361295894) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 9076536752677232869390) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 963886874261880899) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 1008922876306948140) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 107762541953072) (lf 843843) (lf 843843)) (node (lf 3457357) (lf 882787994900365334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 711654507528044572) (lf 7969876235535350530084) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 123155503448088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 100344827939109294114947140) (lf 954875276826345544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960527) (lf 1062977065811017832) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758472325) (lf 112163273637964) (lf 8781587035567761784900) (lf 13758472325)) (node (lf 61026184060967) (lf 963856087936253980) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771093) (lf 1071941932861472780) (lf 134704738771093) (lf 134704738771093)) (node (lf 860249) (lf 8781587002582412951560) (lf 860249) (lf 860249))) (node (node (lf 7822230220957683957892) (lf 954863182198366262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 95668786544686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 91269867290656) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 891795199523733524) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 864776900562878488) (lf 119307280490633) (lf 119307280490633)) (node (lf 516143) (lf 138550142631982) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 138005219033136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408215) (lf 891820488425766934) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 85766739353628) (lf 8707908128071660404772) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 6715326497336932417564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 138552827101262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15839592656) (lf 1130538762373087342) (lf 15839592656) (lf 15839592656))) (node (node (lf 10671480967) (lf 918828892922937388) (lf 1062968272603676760) (lf 10671480967)) (node (lf 20401496110) (lf 7822194193255813709854) (lf 20401496110) (lf 20401496110)) (node (lf 103367511432038939215151126) (lf 936833944174329870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 891802895568371724) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301523) (lf 117660630409302) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107875993) (lf 112161460944968) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241755165) (lf 828752501791981604) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 1107966880112705556) (lf 3211569) (lf 3211569))) (node (node (lf 85835946946058649289785356) (lf 1008893188150378520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 123157382496308) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130517868833275972) (lf 15906676933) (lf 15906676933)) (node (lf 3211625) (lf 9076861016248450646038) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 92369916772382) (lf 9076861025044543668262) (lf 13355901063)) (node (lf 1044936279962468488) (lf 774704903049543708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184723389923404) (lf 1130511267736879112) (lf 184723389923404) (lf 184723389923404)) (node (lf 1135041812513849524) (lf 738665108095631368) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659219) (lf 107215270035502) (lf 9076861052532334362712) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1135007172259135518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 137998641790996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 666610812324053006) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551489900690) (lf 16912023619) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 7527082324569524437036) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 138001998200870) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 936857584076980244) (lf 3391803) (lf 3391803))) (node (node (lf 855771350710796430) (lf 6715398552731947221016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839618) (lf 123157516714038) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 118760544624728) (lf 16040911047) (lf 16040911047)) (node (lf 3359103) (lf 135247849455648) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 918817891968114712) (lf 1108015258624950304) (lf 1597575)) (node (lf 125905692598437) (lf 1008906382290108440) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 963882483328925772) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 1130537660848177232) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 123158389833758) (lf 9076770962947600744504) (lf 13624254603)) (node (lf 130303739125901) (lf 954868684588482588) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 8560172030501967134728) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339658901) (lf 954862082686738484) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 7896161313535881281566) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374647448) (lf 108862054252566) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490077) (lf 9002893891570336563214) (lf 3490077) (lf 3490077))) (node (node (lf 48932092911641) (lf 138552693514324) (lf 48932092911641) (lf 48932092911641)) (node (lf 16980123837) (lf 864791195690647598) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 114359611818032) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 1062931982679539734) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 774708756574732316) (lf 972886382169751588) (lf 4630683653)) (node (lf 100617059377319) (lf 1135019266484568088) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114897932) (lf 16912072776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1130537662458789992) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 15033983144) (lf 9002983993249698086980) (lf 112710479093893)) (node (lf 61026049777679) (lf 1135024764311224348) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 698139315632504846) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872483031964266987576) (lf 9076861008551869251592) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 17044108140551) (lf 123157517459510) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651826838) (lf 954862088324022324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 107762541953056) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 738671705165398036) (lf 3326245) (lf 3326245))) (node (node (lf 972861642219094152) (lf 1008892088638734360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 138553498910766) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 138001998348344) (lf 7047258181) (lf 7047258181)) (node (lf 3539287) (lf 936857584211197974) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 85767142006812) (lf 7969822193439333613606) (lf 2617319431)) (node (lf 92919941079177) (lf 774711505353801756) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 698136016694919176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 5534689829625983565832) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722761) (lf 954857684640227372) (lf 1099005865715728488) (lf 9597722761)) (node (lf 12282405043) (lf 1008901984646184990) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 1044920335231418382) (lf 135804250415315) (lf 135804250415315)) (node (lf 3350935) (lf 9002758782482003574796) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 15033958563) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288604825) (lf 15033761864) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 936838892849070116) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 9002749779680795328532) (lf 3375413) (lf 3375413))) (node (node (lf 85837127663780156267462668) (lf 810740302104395800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 138550545334324) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845)) (node (lf 3195245) (lf 882795691481792544) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740205143286557491204) (lf 810737553727979550) (lf 114362497499184) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 1135001674566696988) (lf 11745468587) (lf 11745468587)) (node (lf 15101206733) (lf 1130517864806744072) (lf 15101206733) (lf 15101206733)) (node (lf 974935) (lf 1062924286098145288) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 954868684722700318) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 138001998053396) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 738668406630514702) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 954875276826345539) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 1008906383632285740) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130522264866586662) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1107994369917370388) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140077751713934) (lf 783709903281045528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 1135019268497834038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 129755660902508) (lf 15503777959) (lf 15503777959)) (node (lf 3473791) (lf 972885277557686304) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 92369916723224) (lf 118760544075808) (lf 155653)) (node (lf 319523) (lf 864790094702608408) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1008923976489680950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 138005085470836) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268778631) (lf 105563720015902) (lf 1108015258624950320) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 1062934733338279944) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 7674584199774221926408) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801155093) (lf 123158389964846) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 86866653675550) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 1044920335634071572) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 6789140487533087719438) (lf 3277077) (lf 3277077))) (node (node (lf 31338296188951) (lf 138552155930691) (lf 31338296188951) (lf 31338296188951)) (node (lf 1400987) (lf 918828887084433452) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260741) (lf 9003056024455457079316) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 123156242300952) (lf 108862657396772) (lf 1597587)) (node (lf 8412526040113757855906) (lf 954868684320047128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 15033958478) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1062968269717995608) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797112474035109892) (lf 95668787241006) (lf 1062958376864809028) (lf 9887797112474035109892)) (node (lf 1062952877763674276) (lf 85767142047772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400518164) (lf 108862054170636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815033) (lf 1062958372838277128) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339626117) (lf 138550546030644) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 138553498779678) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 1130531059885998102) (lf 761931) (lf 761931)) (node (lf 3473695) (lf 1071965572495687694) (lf 3473695) (lf 3473695))) (node (node (lf 84122774184073) (lf 138552827732054) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 1135007173332877358) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 138004279394352) (lf 1892547) (lf 1892547)) (node (lf 3375445) (lf 7674584207470803320854) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 810733699330375708) (lf 1107994370991112228) (lf 13221568645)) (node (lf 127004935774343) (lf 1008922874964770840) (lf 127004935774343) (lf 127004935774343)) (node (lf 121510062301381) (lf 138552155947084) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927441) (lf 1108015258624950299) (lf 16040927441) (lf 16040927441))) (node (node (lf 43432789794827) (lf 783720897659125804) (lf 972891882009591888) (lf 43432789794827)) (node (lf 855780147877691534) (lf 92369580523550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054703804) (lf 891794099475218444) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 30238650327047) (lf 13087801416) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655833) (lf 963870387090407478) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 138004279394336) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 108861583523860) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 6715326495137909162008) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 918839889180065844) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 1071957876786708536) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 8707800033984021921814) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 972886382303969318) (lf 10134560903)) (node (lf 101716168319113) (lf 954855490448949276) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879407095882) (lf 85221278220296) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104664576213) (lf 9002677715489687502856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114358739894408) (lf 123158389948460) (lf 8707836094666878156880) (lf 114358739894408)) (node (lf 16308920467) (lf 1135006072747491358) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1107970730014720014) (lf 135804116164807) (lf 135804116164807)) (node (lf 3383707) (lf 1098987170125742092) (lf 3383707) (lf 3383707))) (node (node (lf 118208171532435) (lf 16913031360) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845361676440) (lf 138552693555284) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 1098959680723877908) (lf 3522869) (lf 3522869))) (node (node (lf 8117414155484147122316) (lf 138549740634136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 105565330669622) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 1107975676205760544) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1062963868517138464) (lf 1138821)) (node (lf 1466531) (lf 1008905282778464280) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 12885540936) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1130522267685158992) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 918821190502998046) (lf 972886383511928888) (lf 11342520453)) (node (lf 59926672416805) (lf 819740898920677404) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 8707610875103090622472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86321931657363) (lf 105565197197364) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 138549068890142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 1130534358286712852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375385) (lf 7969732108252646506510) (lf 3375385) (lf 3375385))) (node (node (lf 18143619751945) (lf 16912769102) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3375437) (lf 9076897043945958047764) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 138548666195992) (lf 7674674287159932289060) (lf 1409359877)) (node (lf 1368103) (lf 83568118792216) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 123159665180758) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1130537661385048152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 12886278307) (lf 7969930296323065118788) (lf 13758472331)) (node (lf 1062952877763625100) (lf 918820091125661724) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510599237829) (lf 1044920335097200652) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852597337) (lf 7969930263337716285448) (lf 7852597337) (lf 7852597337))) (node (node (lf 7822122132367603810436) (lf 100060390514742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 123156846411820) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 1130537656955863062) (lf 680011) (lf 680011)) (node (lf 3244321) (lf 9076870019049658892302) (lf 3244321) (lf 3244321))) (node (node (lf 119307280507017) (lf 16913268803) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 954858784151896110) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 138005084799024) (lf 1925283) (lf 1925283)) (node (lf 3490133) (lf 9076545764274534137878) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 105564056289308) (lf 9002947946860493013028) (lf 11074183301)) (node (lf 127005875298439) (lf 138553498730520) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306960629957) (lf 1135024767532449868) (lf 130306960629957) (lf 130306960629957)) (node (lf 130857723298000) (lf 1130537662861443182) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961593105864873598982) (lf 94568939323436) (lf 1098992671576195152) (lf 9961593105864873598982)) (node (lf 1071961176664227982) (lf 6641602572536254922782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 882790748645785614) (lf 65426781003799) (lf 65426781003799)) (node (lf 974959) (lf 972854491231813644) (lf 974959) (lf 974959))) (node (node (lf 84023517546404981246148614) (lf 13087801422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 117660630450262) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 138005219033120) (lf 1810525) (lf 1810525)) (node (lf 3506477) (lf 1062930883167911956) (lf 3506477) (lf 3506477))) (node (node (lf 1269899) (lf 711652309242986520) (lf 1269899) (lf 1269899)) (node (lf 12953551032) (lf 138551351476276) (lf 12953551032) (lf 12953551032)) (node (lf 15638241477) (lf 108864805756996) (lf 15638241477) (lf 15638241477)) (node (lf 3309923) (lf 9076770944255903072278) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 138549405122588) (lf 8781623047872106397734) (lf 11208351879)) (node (lf 828755251310133384) (lf 6715389547731715719196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 85221278351368) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 891795198718427144) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13959790728) (lf 819750800632234030) (lf 9076897076931306881104) (lf 13959790728)) (node (lf 64325255864357) (lf 7822239229252087496734) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 747682760227078164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 9003056020057410568204) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145159) (lf 117653516124227) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 882796796832153638) (lf 778327) (lf 778327)) (node (lf 3506487) (lf 7969876226739257507860) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614550798350) (lf 7895981166252251250712) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97926681115943859833552900) (lf 123158188703798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1130538759554515012) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 129749620228128) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 105563317362712) (lf 1108004263508508704) (lf 1138823)) (node (lf 10773348927598900822020) (lf 7527091320773662916632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 16913006664) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429720636300764741676) (lf 1071971070926241872) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 963857187447791646) (lf 1107994372333289528) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 105563585839132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 974965) (lf 891820487486242824) (lf 974965) (lf 974965))) (node (node (lf 117108525670547) (lf 107214463893556) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 963857187447881758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 85222217875478) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391773) (lf 7969741115451901263886) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 123159530725460) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 138553498894380) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 138001863180336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539277) (lf 108861717741590) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483134469) (lf 92369916755996) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 138548666236952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344237589254090412032012) (lf 138552155930696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 1130533264412213352) (lf 7449927759) (lf 7449927759))) (node (node (lf 11611119757) (lf 117659019796566) (lf 9076734940747651481668) (lf 11611119757)) (node (lf 61026184060943) (lf 138548934721564) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206597) (lf 1098963530625744908) (lf 134705007206597) (lf 134705007206597)) (node (lf 860217) (lf 8560262102494514708488) (lf 860217) (lf 860217))) (node (node (lf 7822230220957885309060) (lf 963870386754863158) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 123156980629550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 137999849668640) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 7674521155976508391444) (lf 3227941) (lf 3227941))) (node (node (lf 119309428007061) (lf 702645109585575960) (lf 119309428007061) (lf 119309428007061)) (node (lf 516127) (lf 1008918478394589230) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 8707745990788493377558) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 918820090991370268) (lf 9076861023945032040484) (lf 1105927)) (node (lf 8486322021408760414342) (lf 711654507863588892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117504253868195217548) (lf 16913268814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 918841537910636588) (lf 1071975471858434136) (lf 11745222791)) (node (lf 20401496108) (lf 1008900885134540830) (lf 20401496108) (lf 20401496108)) (node (lf 12618104422856315822102) (lf 1130517865209397262) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 117660629778499) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 11274928200) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 882795697320525860) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 891802896105242644) (lf 3244337) (lf 3244337))) (node (node (lf 85837127537679366701088780) (lf 1134993977716752408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 138550545285172) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 972885277557686299) (lf 15906676901) (lf 15906676901)) (node (lf 3228009) (lf 9076870023447705403414) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 108863999639600) (lf 13356032135)) (node (lf 1044936279962452104) (lf 7822194192156302082076) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184723389923400) (lf 108862054137864) (lf 184723389923400) (lf 184723389923400)) (node (lf 1103514964915290292) (lf 74770012176392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 95668450951214) (lf 9076897081329353392216) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 105563720056862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 828747553519894548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 9002677718788222386190) (lf 3195149) (lf 3195149))) (node (node (lf 7896026202252887867526) (lf 112161125417036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 1008905284120641580) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 936839992360697894) (lf 778271) (lf 778271)) (node (lf 3440955) (lf 972886381096009748) (lf 3440955) (lf 3440955))) (node (node (lf 999886538786652302) (lf 864786796167675928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 954875284410613892) (lf 138550679502902) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 138003206422616) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 1107986671322202144) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 918841536568459288) (lf 1108016358136594464) (lf 1204363)) (node (lf 99517145063557) (lf 1135007171856482328) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098593320968) (lf 123158994092108) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139104127639757) (lf 1107999867945271376) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 138549405138974) (lf 9076861034940148318264) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 963875883843239964) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 747682759690207244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974953) (lf 8707745983091911983112) (lf 974953) (lf 974953))) (node (node (lf 117108525703317) (lf 963869287243235380) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 1008922875367424030) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687640) (lf 138001998069782) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522845) (lf 9076680867865308987406) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846089) (lf 138552692867139) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 819750794525327406) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 138002668585008) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 1071939182068498454) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 878296495806578716) (lf 1044943976207810596) (lf 4630814725)) (node (lf 96218610196615) (lf 954846689524039704) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082885) (lf 123159530078280) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1130538761970434152) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 16912810147) (lf 9076770969544670511172) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 138553498763292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406084) (lf 698140415144149006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 9076870015751124008968) (lf 2072827) (lf 2072827))) (node (node (lf 30238650343447) (lf 123157516673078) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 123157383282740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 13288824864) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 747678904554356756) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667668) (lf 1134992878205108248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 864791196093300788) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 972886381230227478) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543626759) (lf 954852741669879836) (lf 9076626837863919976486) (lf 1543626759)) (node (lf 128104447402149) (lf 783718704608559132) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 1130481580922486792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 666607513789169672) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026924173) (lf 963864889196724268) (lf 1108013064970485864) (lf 14026924173)) (node (lf 12148170899) (lf 6715425577628246376478) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130531059349127182) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 1098955282677366796) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 15033958467) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992488) (lf 16912810056) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14832804045) (lf 1130517866685792292) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 9002758786880050085908) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 819747501359153176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 1008922876843819060) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3244397) (lf 108862657298464) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188989884648439812) (lf 810734798842003486) (lf 118760544075824) (lf 1188989884648439812)) (node (lf 11611234443) (lf 783712101901647900) (lf 11611234443) (lf 11611234443)) (node (lf 1712333) (lf 972862740790706184) (lf 1712333) (lf 1712333)) (node (lf 974903) (lf 1071931485487104008) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 918829986596020270) (lf 9076897092324469669996) (lf 1220629)) (node (lf 134702322573477) (lf 963875883977457694) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 936833944576983060) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 747675606019473422) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 963882476215304259) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 105564659580972) (lf 2056383) (lf 2056383)) (node (lf 123710025179345) (lf 1044926383417786406) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 8707800032884510294036) (lf 3547567) (lf 3547567))) (node (node (lf 18144022470681) (lf 7895990173451506008088) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023044231) (lf 963870381587415094) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 138004548599916) (lf 1908841) (lf 1908841)) (node (lf 3506559) (lf 1062957271447273504) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155659) (lf 774708756306296856) (lf 127556637229088) (lf 155659)) (node (lf 1351843) (lf 810731500642664472) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 1135024766056054838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 135253219041398) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520455) (lf 107215269904414) (lf 891820490707468344) (lf 11342520455)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 8707601867903835865096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801187861) (lf 138550143377454) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 954849988058873886) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972287513) (lf 1130531059751780372) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 7231862345302922264590) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 116553870327875) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056363) (lf 123156845625388) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 1098969578946330662) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293509) (lf 9076843000750429503508) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 123155503407128) (lf 936838887815643172) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 963875883574804504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053954476615417994) (lf 16913006670) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484269) (lf 1130533263338471512) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270128132100) (lf 107214062026798) (lf 1071965576119566404) (lf 9887797121270128132100)) (node (lf 1062944631225090188) (lf 954848888547246108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 138001997987852) (lf 119311307530437) (lf 119311307530437)) (node (lf 958569) (lf 1071965572093034504) (lf 958569) (lf 958569))) (node (node (lf 117108525670533) (lf 138551552802868) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 783720904437121068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 1062934734277804054) (lf 761883) (lf 761883)) (node (lf 3490079) (lf 8707836058382994440206) (lf 3490079) (lf 3490079))) (node (node (lf 101715094462613) (lf 138552827101251) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 105564793798702) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 129752774836272) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 9002749780780306956310) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 878300893853155356) (lf 7969930278730879074340) (lf 10000375941)) (node (lf 100617059360903) (lf 1135023664531144728) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323589) (lf 7896161338824648720460) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 1108015261108060268) (lf 15906709713) (lf 15906709713))) (node (node (lf 43433863667727) (lf 878297596391964716) (lf 1044949476047650896) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 954855490583167006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 1130494775464869902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1139548161054572732) (lf 8707529812508821061644) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 47832447049751) (lf 112163071557699) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 123157517500470) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 129752774836256) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 936830091722489876) (lf 3326247) (lf 3326247))) (node (node (lf 1286299) (lf 864778000074522648) (lf 1286299) (lf 1286299)) (node (lf 106115624304824) (lf 105565196501044) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 9002947939163911618582) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 123156242333724) (lf 1044943976342028326) (lf 11208302727)) (node (lf 128105521160357) (lf 123156577878044) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322848423588720623630) (lf 738675560167014408) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664576181) (lf 675614713043927048) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114358739894408) (lf 138550009159724) (lf 8707908152260916215888) (lf 114358739894408)) (node (lf 8929043885775664726162) (lf 819741998432305182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1130538755930636302) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 1107994369380499468) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488007) (lf 112155286896707) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 138552827773014) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 1107975678689460260) (lf 16980353181) (lf 16980353181)) (node (lf 3359031) (lf 7674674278363839266836) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 864785696656031768) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 918839889314283574) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631)) (node (lf 3252619) (lf 91262686642208) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 810737553325326360) (lf 1098992666072973344) (lf 1204357)) (node (lf 1351717) (lf 1135006072344838168) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 116561118134344) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325701) (lf 918841536971112478) (lf 1044943977549987896) (lf 92919001325701)) (node (lf 59926672416781) (lf 7822239228152575868956) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 1107970729612066824) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 108860778348552) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 105565196410932) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1008918477320847390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 85222217744406) (lf 119311441764505) (lf 119311441764505)) (node (lf 3408153) (lf 8560027918612425900046) (lf 3408153) (lf 3408153))) (node (node (lf 31338296188949) (lf 16912072771) (lf 31338296188949) (lf 31338296188949)) (node (lf 4094074925) (lf 1135019267826745388) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 101165472088112) (lf 876645) (lf 876645)) (node (lf 3391821) (lf 82466593570838) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 138551552573464) (lf 891820489365291044) (lf 2483101701)) (node (lf 30239724199943) (lf 954846689523990552) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162573) (lf 138552827969622) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 1108004263508508699) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537246853) (lf 12886278211) (lf 8560226106682844512324) (lf 10537246853)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 1130531059214909452) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597305) (lf 8560226073697495678984) (lf 7852597305) (lf 7852597305))) (node (node (lf 7822230220957885309074) (lf 107214598111286) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 95668786495534) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955020955674) (lf 1130538756467507222) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277089) (lf 675621310113693716) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007063) (lf 16913268931) (lf 119309428007063) (lf 119309428007063)) (node (lf 516151) (lf 963865983540854830) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 135247849455643) (lf 1990851) (lf 1990851)) (node (lf 3539285) (lf 1107967979624464406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 105563585798172) (lf 9076734923155465437220) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 756691609286066204) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121509793800333) (lf 138552692867150) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973843152) (lf 1108016358136594459) (lf 15973843152) (lf 15973843152))) (node (node (lf 10671480971) (lf 94562832375852) (lf 1107999870830952528) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 774706002158518302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856315822162) (lf 108862054187022) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720439936224313406) (lf 1062926485121400844) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 84023517546408279848181766) (lf 116561118134339) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719529) (lf 15033958568) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 747687708499165220) (lf 6241820749) (lf 6241820749)) (node (lf 3506479) (lf 1071938082556870676) (lf 3506479) (lf 3506479))) (node (node (lf 1286173) (lf 7822131139562495524888) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 918833285130944564) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 138001998446660) (lf 15638241445) (lf 15638241445)) (node (lf 3342691) (lf 8707908120375079010326) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 138548934631452) (lf 9076770953051996094502) (lf 13355835527)) (node (lf 1044936279962468516) (lf 864785696924467228) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523156041) (lf 1130504670667014152) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980628) (lf 7969669054559328321544) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1204243) (lf 105564794544174) (lf 9003056061838852423768) (lf 1204243)) (node (lf 64325255864341) (lf 7896026205547059920926) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 9003074034455920082956) (lf 3293449) (lf 3293449))) (node (node (lf 6715326495144419672198) (lf 15032975427) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1008901985585709100) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 3522871) (lf 8707745989688981749780) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572064459407374) (lf 1008900884731887640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 138551351492662) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 114362498113616) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 130849266073632) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 107215269855256) (lf 1099005860212703264) (lf 1204359)) (node (lf 99517413531813) (lf 819738700300075032) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 112163071574092) (lf 48933703852041) (lf 48933703852041)) (node (lf 1639370194458083372) (lf 1130534362313244752) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 9597722763) (lf 123156242350110) (lf 9002947957855609290808) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 918839887569453084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 698140415009931276) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913385) (lf 7674728314962298044424) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 123155906150430) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638552) (lf 1130504671606538262) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440925) (lf 972855590743572494) (lf 3440925) (lf 3440925))) (node (node (lf 31338296188937) (lf 123159530078275) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559213) (lf 7527082325669036064814) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 13288824880) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 936831191234117654) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 92369446264860) (lf 9002893903664964468772) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 918817892102406168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 117653516173384) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 1071984265065775208) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758603405) (lf 15033761955) (lf 8560262135479863541828) (lf 13758603405)) (node (lf 25841409253391) (lf 1008922875233206300) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330671253) (lf 1130537656284774412) (lf 121510330671253) (lf 121510330671253)) (node (lf 729145) (lf 8707908112678497615880) (lf 729145) (lf 729145))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 105565197238324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 10402267168) (lf 2056413) (lf 2056413)) (node (lf 3260709) (lf 7969669061156398088212) (lf 3260709) (lf 3260709))) (node (node (lf 119309428007049) (lf 702645109988229144) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 138550142681134) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437)) (node (lf 3473751) (lf 9002893895968383074326) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1006706695) (lf 918841536836894748) (lf 972868784883105830) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 711654508266242076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1135024768069320788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 8707493781512778776584) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 94568939372588) (lf 1108004268877463640) (lf 11745353871)) (node (lf 1466419) (lf 783713201413275678) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 972862741193359374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 8707601870102859120652) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 117660831973462) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 116559507521608) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 108862658273316) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 7674584206371291693076) (lf 3260721) (lf 3260721))) (node (node (lf 85837127663781805736280084) (lf 774711505085366296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 972885282054144068) (lf 16443547845) (lf 16443547845)) (node (lf 3309929) (lf 9076897045045469675542) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 878296495940796446) (lf 1107986671322202160) (lf 1122313)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 184723389907016) (lf 138001997955080) (lf 184723389907016) (lf 184723389907016)) (node (lf 1135041811574325428) (lf 108860778217480) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161191059) (lf 107214061240366) (lf 9076861061328427384936) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 918839887703670814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 882790749048438804) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 6051207674188580175886) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551489900678) (lf 112155421147203) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 864791195556429868) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130517866820010022) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 1044943975134068756) (lf 3506491) (lf 3506491))) (node (node (lf 999903581552459926) (lf 783709902878392344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 7822338321638029361206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 127556637646952) (lf 16577781959) (lf 16577781959)) (node (lf 3408255) (lf 108864805044256) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335435) (lf 89620398850072) (lf 1108019656671526944) (lf 1335435)) (node (lf 125906229469349) (lf 105563317403672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 138552156880972) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1130538760359821392) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 138549068849182) (lf 936857587298205764) (lf 1155085)) (node (lf 130303739076749) (lf 123158188490780) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 85221546786828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974937) (lf 936857583271673864) (lf 974937) (lf 974937))) (node (node (lf 99516071190661) (lf 123157383241780) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 1135023664933797918) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866671256) (lf 936833944711200790) (lf 123159866671256) (lf 123159866671256)) (node (lf 3359007) (lf 972886380693356558) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252200188107210772) (lf 138552693776468) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 819750794927980590) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 118757658394672) (lf 1876131) (lf 1876131)) (node (lf 3178833) (lf 1107967979624333334) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 1062958374717325348) (lf 9463472261)) (node (lf 127005338443943) (lf 963853888912998424) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871749) (lf 138552692867144) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 16913031336) (lf 8707908145663846449220) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 774711505488019486) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 1130485979371716622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 9002650696090946486284) (lf 2056435) (lf 2056435))) (node (node (lf 47830836387863) (lf 123158390030390) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 138550546071604) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 16845946912) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 81367081943060) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850667656) (lf 6346391613663047041048) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 1044943975268286486) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 954848888547205148) (lf 891820489499508774) (lf 2617368583)) (node (lf 101716168335497) (lf 810740302372831260) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806795) (lf 698139315229851656) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 891794099206782984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026924169) (lf 963864884029186092) (lf 1108015263993741420) (lf 14026924169)) (node (lf 16308936883) (lf 810734799177547806) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1062934733740933134) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 972886380559138828) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834823) (lf 15033983168) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 123158993895500) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 972867689868099620) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 108861583654932) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 105564391800856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1135023666410192948) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062957274601717828) (lf 7449944167) (lf 7449944167)) (node (lf 3309933) (lf 936838887815544864) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740205143286557491204) (lf 819744752982736926) (lf 127556637229104) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 783712102304301084) (lf 15772000427) (lf 15772000427)) (node (lf 1843409) (lf 1130522262853320712) (lf 1843409) (lf 1843409)) (node (lf 7986667575) (lf 1098953083653980168) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 918841538044854318) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 123158188507166) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 1130517865612050452) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 78068547059726) (lf 3326223) (lf 3326223))) (node (node (lf 31337759301653) (lf 123158993854540) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 918839888643194924) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 1130531060959739942) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178821) (lf 9002947938064399990804) (lf 3178821) (lf 3178821))) (node (node (lf 158331889238040) (lf 1008901984243531800) (lf 158331889238040) (lf 158331889238040)) (node (lf 126458200121538) (lf 123157516763190) (lf 126458200121538) (lf 126458200121538)) (node (lf 1621353597059760200) (lf 130855172530286) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539327) (lf 1098986069003108384) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p30174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487c823818b0562020437787c90eb20b4a90fd0270bda487c37787c90e8a48642f38177209d497610282b1010246d41185259939249644fb5219840a486292dc6570d1149661e081f2a4af0bbc24d810aa4ab41248b79038a4a7082473f44c7834a024a261c4c30a66131a928c3970545493e2aa924d8af2161a925c17b1fbd042601b80f1092e0744084524987ae0fe2923c56103bd491611a924385a6469e8d3873ca48318142cd8688a47f17bc131922a8e0f1fb4383523187ae48c2197c4e3065e05ca91ec307096619d2041c205010548ee3038614a47303c40a652378bda462291ac5a50b4e009a919c3d90b9248c60259230889f113c220854a89cb13942a5523188a20fda917c459245b14f42c3425584120952915c5cd0c0901ee3c0807aa4531a5482651c3840a016c041c5e72385020604080010105489e1e8803107d548861eb9220a35b1c54390428385060e2a3c0d1ad0f01489610285e7064608da911c1e91fbd488602783f8a43b00a4018802d2439487e040807d02fa00a4018921d9eae40c4258921b87ae17341fc51b7840a062418c91b7010148661588234a32b011c8ca52178016006c2eb84af07f148560058017242712cc1838130a4231a74827520f8a7a114a906c5a90c7d482e1598234a41316a4337519f87a2170c24a83ea89e70f648cf44f189e214ec279520780ea458a902c50f090a13ba901c49707d548062eb84af2341444e1eb9112a3ff060c7ef51fd864647a28fdc02f00563b528fcc7c90ddd47de0d691f580ca024a19dc5f700d2101219cc33906ee0cea0a5c05d03d2052a8f9c5cb0c0946661019198a3d308148f451f1840a0ac411a80c923df1d0437ec7e70df947b6007800b02dd47ae0058170a3d3178c0308236a3cf0f641ff51e5840a03c40bf8319046e05348f1c74323c31f8c385431580de100a188c31506de0c428a4c5550aee160a73fc075229105de26f83fe82e705dc00b81729ce7397473f82f11ce519de079812a8ce719dc2cd86728e971f943a551df8cc630aa8eec5db0455476e255854aa3b30ef419951d781e605c23ecc77b0fb1084e10180350522084a8eac0f302611a46094830e8d1b1a342d18690a3930eec1e440f9839203e42a54115822a47228e9c20904af17e412b51d1877245722c5c37106f20f222c4c58b0a6216228e7c7ff0ef30dac3be8778a39b1fe43b5c7eb0ed5472e1eb85d707f6158425d90fea393158487f41e3838e078a243c4870cbd471e105827d004d4716882835b0255470e18d8236a3830ee41e251bf803216ca8dec3d707ee003421351bb841217d42d951b9840a060c1918079236f08dc8dad10f0dcd46ce049806301d146c625391a0a35f01f4399c733235b1fbc37447558fce1d528d5c5ff046a46a688787d0a34f1fb43a851a58d2e36ca70fc6971c3d468e20c8c768f531fac3d451a187ae467e02283f88cb716cc35f865b0a950fa61e883e89d8700d401e8ec2a33b080c109519b87a216ec20583e8a3330bac2de80390429465e33686c6a32b03cc0965115877e44528c9c1c5075a04f40f54525838a0ec406381ec887719a433285b283ef07240fb4437886e149421d519189a6463e36e87228d93158c36441358d7a1b1c36486570ba216ca097c12f001e04d21e6c20700861764182826504510f2e1e6836d07951b5602783f48da7002436a86d2880f01cc20347118fd61c42203c3d909d617dc203518d8b9a0fca8c5c5bd042546261ec916c896b12cc28c44a9895212d42a551878bee195c197868ea30b0b8c1c5505d87b217b4202505ba0b61a8c82e506f8d721a948375183809e04c28c0c01d02e145fe1ec9170a2fb0f5c1038051004d45ee242854a8e071fbc38147e18fda1f828bccce319c2152a8bbc5db00a20fda3c3c7c90f0d45d63f78732a2e7195c347517189c210028b7c5ed22d145b627084048e7703cc026830902611b6e36d873a813b073404e516b87b210028b4c3d90805459e2f991658bf60b1a8b1c3d922c544361b882ca8e4b119c36f87248f3744343cd51638bf6100a8b0c20904ad457e079816e824f049c08a8026824304440908026a2bb09ec16541e18ac207828adc3d9080d45661ec85fb080d451e0e39146a2af08242fd8256a2ab0e641e446f78fce1bda8a9c39b079145160e391448f2f1fd43cb51518f0a1c163f187048fbb1f9c3ee47658cae19ba371c6e30ec9453e2ac83a1229b1af4364514b8fde1e028a4c5fb04a91ec63fa87b08dbf1b7c3cd47b98f961ee236ec6dd0f6944fe0e3913ea28f15948a2c39903c5450e3c387c90e7145063af87eb0e2d44fe2b3913aa27b1e043f787d2a2770e9c0f151398be21a2a89bc397078944d61ab9102a267082c106838aa26309ec154512f86e20b1a38ac7f10e2903e607c81f68ebb1fc43ae512d87b60f742a5512b85b20bda894c4fb09021282893c48109a5449617d911ea24701cc201512185b6447e13d839d071544761cf811b21fd1b9637287b109a5446e0f181df073e04c288cc2d90651445e1a981bea22b07240ad81f6a227175c1fc51118e62443e3f6873ca21b1f943fd510b81e6009a0fcc1c903f1442624284c08e3f1fd438f51078ffa1c9e3e587268fe71fd43f9510586aa440e1ca83c4a2030e7415246e18dc21c6a0f0c1c7023a078287fc1c703c1) (ReplayFast.packedGroup 6 0x63c3abc3cb143d1cbe032809122d640948108f090562017c3ab851d209e3d540c7872ea09f03cc8eb8175077e1fbe2bc81f88eaf40ec0cd872f85a61d443ab910f0e5e08c43f781fea09b156c0ef40cb819647bc11a47ed8fda40ea825c53b09811fd62fa82528fe340ec204902e8fdf079c18b817280131c1400447ed882a40f23f5c0c30da51f9e02c91b88fcb017c8f847e3838e446a3e7c5e323551f362db85fe8213064408447cba0de416a377c3d70ddd1f2602b8ed48f8f016c90c47c58406462a3d6c6bd232d075e0e181d683db07140f642118406084210ac203042907660e181d883b7070c0ed41d38386074a0eac1c303a90fb61e883ec83df07140f741eb838a07aa11cc205047108c61028230846b081411a4233840a08ca3bec40f24511dbe3be876e8e531df4394471d8efa1c723bbc7cb0eed1dee3e587ac8dff1dec37f46f18ef61bc236cc7c90db11be63e486f88f271f943c9478b8fca1e2a3afc7eb0ebd1dd63f887748daf1fc436b478f8fe21e3a3dec7f50f791d9e3fa87668e5f1f8c39747a18fce1e82396c7e70e591bd63f786f48da31fb436845958f9e16523e1c7cd0b2914be3e3852e8f831f0429747bf8f8614ba3dec7bd0a5d1dde3e2852e8eeb1efc297436b8eee0daa3b9c77506d51b5e3b9836a80131b5c00446d18da2002236cc6d90011411e0e39246a07317cc8f3502d8a1a452219dc3d906750c561ec8314a047081c8ee44878d7e121a109c5c104253b0e01c8ec28d931af436445258ae6149236ac3d70da93e961dc91369eaf01cc8bf4f0b87ae4632742c073231103ee0e580fa8cbf1afc32f428584160a12129c20904a509461048250884f0f6c21341dd838e07720efc1c703bd07960e381e48457081c1154229840e08a2112c2070449089e1038226849f082412743f587ae0fd21fdc3d707f5183e360860e8d8f1af436346c58d7a1b12361c6bd0d850b9e10682e68447081c11141f5839207d20fdc1c903f507ce0e481f28d971af436543f787ae0fda1f9c3d707e5356e03a91568e170f5c8bb46ef88920fda002c0052071054e1b0839506c505460a98026800b132c0a8806507b200148b89046855b097c73f400582a2001435c86a30d5a40b4827904d09d6461a153c2a706e20ab20a8c4cb02a2019c8b1903882a33e9481186ef02a2412a200c40f23b505462659039000a356c90a81b7209e3a1434b904d02a23c2c9258f57060e12cc06d812f0a3e19cc2ad913a82a3132c00280612072485482783231d0a47a42008697209a1d0c3f1870b036e492c7ab8041242603bc91181509d0b132c0309039242a413c19181b7000a47a43a187e30e1610040a680ef01e23d5c02092131d091006265806907b2132420046ef800a40b48ff902d000a40e426592150ddd48a601d91daa43f01a490ec5f322d148561ec84df067548462e99230a2430ef4890471b8e360dac3e58776a4170ba409847478ef61d1a8d5c205056646aa901c04523ed47fe35c904682ef17dc0bb47a78fe21e9a8fdc2e90215476e1e885bb2405412e8259046a2e717e41969172a2db01cc8ac512380ea45621f5c4b723b50cc61e883ea846f081411b425780e2082419882568997132c825c6b3000939fe1048e7ea09300b40ca807ea06308149055027896206d428d4fdf899e1ed629787b50fd61f02265d039208e132c00284df24213a1634b904c9cff0cac73f44cba072132c7424ed58bc64862742d04f0bee03ac6aec06f22b51f662dd87598bbe17fa39ec39507911bbe352904e89d30f642fd916c89971a7400244418de21f642ff44038fb21bc2002d049207217b41ec800508063a121fcc1b124c9001682490390bda0f64265800524d6016c82490390bda0f6490f8d5d1ab60c8c8279275208e10440c590310b9a409c92a800b00de0fe41fb8f0b0aba0ac422091e709cb13a42724441888210fc76a91fb209601e414786ef05a21f243ac44058e8e16543bd87ce87ff01cc91b4005a04e412481c85ed07b20ffc8278405208e0014265d1231f490016935820500b6179c11b87430fc61c2c39e87ed0dce132c0c58004880b49ac102805b07fe413c2f382370e7a1fb4373904920723f7c90e840500e63e9403c817902fa3d5c90a9228880b49ac102805b07fe413c2f38237209240e491b8fa523fe412490e873d0fda1b9c935805b00f10ffe82490390bda49ac02d8205080a3e9493a904724aa01bc78582b104621cf43a187ed0fc61b9c38583fe880b0f6403984eb08090ffe935805b209240e42f683d903160ffa93ad275209149ae82490390bda0f649359022a3cb01848f252778aba1302939c5ed24e30f642014fdfa07241242f683d91fbe100e03484029fbf49c48118e8500b640e4824925500e63e9493985cd206200c493b904f0bce46e47ef5277a43e41242e690310822411c93ad0390bda0f640bb5273a07249c482485ed04da18121ffc3ff099200160a6800500f149c6824903924df17b4936c3d924d701d420147db8fde1f6a37dc7ed0df548ee14785bf086248ea934d1a705a10cbe0d7832ea48b08149225267836649960208092a4c7173491052618e7a1fb43738078a4bf001c0a45221896248823b8c7f50ee20daa376c70b0fc61bb290fd04924aa40e40378f0b00d23a140398fa500ea408c02a801b204e)) (q (ReplayFast.packedGroup 6 0x37c86f8063243a45bc32642ada10a1be47e98065055a43ac0708ef1006a0a2c86f916f21ee1f143cfc7350eaa0b52156c6f91fa63cac03282ad08c211d681090de855b01947d190f3210a105423a90df0f3e443c76a82ac8df31be47d490f68df33cac37c90eb21e6406c0f48137082a437c0348c392087118481046f9826e3cac10790f3210a038477882a720360a2c0c381e90df2024455f904316511be64df91f113dd164604a828b006a017410180f103a2028c37986f90da21ce42c8919ca2ef017437d870724be03228b8c46d2186083c8428ef1054e115c145842d13d144f61358092a26f125c1985121a2de43da156d073055a3e82828c44921d53e8e7d190f6a08b17bc2e7904184aa094c1149121044d40fe2ed8228a04f176c11350258d6a43da810d21d21f53ea693990de9f4745bc86f47378e0a1cda7d0c6b921393d5601e8331042a124490544738bc611ca789c6d708bb1da4194445788ae14d422e4f11858617d48b047f585861fd2787d13d1e190526078817f029118361a883c485370e2c04cc29b0c1a0262784c3b7078d3c1616d830a9df717e41294ef7856a18e204cc0990509033602e80cc9da712f409840cd83d203323f8c42b23351d5e2ac86c28e5f0dc40f14473a3123b5219dc55708a504463978111067611cc03387f11dee3d5412f8f051df606143ab47f188e6019c088902708e6019c8ac8111000a1fc40498029008a00fc020903d205e3b4c786842d012a1e0c37b91ef01491fc63978111067611cc3f8806722b2097c7844117822e03ea784cf0920553c3601b91369e133f740f481851392410c50f47f180ce45647d144738fe246e42398f089e0f170c198447382221cbc19d87f11e0e46e42398fa29e0f09ac8dc9021204a40ac1588d571f463f740f4818524b127864f08b09027a2fc24f0c141027e2b9a239c4731f421bfa3f8d1db06763ea237fc9e116b204fc562447393c22d640a08b42867711cc37f80050fe23c247878f070676480478986971e2111ce08884731e1a019c813c2631eab462c0494f0d88e6019c8ac86ff02221cbc0029187008a024c12f915920563e8c7ee818503d214748f883cb138d1fb61b6833c8e5717341fb447382221bfc3f6872b0a3a146c2aa872f23e23c348ed80051f4640847ee81e9204a0ac4239846f23d217a4320858723e648ac29e86c308a62c42239c1e900ba001423989cd02f63d54813902f085640fc2e486410f46410436690449e1b1fb4135872a8fdb476c810872f1f46409415887ed00ba49123f6c5e320791bfe08880050fda1bfc78687f1a3723c223f6c7f1008a019c8ac809304c61fb23d1c5eb0c091bfe39580050e5e476c3f6826b0fe201142e683f708523e8c7ee902503d201740029021056211cc8f485e90c0911ce06684730dfe1e8a395c72f23b640ac7d18fdd204a07a40c2805d204207fc18c82b10e56443c118504f873243fa821c3bb03e504468ed8f090e5e04448ed80911f463f740f48b5b23e22b127d4d17701d13e861df81f28e130b7407d42ef892e45fa088c1790e5e001408887f1036606dc8ed91871e123e8c02e8fdd03d240ac7d0826300ce17bc12a91f3062e40bc7aa904301e200ec177849b0292042c38187089f431fc40db81b323b640ac7d18f091fba07a402e81791eaa3e848104fa78bd649027d0c0f1063240940a482b123c608c2088c00502223c24034905d235122462f5925a822303a41eb803f000a476c44881b30fda173492483f70222024404280ad209e08240134891a3b603a43978005112206dc90090510b9a46c47ee85cd1f4200fc1fb83d703d2024404280ad0c0a169c2f4802723d203ec1b78377078a07cc57c4fa19f423e9c048869b0c0a17ac7d45051912248048ed81b72056463481e504b85c203ea448d1db01d20f5c01f872f000a3f740de87ed1f4607a413585cd24920fdc44891ab23d122462ae87ed037a09ac44880850fda09ac01f80ad20a2009a448c5a7112247cc82581f4a0a3122407d836f06ee0b8416e83c906b930e661c91f1160940ce3d087828fe31fc4034905d22e240cc2059050a3e315e40fa51ef9da63f740e88f54a3d3118482051dd8976444a8edc06922d546e6034905ca35717a491551a99e1e3c340db92011e0a1abc7884d599aae35642a5519786fe0cf28c6c6af20851cbe397918b807e03a289ed13d227546268d4913aa30f40f4205902ea2e3105420490348e5f0194397916b22e2461c135902aa2e301948b5872f22e2461e04981ab205545fe89d85bb00761f4c8a58330a2ef40f47849021204a178c76a910f0fa217fc89d85b7205e484481f517180ca45ac397902b04be45ac8128f09207a40848abc5e300be0ac49224ed580be3b528a4c5e3046944ee2dd85fea23717cc8ad4f079e1e102c7834f0d9e1a1054787472f8e5e446a89bc42d2335446e032916b1fb9416e2e983f68e5f01948b5872f23ee416c2c4833f0796304a82dc0050fda1fc491f904f8fe21fb481290211e120ac402f92450bba48aa397c0650e5e0244827916b067e416a827d16b209d41be0548026a09f0cfc81d819b0ead1cbe3978263000a01948b587ed035a0cfc81e840b205e4804821906f209e3d54188818f05de0f2c502506fa0860cfc28b84b11eaa0c440c782ef1419416e28e904f1eaa) (ReplayFast.packedGroup 6 0x41540668ebb00b2392487d847521ee177c87590f30bfe44ec2da85b90d72430c87e909d00a20c141148259210a1bcc83950eba3f21f5c77b9055208b392487d847521ee177c2ff913b0b6a16e486190fd095e080e028924880ff080c03f4ef788ea43dc2de80cd1d76016472487371de200ac87d85df0883110403e4e4988ea43dc9358fd31c9241542de90449c93033475d926b1fa6016439b8ef108ea43dc20c90eb21be106c8798413218600ac7248e470bb61c2c028843d088a49243ea84b11f1205f403c916b0dce443c77b526b88ea43dc0668ebb21be106c7ab90f2a08b1cdc77880cd1d7600ac02c9045237b080c03c5045819a3aec23a90f70826430c20d90f321be106487587371de200ac7248e470dd21b9c8ba910f042a3bdc822926b0faa10f48b485970b4246f2935c445095a0fcc36a85d71f120bc487e4ef788ea43dc87d807500de3bda822d16b21bd3bde83990451e551f5626e84d90a951cde23a90f7019a3aec3ea84190836104c87590df21e6430c0258449247e1c2c1fa85b50b2e175c82a849109623a1487e802f1f123f4c178817d01e21cdc10a47d5819a3aec3ea847521ee3bdc82a85bd21f6177c2ff916d8fae47e404047d588ea43dc77b90550b7a43ec2ef916d08821f528b6d0df019a3aec02c805b1fa641cc80d819921e613848b647d58faa033403e8eba9def1f540668ebb24d63cac02b807d24d63cac87d847521ee177c37391f90fc21f5c842913b0bfe430c2c785b51dee48fc23090eaa4d7437c037926b019a3aec842927900b649d293cd0fb019a3aec7c4901b031a0204373910f0de649d68b19072a4d7012410387d521be0f6487d847521ee177c0668ebb24ea3cac04b806f004e03cc7e9805900fa47e43eb913b0bfe430c2dc926b21f949d602487d5210a033475d805721f611d487b85df056a01f437591f90eaa1f5c168913b0bfe0a1c86185b920460c2487e5045857645223ead0fb08ea43dc86f80cd1d7600c4861802f20aa176c91f90eb005a3e2401485df24d643f42dc87d50bfe11843eb8f2b23f2025c0378081203645f40c190448fab11d487b8029019a3aec01790550062430c0168f8924d643f42dc90fb0bbe17fc3ea87a108e210a4385526b8bb612ec18483fb017208aa932c6ad21e5497e25886d4a4b3176c91f52558b9a48fa23ac47521bd492e03e802b1de1491e02791dca47f012c37752318f261efa822c0f31fa540c612e90448de717948184475a3d2421487d80cd1d763cac91f9231213a492c0668ebb210a015c37386f300fa01e49238ef1012a11d47c486fd8dfa437a23ad2471de2033475d92552186104423a90dea4ab492c2e6804f24820fdc82a84290516029a923c0cd1d76437c37e8f89008e4954861926321e6105c2e69246a4ab437c0668ebb082211d687983ff08e9492e0668ebb005200bc01690551f12490613385cf246f0c0c1145231819a3aec84290fb246e3bc49188029005e00c4016905521863e242e7926321e6067492086e70102105c923c6ef21d549060668ebb247f443c91f907324de437a91fc5e50f8d484e1769212a46f033475d802b2463033475d908500ae43ec91890df1fa645bc0c4807500f241cc37385e5221e1f1a918d0df245701cc8b752298852488e2e383e8a3171794015918aa427171410a44238846183a905c2db066d47fe3c486f100f947be0158078a3d317b418a47378e6e042a8f1d0f30332406a8d9c559229946c62f691f2a3170aec8b8c07d236a08d2821c41121e53ea62f686048dfb033475d817d032a3f4c1ff90f288eb080c7e942ad8bf6094a101c1832035033610190df00d2038406d90eb1e56410c156820321be01a401f8fa9213a06dc049826b21ee421412f907301b63cac76a87410dfa0ac480d80cd2315080e1018fa9213a097c839908523623f4c030826b21ee178c13290551de200d414587c50e62443c90c8f2b00c608d415984748407478c10190eb055a3ea484e81b72036037c79591b11fa63bc484283f901263e24021859120a9080e23682ad1f5242740db8203008a46ca101cef123623f4c86183d1006e10b48b88f2b012a017410191e380d2437a101d1b11fa63bc41568fa9213a06dc84283f901263e2402180f120aa080c14586d10de6029a8b8c2ad1f5242740db91b11fa6018c1fc809320363e24021817b22e241528d8cef1055a46c490190c3006e01947d4909d210a0fe48fb8f8900864154153828b0b8e46ac39a86f723c643ac06f8f2b203602540e880a2a3c711b42168457165546c67d4909d055a4214132826b04be415487b90730b7a0a2c8d587350eaa0b4415990df21f640e62709038a04b10b45a94fa99f5240928d5c035051646728d4c03b05d608528c6c061063208da8c5cfd3231313848ed47c18f521f027d1c5d904513e8616d83bd066d0ab67d090df00d20ab482a80431f4608a4890c59722d13e8e84290df00d23ea47d082ad20aa010c7d191690bf617cc83990fb0c9a0acc0708b2f2242165c1135121873a44c27d1d0df00d23e8c8905021824644227d1d0df00d23e8415690550086024c1ec90f3081e105486190eb0bb649240708229044e048c1ce91db055212141bf91c702af055c07d4fa1855a415413490f721e609947d04c3980ca06ac04946f9a2ea1f4c2ff42ad855a))) (q (q (ReplayFast.packedGroup 6 0x362941c397250628cc51a92898ab24a16313914ca50705e40fe9283250a4a245548fab0ace310a944c179079611fc1e490fd06f20edc94680b5079615d41da8a7d151a04f4531876d0e4e4a22531c33f14c60d54542867d22314a3607480ed0546018c821c265208518a631480b905514a2e33e8328a51307bc0638aa4a50b4a04942855b18254a1e1db83c8a50b4a0c7d59280a5070e5c1d19281952a287c0fe8af4a4cb15e488a525d8d06440e16c9102a4830e6c87e5073878241ca918c5f10d111e762fb91e6899b031c2b9863708d21e643ce86df0eea1ca43fd81ef099a1b3a8eec6110871473e33e86ce8e4b15cc0a3872503dd46f608081d6a28b0c4c1bf82a48f371e6c3675137825243fa885d0390d9d1dde3bb87fca207473c36750fd87720f2286bc4ff21ad43de2b8868309f2120426750f38ab6413a86fc141065141462bb9050a18748c4219509d871e153c0509085820e076a839c0d70fdd41561ad83caa0a314342c2504981ae0b2a128c5ef04a1410e0218092a0731ee43fe501b8bee49c27e9c4270a953eae05a81e29eab1c543874f2b809e416a783c3b71de30d248814ebb84760b12722c55b22891fd62ad81e28fd701cc8b5460d876e18323c0c7811d160184736478180b2016c7d547378b8e46aa396c05700f11bf60c991a90df71ccc04044ab80d6442a200c06d1e210c8601791af23c50c7e2bd81f6857349fc3a2407f8bc616f42ff4007800e01fc86f820180de4872099c02d20921e0420040cd809203b2064c49b1e0d029603687f4800f032400380cd1d763cac02b80a5218600c403e86e7221e1bf439b907302664154026924121ee1f248424133819a3aec05290c30062001c795805700fa1ba48a580c90dfa04cc0da90f3233e0ae40d38fd302f20cfc8ba80fd0e6e41cc722919d042a0e3c842828924ba0c7c19081ff8ee2053e3ad82f68267001c0668ebb1e56015c05290c3006201f4373910f0e6e41cc3f580c9000e033475d8f2b00ae0294861803100fa1ba48ba914b0dfa1cdc839858d0bc6437c87b927b20aa42148d58ef1008e3d5400b916e8193427400380cd1d763cac02b873720e6406c0cb80c91fa60c6409940c98192033475d909d2036065c0a786fb03ce001c7958057014a430c018807d0dd61cb40ff414f819a3aec84e901b032e001c79580570e6e41cc18b8133a4ba4212064d09d000e033475d8f2b00ae0294861803100fa1b9c383873720e603247e98319236e437c2ee901b02f207a40a784c923cd03260bc8007019a3aec7958057014a430c018807d0dd61cb4374914b0dfa03cc0d4901b21e6467c87e82b90192410c10086fd039e12ac09946fb8dfa03cc0b7807321bd032615c8007019a3aec7958057014a430c018807d0dd245d437e82e9019112ae0668ebb014a430c01880071e56015c03e86e922960fa48ba86fd009a011c82a8ef10142467215cc007019a3aec7958057014a430c018807d0dce443c39b90730b1a1faa064c21506124152003c07f019a3aec05290c3082643dc2f490df23ce132420890f307fe3f4c39b90731e56015c15c86e70df61c1c80d818303d2052c00380c90562421215cc0a52186033475d90df082243cc20990f707fe3f4c0188f2b00ae46f2052c6fd0e6e41cc0668ebb1e56015c72280a51de212ac8799263096243dc81c9055005e0adc03e841920a21b5215bc5bd005e178c02b86e90dce45d488787c5042a1f248a4823705b20e3c15b82b90ee21d2414a50398dfa013c25590f30962176c92444ab8dfa013c8ee86a921f9029637e804f095643dc8ee90fd24ca12ac87b86fd009e477487e85b90e6e41cc2f180cd1d763cac04a84b124920fd42ed842920aa029439f87c7210902960668ebb00561bd48ba80a5242608540e7909d05d212de0da812e8957437c2e686fd24c601fc2f4804f249212ac25b853d22de479c03984ee896f1bf42e6804f249212dc1fb807f013e191422c4f89805a104489b47eba43242122c9c049044d05263738707221e1ba4102918d063203c42c982310fd60522108c2eb04211bf67c486fd21ee40e484242038bb6080a81cc73720e6033475d802d1e56015c03f8ed50e8a47e403c817d032a3f4c879903921bd1bf637e80cd1d7600b4795805700f21cdc8398f2b0dd61d5484282b105a549fe8fc807ca4fb171417880790e66085293dc04d24813d562e38f54a4f315ec0fc5043819a3aec01884910966410c19846598cb20b9a8bbc1e922ed49d62ed8051208149b63d984cea4d7012c1fa51e38b7a46aa87dc5db00a20fea39bc07f0bea1cda822c75505a139262de8440850b0a141c54737a4da437a23ac5a90b3219d203fc47500fe3f4c72487371de2033475d87d723f2492c795806b23c6033475d87371de239243eb91f91ded1d662de85df0df246aa23ad0fb1c9211d487b904520aa16f43ac524b805643ae02b807ca08b492c87990eb23f21f5c822524ba1d61b9c88790fb019a3aec925907300b61bcc842524ba1d647e43eb8e4921f611d487b85df227617fc86185b50b721ae402890fd213a0c1412c82289cff096473f50eb80fe3f4c72480cd1d7643ac02a91e380b641cc04090df09d2478a875ce49019a3aec39b924a9def00ac03e407f9c92033475d87371de200ac02c807f23f21f5c373910f1dee) (ReplayFast.packedGroup 6 0x234c98481cb06f6073446c930b040e009c2ce88a30456441688288caa617072c0e6930b004e2354451530b91422356322827091a7072c0e688d311aa009a984d309085e10ac6515309995210c46e848d98396071c0e681c901be4c2c01388d911aa21dc41e88a311a20244237930910114c2e0e381c911ae21d441d88d311422334048846f100e4c260fe8d40a60b0e140e5837b039a072416288c7260e009c46b8875260a234a983c1c911b2235443b9305818e33342188c92a6070dcc1c282a9039a072c1eb80270b3e152429c83f708b207340e583d7004e11ec47053018396073497f80270b4e45a46fd52fd83960734104802707b24bf46fd52ff87b237ea97ec5390a920f5c22d92fc8df31be43e252fd87b20f5c652828f11aa10c46e648c78396073446388c3004d4bee1468c9aa2ff009c1ec8ca4994307340e5917d1946010c0268c59192a104c8bf85ff09361f5c65a91f90bb202040c98ca104b208923d6c55f07421eb293ac5fb00ea49d2112c3050449076605081d8a5f308ec1a98272a5ef082c10482c4a5eb44fc023928282d305940b48026a55f0c2495752f385020b2a978c3d707b6114a977c61f0c3216ca976c6670cd616ca975c3bf0af605ac0fb52e98b46165c33a51cba27e159c1d390ff008e0fec8e5861f0d954b9e1df815b03e54b962bd815d03e94b8e2bd815d03ed4b861df816703e54b662068e9297a7156c9418bd325b14afe14582f8a50308ec164474f8b2e1684317864c8a5b4afc3a7852d2502304c2ad92d918290d9611d8364a5bf021c07552dd890213f425052bf8e9e305496e874f0a5a4a04609855b257d4b763a7847f18254afe95f92828a5b1d3c2968c12a507159c941529f86e20db494f52db8ace4b661d386c6a59f024407652c18ace4b3a957c5d90455046e2b3811a859b0d4c120826c85930b341bc82c8823b047482342f3873e0bca296c74f0a5a4abc960855918294b06960929309ee144c2888c0f182215bc2408553038a303433d84211fbd4b06605847b182a16242c385130a7a189496086c2a5af189422952af8e9e14b454a8c15223a2f0c2ad81c5074e44fc94181e1016e03f46078c0b08fe2a94608856f0902153c33192aea5ab08ec19c52d38ab6161a968c5cf04554b2e33d92c6a23b156c88e411b82364a0a960c45908a602cc8895289816e44fa941c3a721fd3f5e1d38fd7227d47360da92929faf112c3644b39816e077a552c5770a22160a3a7c52d0e9e41545528fd7072a0f2c1a8833f08fe2ce42c451078cc630fa7ebc74f256214b43a78aa520aa11fc30683cb0b120cfc59cc1b70a2203ac0608b3916862d6416c92a496b70d441e54aa5a0aa2d6a546c48d01f529f61cd914c94c715d41da86831fad28c6036824e85e7046c0ee428985120bca509c32b00e2457a3a7c52d151a4a0c3a78a130ab228c2509d2830a5a1d3c54683cb08fe161c2bb8a13073628c655581fd1469284e2968575076a43f41e483b7142628c40fe89e1154a29f433e863714c647343674a318aea0ed45168a3113ee19f406386371faf051c789c6cf220e07ba546d2830a5a1d3c1cc855b21fe4b045464bd388fe4afa546c3990ab643fc23f90fd07960f242c48587067e0edc2bb851b02522a325c3c67f1fad2a365fa8bb317aa30ec62082d9018e4a923a7ca8d14662e1c6218399076a07142b386c721fa0f2c1e490ff17620cfc18383b704f22f4c5f9838f0cfa04f416c8f12857b1d3c15e4a8d946607f45544a13942607f454647738ed61dca3a7c7270e9d4a1e1ca860c8a5b14b458650518aaa41428a3c355079514b69418acf0a5a0e4c52a838f15be159c57a839b21fe1b1c18383ca961717642ea86ca960b02dc8a3452d8a5a2bd4573c39b15af1894364452d960614b43fb8af507364a1c57383af0cfa0f241dc8ad7160a4a243674b058c6e2c12296caf5073614b458586c68a5b14b4585c559161514b69418acf15ea2c2c38a839b0a5a2954050855303b60f2c96589c90202040c56f87ad160d4b2e1ad8ac48a5b0e6c96586610f4e1e3c89f90ff013e03f49688b070a9e14b425084f709f616142bb8b088a5b153c296848108722c2423692c2a5a343fc07e875d023a44dc4e48adf068e0bdc16c83c9076e2b9a967c3a722994b361d381e0a59718448a652c986a609b2963c48109f6134a962c51b258715dc2c352c188fe1b1c95fc5870b1215dc95ec4b30a354aee23f8586a573091c8ec461b8c46186c2d952b7811603b2944c57116094a0e9418b0b25062bd41cb928916194ad61cb83c8a5670d3c1e252b186ae0f2a941d28325614abe27d84a1255e1e92958cc1301623052957c7bd08423032058c3a5251102ae05880ab004d4ab610b826ca55714f422c52a988aa1ebe2e992488dc71b8c3d752a78ab21b1a952c3ad0ade051c33f81ef06524a8e3b58722a53f08f494f529b87464a6a950c48901f54a7e06a82c4a53b1c743d7529b8ab63eaa2b9c573018e07ba94cc5d504514a5e10b830ca51f0e5c87e5283a51e4a0c1cb83c907960de41ab835b18864a5631382a9054a1b140588fa2a52302d489f528fa5064a3c1cb860d07960d5c948929388fe1622948c5110a2606bc346867325212fc633e8bf0a5232fd45ea8c41187e19f40a386631fad4a3e1cb92888247048c187528d80c6)) (q (ReplayFast.packedGroup 6 0xaa46a8813318da014c108807b060e1b2c5c7421188622cac13a81a7a2de365a03dc4310b7e08440bc81b5034e367c68a841100b201ec1f44211886216fc0e3812f09220fb43c486db042504ce0e38a71008233c40e88d368187030c6fd921d0186234c0998c850086358c97d82111bbe32c471f8737085e1cd43aa916f1c66102c7098b6d01be337a217c1c9058714b46a341338186234c1088ddf005223a47198413026637ec1618e3f0fb20c543e885fb221e1f7c6c042c3a6220b0c30b8d808267030c46982111bbe00a4658842f1ac601344748e33082616ec6848cdf00ae492c09986e723f2389488787d71daa36042ff85e11c8e37ec26f9158885f10bc71988e9a2de37ea217c7370e7247e4209924b00fa1d6466f805b1c7e4c441618d80842300a40288045009e4bec6b18c851a1208442178e250dd6349c474807900b637ec2748d8091d3072c0e4817902e213846fd46eb80b205f403c442f832a0204396841b19be37ec8f48e32842332c437486e70dd645d48878755233a478c108858d0b8a38cc6e18e411bf646c41308d8105a2016c90c82af2622337a053c095014d030e1b983850552234c061842f11d2487463a48e9a62e0a3c0e38045008223a467b8d3b03a2023452d48e98a721524022845b051e23a298ec78926371bc4040442f818610bc98bd21d194910be06188d306e60e14154842f005248741478df7262e1ba439f875305a20abc98d804f19f24c446678ed50e5a35c40be81930bea458468d832b1b714c6e2a4853908b63734218931988262e1298bc5b70a92072c2a085390a8a07348a59175042635648be8dcd0862104c1f4530780ee03b230bc05b0bc64c12217c0c3260e4c5c2e091ab0e6a1f74147807701ce08046f7842f0c2d4c5e32280c2a61b37bc20b8df2a60f030c1478373070a0aa42a481cb0a720734986917d08b64c1c1b98539229a2e3a986c0770c8a039c1008d56a613126c5c653078c8a4c22981c1cd03920b0c06c52fd80ee038a8b6c5cf1f5132868ba875281870e141bd80c3058e0b2c15788d3005245b497d8ca10b824674822d0450e6945b61c2837b01860b1c16582af22d948ee19591eca2db07340e5917d247645b47c48dfea4773e24652516d851e0b443a987db247637347c4c5fb062932862a485410a7215146508f889aa7072c0e48179032605f46a98d11065605ba7c4c3151ab132862fd8d569717100c03e40c3818607340e48b2781b2038a3efc05b0de5185602c817d2471030e1b983850552234c3ef80c325f62c9c64d85c1008a181c014919d0e6a1f743aa86152612037c5b68c92964f14e42a488d3008a116c1b9838505521f7c061860725f62c9c2e082130e6a1f743aa923b0c2a4c245b680df19992db615a82d0964f01146aa88e98862023459540c3a5f635940618cb30a92071c29c8a5b11d2342c027845b1bc610c459548e991d232ca061c5c1196600a410987350e721bdc8fc8787018601140278c891a162b462a485410a7215140e681c915a21cb406c917895a306346a440c3996600a42a481c70a72072422d8de308622db45388ad107d20fb40618c890082023c685810313d1030e2a485410a72151420980a71bfe38dc06191e922f11f7e4698373070a0aa42a481cb038e14e40e6917d009a116c3ef8de31966342c218828f14e223a60e88d488fbf14e42a481cd039645f422d88d3009a010c0148373070a0aa43ef8b271946316464a85bf11d2327412985dd0bde32846564b27851e2c9c2188b6d0c6e2e2a593c28f164e35b412985fb1b992c9e1598b268fbf013402181cd039645f4014821d1f120a3c3ef8c7119ee45b46b682b30bca016c16891a7046945b60e681cb22fa096412e8db51bb6064c2ef92fd22da1f3297ec37b0702106c6e68dd71ab645642fd8e85220b137c19b47df851e071c21885bf24762db45388b730fbe0acc3c383e907da041c6768c5f04ba104c6824f89809a010c0e681cb22fa00a46518c59192a16fc4748c9d04ba32b42ef8ca091d307340e482b30bca016c11a873f0e8a452c8fc8f8919560364649872d194a05f47ab8c9691a7072c0e688d3040e4c3401383d911d24bfc1478ca491d30dcc1c282a911a607340e58207004e1674115930106f64412469d2fd06e60e1415481cb06f614e40e688d326064bec98382c70412009c8a688e8a60f4bec0e581cd118e4c1c71f82b31b02082498ad2ff004d4c1e46381cd039203640e581cd2626082401383d7260d4bee98a92fb19614c0e46992fd06e60e14154854903960dec29c81cd08b60f5c0138209058e4c4498988c7262a4c0c658531585160a3c6b15313a6260ad41588d82a62715242a085390a8a33141599178a62307340e480d891a74bf41b98385055215240e5837b0a7207340e48da7193e36a46a888d30522116c1eb802704120b1c6b488c70576036466452fd86e60e141548549039614e40e692fd1b4e327c98688d308b60f5c01385a7261f45a46cb48d39aa20a440e581cd11a610c46c983d7004e167c1fb530d83960734103802707b2365a985cd6d05623332981cc9d1926326c158828d118d4c060e581cd26054bf698081cb039a4bf4146828f1936081c8bf5305839a072406c82af22e14c0e11382070b3a009a97ec373070a0aa497e9301260614e42a4845b260a) (ReplayFast.packedGroup 6 0x10346b64c5980b649843794b279c2a10346f14211842223e4593421184222b446fb4b97858e4c425b5c02b0062328a568c64700f523e6321807a918b37342088df2918348746fb46f5809a4aba274c1c90a5a350a108c07b09d2190c1084213a43a31d42098968842313a4108821318e9084610884e90832084c6f746d38da6104c20c8dd08da731e42058c7089d303b4108805300f60e141b98d290546316420d841309d232ac64d8ca3194a00bc2e984471e560fcc6728c95095e324c65a805724fa05e40be8d6689d30e141bd802b04ae339416584e91aca378c8f184471e561ce468591f915a113a667286f509d2357c3698cd68deb35543698ccc89d333941b983810ba627a4223804f07e612bc18984e919d632ec369c28b23c632845b644e9870a0dec67282cb005617f40e384e90516330c04a8057056a1bc40508b970da6040467046f18de22972369c0a101fe23e447e86d289d300ac27486f522ea478c661809500ae0ad405188c1118a2dac07f86d289d300ac37487530dd62db41688cbd09d24c4a12bc02b0a92150429c85451ab237346ff8df30516478c2e989e9088e013c1f987350e7233e4257875523f2380c16886eb0d2e0abc1598d1b1c0e095c6b84c599a52014c62c8c8918ce0a2c8f187350eaa2db462d8ce518e934a610881cb039a45f46948c71081e31d463e83d902ee1a746474d29839a072c8be841b0826375c6f18dcd07b205dc3668dea99cb0e141bd81cd039203648b2831499c31ba403c4b27870a0dec0e681c922d217ec1638b2696a733846858d290f9203c40be8d83029a0c5c8b04b2b9c521f646eb4aa380ae016466b8e85197925a690e8dcc8de3458c1384321896e3462109c20101cd08460298b8d0d6601ec1088ce504261bc42fe85490a8214e42a28d5906421d6402d805700b237fc6b88ccf1a360294788832b04e91bc62a481cb0a7207348be84551b9a37bc10381cb038e0734786842d0f1225a45a98aa30de2009c10e8081009a2f3c0808cf884272e3403d80530d66084467285490396071c29c8545039a0f641098e0b1656357c103917d004e375c22a804d1e1a10b425f8d010f122a8c619810326352cae190875900b6015c7148d792606335a109c5fd042201ec0298b8d0d66339410986508b5316a4317421387b200ac0e581cd0c1217cc6c786e923f2452c3eb8213040e17548be8d9f0b662cac786913b0192178470c86571c392cae34e86a71bd6195c6f342138d3a2cac1094d9f83960734103917d004e013467e8f0d19ed363e0158081249601f40bc805b00b212dc6899303197933966558ca519ca326c2de802f1b1e47e43eb85ff0bbe1784659821309be446a6c7c08100fa05e402c8d6699cb32941ec81cb039a081c2ea917d004e328c014804d192a339404086eb02f2359e25b8c9699cb1ba48fc914b0fae03243ec913b196a32cc2f085e30c1232e464e865723752e3e5c5913a84232e345c7807b0c86014c2a485410a7215141088ca51ab21d646ff421180f6190c6528dff039a072c8be81c90bbe08445d8c52d1a75084601585bb22761f4c3eb914b23f20cc4040849102f2084467c818d1a792e3e03d864300a607241c2837b039a11fc8b485fb058e03649898bb0971b07242968c6496e707445304b2b89be456a509c4df22e51bee0278676842732e46b383210eb2016c02b8e511b164c0c67242118396071c026812c834f18248dd405380a6069c3598da280a7069c6d18a130426014c0148d9f193e01ec1c283730a72030c5958c6d082610646c98d9b1b2e014402784470546354467883f3095e1bec10a873923f208442d086c70c5d2cae02280411b2633c42058d971a6e07445958cc90116071c0e484b71a2a05ec0f489b09657037c6cd44b7839607242708170842716ec2de8d9300a23542029ca13005200440098d9f034e368c03d81cd039216d42cb85d30baa17446c98d511b562cac6368053082612dc248812106621e2437886db2426363c03e805b00b2084a25bcda318da104c6a881c716e61ce410a921305d212dc6c74b73a3f201f402c8d971d0a3452595cdab1aa2364c1b98539070215140208cf1098a0c4c24d82f1011a2cea509c45b261d27a62e988d3888e0fda37dc4b1095e33c41788daa8c2f1b9c03e445b8396073491a42258b4218ba109cd15142635a2099c6471b35030e0e4852d1a6d01ee46980c31b4e327c03d8d93026601440278cf1008a00a46a882130e7247e463682251b2e08467428210844b35441098731221e31b42ee8d970bf617dc6b48db100b619f411b42118dd63452099c04518da367c108841b026508460228c6d009e33c46cf819500a2354437d821280f7030c64f8da711a6152429c854507be16fc218845b00f60a446a88043009a31b467882111b3e12fc2088497186508460218c6d005208441f487890de20134678804318da072c0e4808102f205f468a817109c2365a108c4130267069c6d1407b8a7215241ef845b0186327c6d3843111a60dcc1c282a900f6010c0268c6d19e204cc6c7819313d208445b9821d1655084667881c714e20f7c29c8545020e2e145c68413097e143c6d1905d1b2d04ce09985d9044a099c98c8da2826733c41ef85390a8a36ac262930880f714e42a483df08b6030c64f8da70862234c0148373070a)))) (q (q (q (ReplayFast.packedGroup 6 0xaae1558cdf013e293a43bc1cb039a21da155cb8f190a0aac2308e3f243e37ea155cb8f190a0aac42cc0691bf50aae5c78c8508da152429c809f08b2072c0e381cd0556377c216897512f10aae04f838503960dcc0e381cd1b3e45f442c89750556028446b497992f22ab40138d47008207446844c9788da152429c8459083210347198ddf0b9a0fdc005807a9927106420b8dfb1c660ffc71240cb8576179423080ca971f01dc060809f08da03925c2c51123cd2d5620c85e31c912b4657c81fd14452afe2968d3c94b715d40f64a4f80c601ea4ebc06f262123fe00580d891f740cc1f448f980da0362469c6d3171e3742463cd9b1c2a1bcc6ba48b183063162453c069199d228e209841b1bad223e5aa8b2f018e2b12409c81303fa220a156c0750559210602980a518b61e260378c7484230acc93486f28013002408540a58182038a029c05308fa0292053c03d0b8e1e2439b405380f6084405286db014e0234029483d9b9a37dc2078df280a701ec0528647111e07340e5883d004e0f6403d8211014a1b6c053805306e60dec45186431082097c12d83c71662232a420c385038e0dec16380df2626210446380a111fd228e0e681cb107a009c03d8211014a1b6c0538053070a0dcc14382a304b6228c1ec8df691470f6432180df1ae2333c6ff88a19daa469c5b6488f839a072c8bf883d80f6084405286db00a60e141b981c706f6081c10482a30c86191c16380df2626231c47a883f11f620f40508cad1966103c3668ca51956485465c46db8ba6011446940a7814a0844029838506e6029c10382a311421b6c14580df041232741bd92f719260ac445246db8b4e081c6d540a7814e029410880530a920e141b981c70a8214e42a281c90db6010c02082a3111e229c41e88a3193633ac0e88a4f01be022c661852d03d2103c6888d59096e357a451c2110db60dcc1c280430546223c453804100a6228c1458c949147223c1b9838504221b6c02182a300a6071c4518ca3014e02941088053070a0dec0e480df0116324c296840f194a32ac90e84b719660b2c64b82b502f62762453c1c703922afc52d81fd0116275a451c28b19e9223e10886db014e014c4478c990516478c39a87551a7a48746728d4916da3302447c0431a6120760e4852c8db707340e580270b3a08441bd86db0452024c89a88b08db70f64029838506e60a8c59888a2814f1b6c0538cad00a60e141b9820700220a8c6b0828b11451b6e36d88f901491b6e0538cad0422014c36d888f070a0dec165881c911f029406f8210903b029c1568df68db738dc1c2837b1afa0b1c15981cb038e073452e88a7004e01046a181d11a09029e56880a580f6207405280a70c82383a053c211014e082405281cb039a223c02186da911f02946548053014e207444785f504a60abc00288d9a3c6233639a88b38eaa0b4a447c211014e082405281cb039a023436dc02707b237ba052c211014e08246cf805303960734052888f04c6096c36d83d91acd1b6e36d8df68f13450c1f446db8a92150429c85451b9a3c343c486db23c6356244dc40b1b990296053881d11360294074489b8422029c1048d9f194607241318cad0816335a40ec81d0ca1223e40e8211014e082402981cb039a223c44d8ca91c1e22cc1ec82ad004e0abc0218005208a478a459cdef1137084405382091b3e072c0e6889b0086009c1ec88b3119a10b465248cd87b23732459c5490a721154459489b80a60844053881d111e08246cf838506e60a8c8b185490a7211546528dcd085a2e142058df6911f0a1c44780432601223e8b18b30907b226c651481d814e17bc108826300f61e1e2e48604814f029c5cb80a706e60e1444782a30422014c40e82011a7a2cc43c3481d814e014c108883d111e0dcc1c282a31a02152429c8455103a236464c8d3b1a86102c46648d991b208045984835838e0724439880503fa20d2598c5490a8214e42a28ca50516356246cc1c711b20104100808d19f233d465247879b3e011445180911a51029e447883d0422014c03d8d8f16624c4c3208db1006a0a2c6f391e30e6a1ce437b8787014e3c3498540a78ba601141fb8429014e333c0228b329bcf336c1588d7c9b63353c1588cc29663014c6c7837b070a0b141b9888f05462cc42d388c3051636ae8b48d56966320f41bd8385058a08442a481cb0a7207346cf8455103a2cc40134d9f839607341eb8045004d363e1bd8385058a20f41088053194a327464982b116622cce22d91689663152429c804508aa02345998b2f08de2cc26b3c08d004d23360e488cd0a5a02348128d3a919b072c0e68027039214b4466828b1a613406320807a972f0e141bd8b9691370a2c6aa488f907a07340e5917d0a9214e422a82070422010c40e802690af20a443581fd113520761ec821106e6071c1bd81c9194a37342168857111e34f40e881fd19f220744a481b1078920f610881cb039a37bc1ec883d10ef081c0218026907b3504654821100a60e140e58373038e07340e482a3000a0a2c68088a3012234a40138877107a07f44044d29838e072443a883b03fa201a451c1cb039a228445180269a03071c020808d19fa33d60e88a5a99c333846eb840d1c15338620884171ba1335e2968c98997734040ce8cf4842308440764cb580fa46d43794ca19aea) (ReplayFast.packedGroup 6 0x1784989832d00ae01f43c1c6e723f2443c3eb914910ed0cb6662832d0dfb016c3e745e180ee030419680dd0bbe35d402d88d28657095c37783d91162012402385bb00fe01ec654832b19fa1f643218d0a86571bbc1ec88b104ae011c02485bb195201d403f86fd0dd21b9c8a59175221e1c1c198877d243a01d41ec88b1009216ec649804700ee0e140e3837b0bc20b2c1568d5b04ea0d4c19587831aa2085408389b48f0717ec55180750fb22d4c26491588bc303042f046fd87b222c402380490b7632a42fd807500fa020402b819515464c0c2f0c7d9065b15242a085390a8a45e406e8e1480ff1bbc12b8c9900fe002c025804700922d540618c972606328c2dd8ca90fb244ec6b28d0b0bc21bf47288dc5065a474c1578a1311661e0a509c7d901921df47258a13165532a600581c90fa61f5c8a5917523f20cc403e808100b205e46498ce9247612dc65d4c939926354a651c1c91aaa33dc2de8de30bbe17fc3e987d722ea47e48cc80810dd636d40bc923b1a31325e236807701d5324e082821496ab095c03f8047001632643778b5500fa020402d805902f233b468984b7032a35e25aac25700fe0124023804b0022326437791f90fae324c64b805b16a9325e8fc87d70dd2452c1ec807b1ada21dc67686090be6032489d8d870bc217446c586570b65324e6aa8d4f13af16ec41ac5e30bfd01fe64c86ef07b2095c03d81cb039a22c441a842908a201fc4eb807d0dd21b9c8a5910f1926466c6aa8d6d040e1f24013806f192d275e0e581cd00aa016c01382071a9d01fe12b8c99106a01ec22884290dde0f64458807f13ae01f203fc07b08a210a437491f922961f5c8cd807f1ad9275e02d8d6d23361e0c3d08476906b1bbc1ec88b11932095c03b807b0396071c0e680bf050e0a7c13889d70f8a1ce48fc807d0102015402d8179004e20d469949d780f607340e380bf053e0f644588d511a9e016c2f1807d0dce47e488787d70f92452489d89d699331bbc1ec825700ee01ec0148031005e00b445892110e65275e64b82af13ad1cce6aa8cf70baa0b0c14f822b060609ca377c25700f607243778733005200c40178c9908a22ec264cc1c7039a02fc14f92111aa91cce6518c9900f6071c0e68def0896037405f8ccf050e0a7c02b8d5700fa1ccc3e24ca39932328c374807d0102016c02b8059199e35c468d84011a7a0cac0cb8db8994701ec2a481c70a8214e42a281cd229645d46548ca3233610a405f8287053e1f146ac4ca9a42201ea651c1c91761326602480470096072464c86e900fa020402d805902f2373467c8d571ae2346c2dd86fd247636e264ccdcd22ea452c03d85bb0662124467c8d570192085470182e9020a1744040867523f2195c3eb8e070bc244ea649c429089611446cd919b1b2532160e381cd19251bbe12b81cb038e07243778209193237fc2ef8c850fb216ec3e987d7229647e4198807d0102124402a805902f2346c0b7832b1b72064c8ca8cf8990b01ec0e581cd1b9a0f5c0258027190a01547244c9d850e02fa64dc44b08a2374264cc07b005200c40178c858a92071c2a085390a8a07346ac8c851b99325e0e381cd199a32146614c938052324a377c6ef1b2d324e018802f1b263544642c451171f0a7c05f46ef9ae2095c37781c90a5a3522377c05b00f6071c0e686f30f9e08443a285bb050e47e403e8029017e11446e6425780a61bbc97e806d1ae2014c97e806d190a01ec3778257171e324c029805500fa1b9c88791491bfe0acc6cb4b8f80a601546d18cad1afa38dc0158cb484af095c5c78df6992700ac6524c8580f6190c9834b8f883237bc20985e71b992ab62dd83e884af365c6fb8ca50832104c20d8def0c86095a527cda30826364a4bcc5e50de608d4474c2bb199121de6be8d830fb235b23f3c06f01cd1bbe029806f25f9179e223870a8587012416140e580da0392155c06305550b0e2ea829f044d0aae06d8052829300fc04940a5801600fc029407b80f6029466f806f1bf5029603d80a51a4e01cc6fd40a58bce0b0c1558ddf00f6002c0a48e13010e029492a86ef0bb609c2052c07b0bce021c05245e781820b0c6c0838506f607246d382c5056225e456042c380f601d46fd42ab83920b0c1558c85006210446fd8e2500f601cc693801b001622c46c081771a8e001c2f387e690b3099c7d4442f8562062418c872d236a08c2155c85900f701ec4748e330292384c1c281cb06e6071c0e681c901c232146a3852d0826377c8be804b089221da0a4cdfb02920aac658804b085e01a4599442f885e293a458c1cb039a082403a80268293052423685390a92114c21782ab196203ac1c28373038e073401f8877854a02fa40ec5c7007a46bc8ce442f9b4e05246b182ab196211b41c281cb06e60734152842f01b632146a3802f1bf601bc43b80270412360440e8c930402349c4588e3e90ef0aac65880db190a351c0e4804b1bbe1034296442f838e14e40e6801325e202fa0a4c42f10ee36045568055171e321420c840d082e324c6fd8e331bbe3894693806f24c6337c684802d22da099c37581491b852e3e42c8aad855632c402482070396073498a4877955a321403392ff10ed2ab621781cb039a10346fd8ddf00ea45f2527c46d01d525e60f48d4692eb062404042ab885e0aac642809f192d)) (q (ReplayFast.packedGroup 6 0x724034806700ca021c04282c509da2cbc37f8d151a260ac465e40c380d2365a03cc0c300f201a40528b32818701e400180c3190247a4001807b00f2030c640864718f20ffc6308c6d07b20e141bd838118b6190464482cb08c20ad48b7817700ea323c19e83e918d1030e0618003108201ec9088c7118da01e41ec81c7039a1b4c22580dd18b6039445880bf18d20a1c14f8ed518ce1cfc01e91750f890396001884100f6484406186d301ba316c6328c710b7617f46368079070a071c1bd800b0052011c024921d18be319c64482cb056a1bc44668215020203fc8ab82d318d21d442fd91590e0e3a14264814b18c1030e0018b8c80f3000c63a807900f6072406180e500a6484455f889b1bdd039606180a500f201ec1c2837306f60e040e4806700c60b146cb8d711bde333c76a82b10e8203943aa889b05a2174c90091a124220a1c59884b1044e08ac132830e81cb021c44740c380f2038402980e51b2e01940338d71194a34f468d85e30185039603188a680f301e46fb40c3812a07a43f2407f807a171c8ce407980f217ac2f7807b0c82191c00180c318ea150429c854500ca021427a85870a3901e603d8641000601e403f80c39b2e2e5c1c2837b058e014c0e58373039a31d4989803f079223bc479802680ff31d4029838506f6036c13182cb04a501e603d85c9000631d40438604800701ec0e581cd00ee01e403f82b70006030c104864704260f5c90880e5004d030e03d80790c8201ec03f82b70006030c46289e92619030e03d82b7000637fc061807900ee0c84109921124c6014c02a80e700d60cac3a291f904ae00ac0168c9486571bcc6b8425799f21bac68d400380ee000c029806f0642039a001c079000601548b7400380f247a403d80790c820f6403f88b100f6484403c800324560caa001c07b000600c412b8d6d1ba233340658de286570f6403f88b101864c4c1bd8385058a0adc03d921107020c846508ce1164e31640bb833d065610346668d191bd611841f4c323173d0cae68f81831a810c8603d864700f10ade03d80790c8e0adc19580c300fe01e403d81cb039a07241ec88b124660fa4013847109962ec41ec88b1039a072c0138207064200c403e86e7221e1bcc10084b686430c846b644cb840e01dc2a0853900b601646998d1307fe35e42c18199104a22dc136835b12b511c61ec807f116211c402d8057198911c61ec807f1162030c0e681cb07d2009c103832b00f201ec919864108e10c860e381cd1a9e132c190881c87d30cac03c807b24660f6403f88b10186071c0e6805500e601bc320931308e20b0c14f8267017e10a4274803100fa1ba4373914b221e1f841f488c70b1a08d46628d830b1e118431c44e99a3235b46f18db50bca46da238c4b708e237444638031057112de0e381cd1aca378c017881d00fa0a1c37480bf229648a2238c1c7039a12dc14380bf0852132c37987410e8a1e848fc847100fa11840188ccc8997353c6b6802f23fe488a25bc2111a9e20746b6432b80ee014c3f380c300a6015403d807900ee3294015807d0dce443c073806d1ae21bcc3208dfe84af00bc01881c7039a27a45b58d5508962e3a099c01b237d030e6cb832b018601bc66483d900fe22c46b4805b00f201ec3208da904ae327c04a80cb0265095e91982571b250cae061806f19920f6403f88b11ad2016c03c807b0c8236a48c58979193e1d14642927e864310a464e40c380f201ec02992331b26030c12bc40d026501fe03d807900fe095c15bc1c9157d095e00580530096191c109cdcd081a37ba0e0c5c7235101fe005916f00f301dc03d8385038e0dec12b807f2422293c0e0841908261b4c4518c9b1b9a0adc0058029008e01241098cf71aaa378c67282cb0b7a333402b82b50de20c8403c8c590dd21b9c6b691750e0e17ec8ac8d5b042a3a14264831701fe053468c432182f205f419042b787b201ec0e381cd116202fc6b680dd050e0a7c2f18ccd1aaa1f1c01791110f89070603f825700f648445278077070a071c1bd81cd0392376c018840d1bee383c1ec844b038222c405f8d7d01ba0a7c1628de71a8609c43218a5d158238dc0fe8c58838310447108df700620e141bd800b008e23046828e3719ca336c1658057038201e462c86e71afa1c1c2fd91591ab63a1426483172472348a0e0c17902fa12dc691407f89d2095c03b807b038e073437783d900fe07040148031005e00b44588c9b0e6602fc196829f0995070603f86ef04ae01ec19581c1056e21dc0e083d91162012c4b442b784ae1bbc19583d9056e22c402580470092328a15bc2570dde01fc19581c100f6072c0e682b722fa0cb40028e151b3635d42de86fc856f35b42f0805b056e01f2196c5d3247d0ade6c993130f05070603d8c9b013e07040e381cd0016015403a806f017e1f2414f89e91aaa01f46b682b719990cae03f86ef04ae01ec0e381cd07be0cac196800b00aa01bc3e4844b0c8602fc143829f00fa20746a88db10f051f266cd87c91ae90cb6195807f00f60cb443bc6431aea016c43b85e311664c143e4ccd305721f22459c64300f521de03d86431b350cb619585bb07be01fc37783d904ae01dc1c2837b058e0cb46b48d9b1b52016c43b804904e233944748b2e90ef01ec22581cb038e073401380bf040e0a1c40e8d50865b) (ReplayFast.packedGroup 6 0x33f23eec7e70fb9344e2ec8670964315840f147e796421f9a661ccc317950b9e11480170b360b9a10ec10317b9023e1ac821d011e09b264cc3ad193109361268338849f0e442a8908480e3093c39280710371342e0e181c514b102ee2b28119017534262b6848106423092633c3af18cd2ade0808ab6817702ec0ef465b8bee196a682c8c70e461dac680c67d119933f613c838f0dad33e61cc91c8919b0b641a088cc99ef168c9064cf58eba0bda676d28325ea04c2674c55f185133961d2838a91eb180c47a4ce18722325c64f4cdb86820ca240ec50310391c6e16c871a99132a7c5148c8902023e4466d8f4099bf2f2c1a18bec99b747b433b448f891e197a66bc6bf05ca0e2a628c56d0ae23142155c3a50555319e2b68c6699a74bac6164ab7820a2ada667c5990c7d325e0838c96999b0e5c65c4cc985c20cda598c4f71661331631286c299870d1c5144cc18cae1a2a65ec66105f132ee2af86c699730edc9594cb5820e198c17b4cb38bda16ca17ac66105e905ae1df816a9963195c974868a995b0b1c1a9837f087d260e4c1871699570d3c1e54ca985c20e2a652c2a519470124650c5cf04510bd610782f4993f0e442a8810703ad1bc61d686f0993b165c3384c9b80a240fa64cc1470ade0ca495181ea992f450417b4c9585520a94649c0491f45284e33e8a12991f231c8d681d899132bfc514813d17d932161d08ad69903002c096489b843a226a63ec575076a07aa63cc3a10cda157c3654a5b876a296a474c8e917d90c2e5cb8043061530f61de8ef0946728cc2858509187928ce5228505146531c62e785cb06212c860a0813d164131b612392b900d60b225cbc30b172e089a634c23f0591319e34186ce85071b04141416782ce058c0134c658bea01c416242df8d7e0b7a2fac2cb058a17d412a4c618aba45ea62fc67f21bd316e2428c05a4221312348c66d0d212ec639189838e22067a4bfc97f1306009a2c9cb970b260c2a5cbc30b0bb20c3a524c56f09fa29225c7c7fd0d9d2e36020812c96d7158c31286ca9147047c4514b558aa2040c28484a482d715ec0b581fa96a717dc34544d38cfe120427d814709a52cce2fc868a966304dc0cf4b2f8ae23092595c481006715bc0194b279eaa068a560c55115810c1e941830725b52b0608181d685fb0dfc17e82a48dff1af41ce86ff054a14e418286ca957f17c427a4aa382064b7252ec39d0cd618ac3624a4f8c4e192a0d0c1a10e4529262408032942719ec60249d985b60cca0d0c711034125e67f38eff05763fba4b4c06502dd23d630085b2817b158405e48f38bd61a2a477c6cf0c6e3092474c3451451234e27e9126919b04f419446fd8ac21bf2463c575232523060609280916718c432448b18cf218c436748a7842e0a9a451c21d0621226e08f830a912f012c25f488f835e07da0acc531255505460ac815090ef072c16e911e90cf044c09280268d230e7c34848418c120a9240ec141033d1f9e524814713a51f8608780268fbb286c602813f15e10af629283b105791f262108c248f8f0b0c18942df85be0e2a3e2c59b0b2e1a3a3d0c7dd0e691e261c5913304fe16ca37fc39d0dfd1e0e02583fa8ea300740ba4733a2220852392c067049d1c1e13d839d0006449415146ff854a0bec1c546fd82520792265c39f09951bc60a3856f03d502f61ce8129017a0792377c39f21fd1bae10b82748da709ec15246598c7618f42d94639875a1c9201cc03924f910be02d842e88e7102c78742cd881611ca044c089059918b606a92de8bc300b437545df872246f22c7c39d252d147602f921883b30e4c0ec40c980760322274c3a31f55132e2b0913682ef0f640bb42ff87761fba0f0c39903c1084e2ea821282970bfc0a544b787b222c2238c051204d116e1cd91b2889b0144811444b87764b8a0ecc55303b110fe11d91d887d308f4137826d0c82018c1644381816a0bca08ec0b7023900ce8c881ea801302540198008865b15bc09f81ea86570ef475d43218842153c29742ef86fe0dbc10b82a4856f15940f142ab8c5a1b2212bc6310c9d084e024829f0455073621f844d0a95052e07a865881ff016c8a440e780ca03cc0d281748187137c34640a5801645a203cc06b01b1000e05280c301d601ec32380e70006029403c8c7d108201ec64088b31912177c63a83d911620cb40238c7118be103c17740e7800602940618c5b00f231f403d8c6900be31a44208c6d065a190c6388c8901ce191c64040e78b76103c3e740e583d22b02061c003014a1e2403c8003014a31f442085410a72072406e8c7918ca160c0618c71081214b2065c35b04d9030e0e581c7039a07241eb804b22fa009c10488b710ce225c13681fd12b60d6c41240a5855601e403d8385038e0dec0e480e5014a01a40338087010a0b1406583df107a190469e80c32626276452e81fd1581032e03d807901ca02940348df306f60e1403d807901ca029403382c5010a021c032806901961b6c6c98ccd1ada346469e82b1030e2762065c07900f6039c9088def00aa01ec20a8ccf194a35c46fb80950c82032c6ff40a5814a014c22d80e1242245a4073cdf31bde10246e640e5814a01e40e585410a720734072805301c2160c0738971004d039e0e4852d1a6e33041bd820925ee23d41588d3281cb0e142a0837b0a8a))) (q (q (ReplayFast.packedGroup 6 0x1254275c2c504630dd41be8230892b0324134825b1afe09946e084071c7a0c6c1c1837d066a0e1c198c37504020b1c118c3c5173503261348da504b635fc041c2b3056238e41008cdc800309a40008df9000209a424a910f04ca370412d8d7f1b4a032469286bf06623374158805f0a3a08c404185dd062e13ac71e433184d2096c13280011b4a0f6424a910f1b8235fc3608547071214fc29b8207040238e406f85e5056608cc198831b0cb638f2198c5d50c9903263608061231a0c6437985dd046237dc71c4001892a443c13286c10efe000406485e31daa1a8c1988d17197e018c2778d2f1a3a17dc18a44ef8a7e150c33c831b09de08cc68e82b3223634aa351ced50bc61a8c68b8cbf0e7634bc18d82331a3a0acc1008d2a8e77485468e46a38bc61b04198c061231a47f411a86f31b8e372c1578bac8193000412d853f06fa374469a400184b609943e687d3229600042ee85e30192382a000c265092a1dfc88786bf00020cc476a8237062e1a8c39d85f709d713ac349473ba21e1bcc11a82af0d821df2351c495221e1bcc13286a31996371c1008dba8d47125488786f30106339c72982011c110cc612d8d7304b609946b584071c0503261c1837d04b60994203833507b2010c36086bf0a6e150c10389d70b6635bc2ec821f1b12032467780e7034a03cc2708ed280031a8c20386a30002096c13284950efe1f343e9914b221e1b045ce83310e760acc3becbad1c011cee1ba837d078a2e9a198c3870d7e0df415782c7046617c418b89d70d26373c27185bb066237d4248877d233e33ec70281a50e752e7612d8d728d4709943518dbb0f971a9470446a384b609945ce91890d461f2a663c5d50ca51a8e8c48cc70d46372a663d18906361ae47184b9d87060df412d8265066a12543bf910f0d820e1c67982c5173a331c76a82b31b22338a663c6c1198e0ad46c88d8499e70e0c1be825b04ca0cd41c38cf3173a08041634cf384b609943bf86c1055e33cc6c682b31ca636462f9863e99e709948c486a38d4a1a8c6df477f9b221a946d986b91b4248546cc449584ca09a435e877f092a36946c886af1b5a17643528db30d7236849008d950eca16ec2488331096600ec67944958fa21dfc132825b04d21f3424a8df89c1f063c5084e078d7e1a226f9c5970d112eb62f8863e93af1b0435f820707ae176c2d9449584d2096c6bf82650d820e1c2a383890a7e0df429b8543040e0f646f98ddd13ae38f432d92150bb2388c25e8e3b092a467c01b8caf01b60b1466e82b11759275e134825b04ca0f646e086c10d7e0df41c182070cf20cd44eb85b30bb21a6c71d4df7855e18fa4ebcd7f06360e1c1be85f313ad37ce1ec8d7f1b821b041c385470d7e0e2429f837d0a6e0e0c10385db0cb616cc71e83350be60c6c4ebc2c71c720acc5ce47cd8d82151c1c4853f0a6e081c6f983d90f9a176c32d8df68f9b1f346b589d71b6d1f361ec86c10a8e1afc1c4853f0a6e081c3e6865b0b6617cc70386a51bd9381e3ec86a51ca51f362ea85d90f9a178c3578d888f9b1f343578e429be737cc7038e0b2276373a705c5e31ae5381e36086bf040e0f5c2ed85b30be237da701c6a51b1937de6fb8dff8d721a8c6e54df79bee36fc6e592010d2e37226fbc6af1bee37ee3528e309bef48043528e549be736ec70087d90d5e1ae46e78e05240237d247dc5bb0b7237a223bc42b0b7e23ec23b4defa22201fa6f5c39b0d8d379e146919c9bc71e7c8ce4ddf8bae369a6edc39903b92e3e2ba83b30a4a18dc3938b8e9baf040c4c18ac09ba307dc2964dcd8af20eec0fb4c93860a324a263c0650082131a6e2c02f00f9370e02d807c9b7309a41614db5820e29a26d8c005212e36ae1788f669b53423484384111d252c861cc8b209903005c6404da78aaa1434884412385b60d34091461d8bda479a211c61d0845368e1c881d69a670ed40f744d58cf61352269c56f09a5228e1d68d32891f0d644514385872e4722172c2e5091d0dce1c280030c220dcc1544d9f805e00126cdc3af24b913361da84cc9b2f0ebc5cd4cd78396335a096c12d017d350e74c840b1d6935066a08f151e520acc78b4d419a86350482b412d803a04b26c9c3931705363e00a800b017d055e08781569b1717ec2d9478380960fda228c4510f05361e2cb915a9aeb081c6ba4d838ace1b2a37ec395238112261cf86fc822f122408b4d81882642b26bec62718f135e643390fe9acf0acc6b347a18f42184a6b8cd7121a135d610582a49ae3104c8504157891a055a518ca311df6482a6b6c70b07e61b542eb83109ad31744904862e9acf17949224a918206067a1cec67d15210bf61ce82fc8b53166c2d44d5b840e356a6b2c3f7002216ca16ec0b3004d045e16e81169ac7167c2d6862e82af0b740ab42258b2e08926b0c17301f51e261ce87889abf02fc0744d5b841209b26acc0bf01d9355e1ce91449aab174c1f947838ba61e0a6a9c37706da0c4a3f0c0410fc2024a6a8c2dd021e03ea6a7c5cf0f45352603480ea9a8f0ad41588fe89a870ad4158906c9a830aec8414d3d8b46165c33742b7816e0ada69dc53301f51d4600a87509a6715bc0a381ee9a5316bc2ce86749a4f02440754d238552013494c4d1f95aa07f44f74d1b8abe10ec3634ce18cc6338268cc503027e2ec419647e785b2) (ReplayFast.packedGroup 6 0x13aa040d253220a448a000c083240e0204041825d000231dc6fc84190836104c6f88df50efe373a040c08304b209741088dbb1bf2020410f822081031f2c041825d042237e412c8dbb0fa20f1c70080810fb10f1e36086bf23760dd41be83c684431afc35e86af1a263812108c207010623ec10f82210bb217ec3e585f90fa2096412e86a30422020c12e82590fa2081c47d85d90bf21f2c2fd8221043e1a8c29f837d1ba23512108c0750e76345c02c82110fb248746e3473b8d5e34b44ba91f90fae1f6490e8e4c8d4714dc2a18e85097a1cec0188dc11c76388c351931d233d1cee39d8dc90d5a36fa351c17923aa1a8a3e5c5f90106096412e82071b9e36dc6ee88fb0bb220d22fcc08304b2097410385db13ae23ec2fc8dbb0f9637e2040c7d723f202040cb8d3e91f71b0435f83d91b1520d63578de88fa30004041825d1906096435a8c6e8eff020c12c83750706080c25784b1061e1dfa108c031171506762a78481094210842b587c08107020c0ce821111e61a9c6c447cd8d7e179a349c21301d916de35f8b5284230004108819d0b6e1a9c64645e78bee137c34445b791e6020a11bc5bb0826489a108c211221e1f443a291f9033a178c0418267040e23cc11b83d700a2176c4eb85b70d2627a432584f50be22dda2dcc697000d16de02d85b70b72179c72184191dee484465b46938d2610642ff46938d82151c1c4853f0a6e37c470d865b1c3d08de04188f30422443c3e8819d0bc608dc209913a846f1a9c6f4421180b6067404182110832104c4798693043e08dc6ca8dcf0de61f3211bc3d70bc6016c11b83170d7e081c41a86f311f613d489c8b779c0a24de34b8e0891f71b042a383890a7e14dc7268e010cb61a5c72948358d82151c1c4853f0a6e36646d6865b23491a4e3498d950efe3672349ced50de61a4c3bf8dcf0f9b13d46f2477f85721132349ce171be2080466a42b980a20e1c1ba82b88bcf16dc2dc8e430bce386a108c0830d7e1af43bf819d0d2620d43eb91f90422016c041819d0d261f3437980ff055e37946e786c11b2120d647d883491e71afc35e877e8d27067404186930f9b1afc35e86a70efe36b2349c05b033a178c04186f30f9a1a4c18283031c9a34342dc802d080717fc2018dc28d27016c37985db07ae1b042a383890a7e14dc10386931ca6196c700469380b61bcc35f86bd0d2e1a4a3e6c19d0106275c2f885f30d7e1af470486971c0a1dfe1828d128d27344c72642118062370a0cec19d0106099c0008c831afe016c6d286931c721bcc3a2821123f20a1c03e8031005a3774683830308991a4e04182670d2608041338df88d271b041c3837d058a18fc2f98df8833b020c1338001190635fc6d2838706fa06746ee8df90822388c27a82c71c720acc6bf837d0d7a0e0c7ab81771a4a0cf471e8323174913d6360838706fa17cc10082c50c7d067604182671bf2275c04182671afe00046418da5033a17cc2268e390606341c0168c59031a351215cd25913d20aa20cec9d70be638e4143805b04223692041c083000209ca041c693010617ac10385cf0efa1dfa041c2070b9e1df427a86930106000436086bf13ae16cc6e78031033a039c15c877f8d42382215cc6bf0efd067635f86bd05721a2434584e302c206746fa43c7878e251215ccd7300b6382415c91c2833b067441744f589ea00041038c830b9e1df463b477f89c61a223bec6c10d7e0f64659473b8d721abc71646a3833a064c68146939b761b0435f820707b213d46e085cf196513d600085fd04e513ae26f86928637104c6e7408387060df41998001070e14fc35e854304e6020c27585e90bda0b1c27a831b1b9636346d98d2f1ca60c641598ba486370df41c183331b760e1c1be82c71b3235cc700831b056613be33d8ba089d7081c1c1837d0666000413985cf01061b0435f85b30a7e150c1ec84f507060df41998d731c12125418d83231a2d125633d893681cf37d46e7841118ed020e35f88f28003096c13280830002039c80d8494880f101c6ec840b1c19125624a838306fa0ccc29f854309da1a3224ad2151c160e0c1be83330d7e1af46dd8d731a3a1a3426491e519f61abc3458e050b2e12cc3374407881e10546e943359bda1a946db40e784ca039c0414331945208c657f81fd153d039e35a869d1b9500060008f5704ca000420380830662000413284071bfe020a000c0830002099412d833501ce37d420a8df081cf096c1be804304ca000404180e70462176c1fb8375078a1af423d8c30866b039c1188203096213aa118c06506ea0df41c182330bca06b427184ef066a0f148af8dbb1ae6382467d8d3f0636383a073c37d070608c419a80e7092a06b40b984eb09de17966f8840b1b9d13be29f837d01be07e2275c043070e0dd41c185db07ee48041878629045512561c1837d066a0e1c1ba82330bb636ec6cc8d731c1237d418d84151be21b6c91f83c51bfa0aa4653828f16ed0cc66fd8dbe846737d42078dce8463382c6cc8d731c0e17c470082b30d1a0c5c9218232810709a40418df8819336946bf838706fa0b1c71c82b30461020e1348da504b635fc13280c9010635fc6e08d2506320e0c1be8333070e0cc46bf8dc11a4a0c641c1837d06660e1c27540c984d2096c6bf82651b820e1c1be8383080e38f419a831b0192)) (q (ReplayFast.packedGroup 6 0x9541298f75062e0abc0d291771f7906ae2d2859d0c09039e1eb83d904b20ae42ce85a50c0a06ac1eb83d904b20ae4462822101ce006c009864507060b0c1c3903107b2419486a805b1acd0b0e11083d707b2096415c83830c8e06ac017838904c20c7416184030b8e0f1c869440387ae0f6412c82b90712098418e82c304420e0c0178647035642e41f6c5c1078f0a343cf82148713096411083d707b20ae41c186450c8e06ac1ec83d72142419486990d500b60a346f786f285870ba411083d707b2096415c83830c8a191c0d582ed05d60e2486990d50c0e0b0a1c4c59d0b5e0f5c85d8f6d217219d425c8671051a29f48a683a511950e1e0d583d920750e0e0d5833587b241f218ec1ab07b242320d5c3d707b206ac35b8da88357096420883d907ae088415c8645214e41e432383d707b2104485286070b4a1674302826104ce417c817805b051a06ac39f86f2857335c420d84112145096615c83d90b4a167418e82590c0a142c35b88291d260d6c4af431d87b23a82161c5bf007a0a343d08de684b30f641eb82c28443088412c431b933e198c49342cf934613e44cc42c39d2a103c75142b9857211fc11042b988fe09661ec8ea107b20f5c12c840d214109661ec90c484470f040fc422184420f641eb82228473104c74f4233804a006c009802108de25fa111ce9508123a7a110c41107b20f5c20b909e843f126c1f64211820a040453242059676297c08189da83f7015c20c807c835717043ed861283130e6487e41238af21612072c66d0245029e21680a6819317046f340bd9f7a07a478f40838aaa160a040c5591bd501d60288001096e49d2021c04324ed01c62f1840280130acc0044055836e024a004c05b22e1000600480010d7a2d72021c04d246d002600480710e16015402180010b9e1e8c7048c771b9e10346f886450d9a3802038c001070e0dd4038862908e101c623e80010a8e14dc22a82c308a5010e02180551bf1010e004805500020dd40388c9b0406010c63b841b1bea12bc2878e0502461a3449b404380020154004807108e21c2c64d8203017a010c2248c770d7a106c6538df5096233ec69f81d1031a26f2038c31b18ed010e8d18df080130024031806500ce01541be8387058a14fc0fd800119a235cc68e8d991a7e0ac4072400980860154000838706ea024c00483d70b3a16941138229070201c407082a900ea08cc3238df880eb024c1be83d70b4a01c489a80e124ce329c69f8b7319f501c61ba838300ea179406491f31bf10026000804301260e1c2a383750706002403880830102084464d40838a8e0e1c0008043001201c400e809300aa0dd41c1820700ea499c0db80830156164c11140838002010c04980550a8e0e1c004807100ea06dc8fb837506fa027406883c5043e28c44ec8d731b76347418c8b4080e3038406f809c80130004021809302f201541c3837506fa0e0c2a18207004e03bc041808101c2037c10f82e90fc203ec0d58155061617d415480710db637d46b98ca719a2373c67d820500be0f4424b80088103000402a838706ea062403acdcf1bea10246f84055810201d4000804300d2024c1ec83870a8e081c02a80e101be0274013821f02ae476a10fc001070e0dd411182290baa0aa2041d1f724ce03ea02ac055010201d40418001008601a4049821f080e06dc90a8334843f00041c383750311084690080c881070004041838706ea37740c4c4710c521c2a040c081010601546ee853f07b2081c29b86c10a8e0e242ed865b1c7a000464d81891c46084434c8e3a84230c143508dc08313020404180551bba176c103853f07b214dc36085470712196c10184af1c761a5471e408180aa106c04082030d3a14fc1ec82070a6e1b042a383890bb6196c71884af0d4e3952040c6bf1bb202042f38dec81031a9434b8db711e637a203ac20700aa31cc2ed853f07b214dc36085470712196c64880831906020403a8c7a8103080c20a8c7f095e1a5c646407580020ae4238405587b21b041c385470d7e0e2429f837d0a6e0e0c10383d1010216ec209807511f6196c2d985dd0be6062402a807300de01a41fe8c63067a0b3c62e8c6b1922322c19182bb040a2e845cf82390c661a0420241898102104c1038075081e102c0c486bf0d820f642d985f3191614fc29b85470712196c3668c908313081c35f86c107b216cc2f985dd11f600041c385470706150c0218093044e0a1c0c491f724ce06dc07d80270156027406f91db1aee348467f8dbd099247920c4ce0d1c56037c66c8da1114235ea064d267036e0c3a03ac081081e104c2ec85d50b2e16ec1e8831522420154039807500d2318c6358c7f190e323462e85e309ea322c30382bb01921f3464840c9840a195419185950e8e08e2040c0830102320c03491210002020c0408c8300d2010c04983d90d82151c35f83890a7e0df429b8383040e23ec32d85b3045235fc71e85f3031238442048e2323ee06dc69283371b820c740644189840a0ba4049817907a20e1c2a383830a86037c0708cdd195e027402f80270fc203bc07d8d07001247dc24b8e228107081c2e7877c8103104471180810f9a38f447986951c7502067ab8dc100021afc29f837d0d7a0e0c6928189010235fc199831913ba020c71e869b0cf638ec5a285d9240a19ba041c6bf0bee) (q (ReplayFast.packedGroup 6 0x24c95885131a51117e18d819a8713106474a42b983fe15dc0cd82b906370edc8a942b98b4a16bc34483f907b2402a0ffc587034b066c22d86110d7a4a4c2be80032259066e23f89910b0e15dc2b481ff252613dc2d285af0336144c344887116b60fe40e1812307b2267c4d485510902433c87084cf08be1ed20cdc2550b0e15dc091924d03fe16ac2d2859d004a006c00985af0042036494790fd0c9e18bc1ca812b071219c4344819b034a0c6c7c6419b905e0ae4430810503350ae625c899e84ab048c00d8013079603ac89e865083ff071c94981230b5616740ff8255225a15f494d82b907b718bc327425587320df41e441238b56169409183db04aa2592202c3bf03ed095620281ab0246156c9498255074e15dc87f92bd0d8d10160d581232526144c88e8d2925b62592091c497080a06ac23c812312c9125e24b8405035611e40919055117d125e0d5840508f2048c2ab85a50b5618fc87e8395004a004c09583890b0e15dc24ac51b25250e262ce85af0ce20e22202c4b708090dd61ba83c8880b10142d585a5092e125225cc103105d125624a84050b5616740098021017e18bc2d2859d01da0f2c02e8652896f11fc0d54497a51e18fa24ac4050b5616941cd90fd0c7d10160d592930b4a0f642d783d7092a101408485110a26255c34480bd817a19ec8554405892a221c20287130e3e296c0608496880b06ac20280b112c9125e0d5847f002600844b280b11abd12560d585ab0b4a41cc31f447181b203aa05ec0bd1289101e1ca91c887b7062431f422381ae088a15cc3db07ae0ae2202c851119607644a44403a5b612cc94143f98cfa125215cc56505710f761c88dd6879f0f641eb90ab1d56104c86e43c7a13e08e486343c59582040c593438987ae0f742ae84c484d304040cf41ffa5b6198496086270b3a16bc941818901fa454c1e58cf907520edc19f8307247a00dc46888f7125e2454445838f04f20b640e281fe8357257c0d5886b0b3a16bc4d7928325b60f2c91e8268870f15441c1c66322510e061d286270d890d261d29284866b11f4091c56302450c7664f82c3a53a128215ec279018e0af215cc0b708a906ae1e582b9039e009400981ab025606d413441ab87960ae4491831d127e0b6416181aa863b0d3c45d42d58abe07463138a7c83570f2c19f82b912460e440d581d105aa0bda0e8c7630dc220a418e82b91246073c19a81d10bbe26bc2a68a7c866b0c7431389ae863b0f2c19f831d120a0ae44918391039e070c0d580250026239413c88bb06b60d3c095893f05b20eac0ff82d587ae0f743308663135e0b544cc431da48226ba177c6270da50ae68a388ba83570ae441480fd063a21ac0d5810112460bbc4d7431d81fa16742d783d707ba0cd44cc8561098a132c18e433584d20ae4248851e863b4a0c33841e5874e0792187c3491e1108861ca822085730ae44af42f38aca2ce2177c3d707ba19b416ac55f09890b3e16c83430cfe3262161c35b11750ae682a88ba84d300dc4b842598abe12fa12ac6bd038e159c896423385de163a110c2db06920c3a084c109110d074642b838512bd06ae4cc81031051069633d89a883370e641ca884682470f6c1eb92d68213205c0fe88508147156435e83db07ba028a073c1230a59028e0e481a4812b0de48a9407f877649e201bc109012a00dc119859d01ce169405183d90c0a191c322826904c61adc815905920ea4244849828d00fe0acc8224109812a00dc11980a307b20f5c35b9086806f028c1eb83d9006e1acc8514037812a028c073859d07b2006c009840f006e024c06f80e1200e41fc7908ee10212419c15881ab207a0994847819b102e20347d286fd045506ae14590450e6d04261ec8ee120fe401c12f825b211e40f40cd828b102e20241cb83c506f20a8a01bc3d90146103c01b8109211d00de051840f012a039c1ec907f07b2401c06f80e1012200dc79041098d6e028a04ac0a307b20254110840f0812431a04ac0e70146042420481ab07b20252084c5a50b3a1814073809107b20f5c073826b210e028c7fb819b0796205a04ac26b0d6e422a02ec26b0c0900de1ec8ee1012a00dc2ce83cf0036004c0498c3907f23efc7bb810900ba03c40e885910e0240f4368822905e62002119c0e704d6039c00d83f9002630e405185a50b3a0f641eb91f30f4611fc26184f1059d08861ec83d72146105484f41c184d60f2a03fc28d00fd06962bc854a817b25241f089508147039c1ec80a3034a419412f908d04c602f20d2c3d907ae428405180e7034a40ec0e0908d04d641f4868840b0bc6431406f80e11e3e3b7c110851c83830cfc1ec83d72142069481d85c7007a08b405180e7004a004c048907d04de09543a99175042a379c39b81c105d2434c76f8f750256191c05b83cb25264314119894c84ab0b54169828b05623b7c06d8f1e844344448f141a58146039c134826507b2423405ec6b521a1028e2d2859d0c0a004c0518001003616742d283d707b220f4820833501ce024c11382290702428486890650816178c862883901c2037c76f90051e3e074404a8f750fca069405e40a38b4a16741ec80a30c0a4342051c3d920760f5c850803d0026006c073809302f2169420590c501c2037c76f907d200a3c7c14591e3012a1cc439a910f0dee3b54051906503a2) (ReplayFast.packedGroup 6 0x241c4d2838f038a15d413c8d9b0c6e26320ccc69b0aaa26aa0c8c925113a2504483838f038a15d416c867d04f21de43ff805d84ae1b3a029c67d128100461ba801104160064106801f00ba0e6c35f838b0006014c30886c9017d01762cf85b103221adc1e588e705220e541cc84530ce2169c2cf820703320a3c070805d0c22194a0ccc1b110561a6c103892510da26ac0808555033207f444e82ff0af2037c2c3445387960d6c45e429191ce0f2c35b81910c22167c008820b003216c4106801f0716151429c81c70a92014c05f80e108a60a440d886710d1e06dc93b92488d1f081c39681c7036200640e480230d1e05bc380882a8d1f0d3c347472d9a620a3469b47018e020a34675817b1a211c06678817b1a290a46008801906aa0d5c04941b18022008c0d8812a851f1c04148828f20511c0676c828d1db91ade0c883c907960e641ca88bd0b3e004401185b101960d3c8e28671040e1c0439686b70e8e3fc41468fe28e8f081c3bf87471d111dfe1468e910e8f0634415472d9eb63d9473285c1051a00bc6f147018032008c10388e71056249443686630202266c0cc81fd1356227482881751b99066679f828d1e75064600191330332064406588bc83230e6443683951356008c1cc8011025606441048207117a09c43a3892511ce20ac104820b0032007c3808d630c8e19042ab82c7249a11c2380c1010022007c7b1870105161cb23a3c023002204ac2d6859f040e007c41581fd0e8e21ec46486130c5e02fc48b80a11dad1d1e10381011eb21c046b1473b81ae0b120ccc5a70b3e0f2c02e819911791a3e0088019012506660019133072a0e640c883cb0b5a167c008802301220d3c8e281991086203c0fe887b123e0bfc30980df0c5e194a0ccc59f0b5a081c4738199105621b438081010c5e3d620ccc5ad0b3e004400f819910560bc4347828b10da1c04317872d817e3b1a380c1fd1356184c44e468f8d4e3d820ccc59f0b6219c42d3819924e242020ccc59f0b6219c41048011003e0a2c0cc80e101b602fc380868f10551c067c28f5d22ae3bd2347c5a70032008c2d88101020a05ec424885d0aba194c62d817510c61a3c5c3419984123bbc76d8eed1ac6455c23e8ebf0ca208047724191832222f41cc83cb10da0e641ca8011004609ac1ad91c5124a167c2d8867103320824103882b02023cfc79e8f3b1e960a2c760915701b63bca0ccc6b71ea21a9c7a5419187320e542cf82090022008c2d88207117a09b413880cb238a19c4436882b124a08241038e7302023cfc79e8f4d00b619046b38f4e8197082410380ca830f061c0c88183031a3cda0c8c1871cc205ec7374187832206640c38e5a8df702446ad46f98d061a0237bc66105ed1b6e72f8f73081a3daa360c2b30d9d1afe0e386bd074e44ca35bc8c9100e040441d46a58d463f841458fec8d470a441478fd88d372494331899a8d330db4199468185b2336a337d14d0a6a183a32dc66d2041196616581a7058919561dd91528c37051c1a1867f075a4462309c5790b25182e1e087ee8b5f16bc38946078782035c0f945f98a0a179e1f0854f0949130618383ca85470e642ad87f521fe373400982fe821309ec8ae82c52262042415144bd89821bec25e45e58ab216122dfcbb103d50b0e16181d68b670e8436345af8e3e149218ec551020e0c7214ec13f14910a6614c829d0715004e04b8047002516ae0fc85a586da078a2cec06f22d5165676a91b50e5912fe30485f3097d015e02b91ee8b27155c2c8c47b0b0d163e0aa815f035512ae2eb86ca8137182c04d84268027004c255457f802635922b2c0131af1151e00987888a87004c68d453f8026219a0b3c01302cd05460098150834f004c0d345378026186a28ec0130cb105a600981688243004c09044f580264bba278c01325d9049e00981268157004c05544eb8026471a261c013237510ee009843a826b004c09a44bf802616ca013c013004d12e61338d4e896f45a42d08426892f126c625445f809a40c21fcc40325250f6e258918287b34bac28d43d7808a0fd21e7c0131ab623d219ac05b1b890b7668f8a7880ab097c02a4263840203aa111c5bf007a0a3437c40f9a20e2f5207bc0f701f20db487f4211890a143425e41d582060752102d187000906ae00980ad05b9066e00980af20dd048e10882048213004c2ea81a6817b003c8f54037869a3e82012c0d725cd004e0cd8945006e004c0d5851112ae144c2d283d90b5e0f5c34480250179028e3d48790804b0cd41e740218782412200dc57b0445004e0d5801b08fe4a4c0098021004a15dc28d83cf066a02c42018d58804b11fc084401b88fe048c00d8013012619441358263021215dc01280a3079d04261ed858681474a4c0cd85590146161c084857725064af496d43db8ab20f3a012d2930b4a009400d85af0a3615542c38689079e15e43d6817107b60ce41fc8ff487b70f6c0cd834712210f6e0cd8816879f066c4b242b98182351c4bc4255816a0a8a0ffc393158106961da832c833706ac949801b0042066c2bf81a5251e0e1406c83cb01d606dc12a41a5833615642ce8123252615fc2ab85ab07b5066e0ff81a50336028c00d802124820f2c06c835b04a907fe2d2859d0c0a07fc2bb845f07f216942d786890572066c04080a32526006c009852d079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144053859d0126132427082651f3e47947fa4009822e3f9403a8f0300e640647a98d4b1a9a3a0401681bd2016002420c841b04061c2c8089015095a10f43ea859c80133fac7409019062a00242f9901c8013178c00441bda01601d47c48f0283271ad47fa411780ea3c0c0178feb1f12402a03ac0751fca00bc19a407581823d4c0c9802d1d0201d408b419383263a040de807584b601d480541bd83263a0406081179fd60ac480580732032176c02884f324e217cc38582c9022e3fd40de8f570d7106f67fa8feb00e640647a98f9f067205fc18c86af13e6407c90081bc822f01a41328c39044e08a408b84eb060218a20c9c5db00a201cc80c8f531a9635342c6819302fa06547fa8f9f202a16547f58ed50e8a47e40fd9011088a402c26e87ea8b2b39fc805458d8b2a0cd67f582d1a40e402a039cf5305a23c0c7f9900b24e63a04016926f1fd600bc7f2805122de080c03984911f3e05f4078842f0bc23fd437482670e0647ec65042d1a3d2402a11ac0ff1fd649bc80540ff805e3fca053c50f0b3900be805802f1d0249cc80c80a71e06080480e82b301b6236476840a7805e3a0480580a7200249cc80c82b11daa23643a08ed10eaa4844168828d000d029e0178e8101fe3c0c05380df2021029e07f8f03005e3a0411a80a70d7d08d6805802f1d0201a4205823481ff00bc740900b00d203fc80882cd046b45bc80c40ff805e3a0407f80e11da103fe02f802f1d02402c39b8731221e1bcc038d21f203900be0389019046a4004017900b01fe47a47814071846a40042e3802f082601c211ac05b201608d480c83350de63b5480e82011e050cd6017873f22ea478c0648ed12422001a11ac02f00b6185c19a8f03056243ac37486e722ea443c0648235000e163490891ab1da10cd68058201066a407230bc617202a105c36090108c2f402c2e685ed005e48847428f531f3e17840be86e918b245d480e80c90c82001a07fc2b10d92032400380ff20321904323901d2022103419a40ff80b6104c07f910f0c2d1b2602d87310e72443c8fc86f31daa43ac80e9019081a191480846c1a01647a4939925501c5185e01786168d7f036c7684335866a46d43ef46b98d72405235bc6b91fe912862a8810709411a96005916a8d470e9c6c1469b8b96172436145a586a21a32253c1f503e614c42d2444587ee4924222843d094e152a347c3051f450f36007800b02e9010e1e6826500850dce0e580ab06e513564ef8ac303fa2982084c3bd04f60b1412386bd074a042405581cb195104261d286bd077a09ec1b9918502110a662b684d48003000414c465b8a1e196a0eac55103a9117e000845e870f041c1c3421f8076087a11cc40b047108462aa821081cb0e8407244438aea34ca04dc443013515fe2b68d9a899b07142664565873e15922aec3ad1a0915261a28c5e8a8b0d1440e452b875a2332229c35911350e8e87e890685df0e94177437d8d7a339212ac3a304a90ae615c89791e020acc77e437b90262132177c6271ae90a461d282ee83cb190c16441998a224a4a0c8c6a51d9e1a8c764828d1d9505be2b18cc4829f14246eb40cb8ace0792008c5b100220edc2d3868b029e032c1dc83bb0752082400c802307960d541ab816f032221cc2ba88a5100a19f409e8fad05620acc789419190e6201433e813d1f5d053e0658011076e451c45540cb832200441dc83b707760ea400c8023033221d444e887b10fe21e413c82d9071e21cc065816f10060d040a7867d051e1d6c17b80fd02024a0c418428f8fe61d9c3b883270a561b020a7c3bb076e21fc1a082d90752169c2d8868b0cfa36bc7f98faf0ee205ec0a7420d87f233b20ccc19100220ee40cc88c3120e083406588a4841b0edc1dc88ed11d60b641d4880b027a0d041068769251508361db83b911da0d0416c838f0eba0bdc07e8101250620fa0ccc1c500220ee41db83bb075206641068291051e0dec01183b700320eec0b785b10b4e1a2c1d4837d101e19f409e8f9e86fb071416c8cfd1a0a201a148c29112810a3e065820d00220ee41db83bb07520a3c1bdc90b06fa24ea065c09101950a3e00883b707720eec1d488a9038a0b641be828e8523239c3f38924841b00441d4857503321c840f683b90b5a169c104863f057106660cc81c500220ee41db83bb07520a441bd820d06fb16c42d3868b0b5a167c00c801f010219d4828863f01b20df449889350c6e031c33d8f2c86fb071416c8cfd11ae0dd446e437b8b3e16c4492890b010219d48288919123a0dd631b80c714c50a4648f81c500220edc1d4893b05b20a3e67e88e0841b239c3f38940833315d400883b707521fdc0cc890b0cfa1b3c31b8918833300441db83a90b3e16c40cc820d051e2504408808103fa19d41fc8848851f1da43fb85750cfa1b3c4668637103d083600883b7041a1da430d90552526144445a420d8b3e16c44a080810cea06c62899292833306c40cc41cd8cea4b6a0d8d055116d06663b4893b1a0220920c8c19100221984040836d0cc2247c3318cbb13290646330801107720edc1dd83a911ce1a6c0c88d63124a22744a0890705b2071467e87690c3626ac4d2855d06fa0dec24282110aee07320c8c3bb076e0ee41d48199032211e44d5419983321a6c33085ad0b4e167c2d8857f13560844492889d1282) (ReplayFast.packedGroup 6 0x20b4081849f0f4a070c1ea83d30f7a15c44c7430f8bf64a4c288830f088a028c081882c888b0c3c2ed85fb0b3e154c94985110a1a2084449810103fa246c2ba83b5088a04f47838932861f176c2fd859f0aa6070c94985110a1a0f541e985371042224c0fe8575076a1ef42228713027a368c0eb893312360e3418745378bf6167c2a9929309ee0f441ea849f0f4a028c29b889e8147167c2bb85590bc6028a29bc5fb0b3e154c0e183d50a6d167e2fd81c32526144428684f70aee0f441ea83d30b2625ec40d85510206127c3d2859f12ed14de1e985368bf715dc2fd85ff08da15dc96985ff10a611bc42d45ffa52614342ff861710be028c43746178ab618262bb92ba8bff15dc2fdc5fb0ab64aea2fdc5770b262152051c54f0bb64a4c27b83d107aa0f4c22d80810c22198405145918aae15dc2c845e388da161a2eec5770945176e4b185bb8aee03fa2d8c71d03b116b60e1885a8b4f21bc2a989848b3f15c43de44ad87aa12b22cac66306e5163e23d902c8a03269c28089728b1b012c8894565a3ce45ac2cb800b07ed150e1fb82108a7f0fd41f9800b224114de2ba87bc8a430c0493644bf8ae2262218bc317097d1476346800889eb1f0424f40a38866028c24e44f18cc24b6a275c6a507e9135e0e18774863b198c18e44bf8d1a1a0c00444ad86021ecc26844738cf611cc1b944a58caa21ba251c5590b0d11ce26787b10f4911c61ea867b09ad111e1ea868309ad11160e283d507a614bc39481ea8883251c944884e88770f44040866106e603f4879842f95ce21521d1cb0510dd0dee1ea813f09a10dce251852309490cd663c866d0f8d0c061e983d50ee90bbe29185210cf6133a168c34506862812166c06f20b90af60cd872f01390a8e086819a84b7111c6aa423782b64b9c0dc80cf01a6048207bc1c701ee152a11ac0d7059104260848235136a041c5174235820204145534109950a281c0818bd080230044084422980220dca009c0110025089e008858e8447004425f421b80220a8a0cdc011033506ae00881aa841b00443be420b80221592104c0110a85081e008853e82cf00440b34151802205420fdc0110a6d06f6008851c82d300440b441218022048209ac01109e9049e00884f0822f004409340ab802202aa070c0110875037e0088134804f004401340018002089a030c061244901ce0ee81df06da14c40fb40638c6e0af2029c47f01d5010e0db9292804715e496940198c8e4b02008c0190022008c0218960804700444ad855b08fe161c2bb85890046014c106896080a7132c28d40118416081c12a80108033045c00c806300220e5c1778cb900a5018e00c895b12c2169c2d880ff0aee018c4a9401f88fe03b200cc11700320bbc008801f12b60bbc00886fb06a624a41ac890d05b2024419f855908fe03ac55280c112a64a940c98882803f0bbc008895b03260dea00cc1170412081c0fd80191106256c039837b037a09b41ac8929067e11fc48680eb05b20304952819912a500661e5811700220e5c1d182af040e082c15281fb0412006400f80df04e2191c23840df80220e5c1d182af01be16b42d3826b01c218fc32841fb92c20e1400841cd81824a920dec1170412081c03992c906f5064e2bc80fe822f22f445682ef002103fe2ac92ba81bf082c10392510021029e1d0867480eb0e7c15b4073915a02441bd40718cfa0022029c5a70b621a2c029800880c71a2402fc67b0011016e1e0837c8087167c2d8811b259a0732018c21b0da500be2b186ca805b194430486528013018c80c819300c640640049001005a104c740840b2022402c90f901d00d2103c80a85bb036e03847f98ed120863f948d5802f05161cd47f587550bf62db418a8f02805b018c80c8193201600b4004900100c6406402d800700623f941118ff28063402c01680092002018c80c85bb00be3a04021901f00e2452c2ff87d723f208dc2488031060a029a02dc043203e402c03a802d00c64064004900100be3a0401885bb0c8601cc80e8ed10d6a3fd47f9875908823f9402d80591fd639fc7cf404380c6010a039c0632032037c7f280730325037e004900100c640642dd900b005a17fc3eb91f900be3a040188071229608dc2489175042a0ba4053d2e9062a43ac781402d80c600b480c4075a016018c80c80092002017c740803100e2452c5568237092245d42dd9011085a1fc476880070d661ad435390151fea407c0398fe5042a0ba49748e851f3e0164220802d8bc600b2039c305042501c63e986e90012400402f8e810062018c80c87d921d6407478182012015017e805802d20163fcc03190190bc60024800805f1e0601cc06f8ed108e6404202fc0092002018c80c85bb00be1f3c038407380c64064004900101c2036c8088ff3059a3c0a031c0631d0249cc805406385a23fac0318ff520163fcc0178fe50b9e2162031d00b00c648ac7cf4063a0160b447f58009200200c48f48ff3085e3c0a028c0c101d5002600480512032498c0318fe524f640547fa92470d62407a031c051046a4062028c009248e407c0318fe5040612c4028406381fe0cd2028c6ad202900260048ff280871a9c80c402da40e3faa004d00b0012045c7f285db00ea3c0c03990191ea613cc385802d23b6405424280430d6d00b62ed92710bf63fac27985dd00c6)) (q (ReplayFast.packedGroup 6 0x1e9449e87b10ada1a0c267443b8146265c2a78980886f0dec2534433814626b2211c3730ade0714051840587a20f541e989ad132e2604941854f01fa13d21b9c0a306e50dee069837a87474b9c073837b819e009a017c02f0146209a15ec0e7077e15840f981f902c614f40cd82bd0441039e06992e0805f00bc051886901ce265a110c117208d039e05189ad0cf64a0c1d3856107a2100c96d914d0cca12ec09a90a10bee42f2017c0a310d2039c05189ad0ada12441e883d50ace0e9c8e590ff227e03f4228802f0cc211ca073c0a310d2124426483a30442039c2b683d107aa0dec25687a5093e05ec7fd42218992124411043a381460f4428b8dd481cf153c0734373a51226b2187c0691b0e13ca110c0a30a31073e082859481cf257458289808147073c18783d107aa028c2b680e7038615441bd87a506e60e8c27c8445086e127c24e81370d0603f408386611b9a2204110887c874715b418087b3039e0c3c4448dcd026e111422384fd125a499440c4373814615b418780e70aa2070c180872106f61c4c0e781e7076a178c1b9852d10321bc464f892d250e244a1b9c0e701460c3c2a881c309f214da073c0a3061e0e8c073837310a613e4252861310650dce0738b05039d039e1d180a306e6039c0e783d107a626144378e450436027c44f8435038a0dec3c640e7814615b41b981cf061e12441e883d507a6156422d86111aaa101427b84f901ce259c69c90c2880b073c040866108b618442b6830f07a20f541e9849d0f4a1eac3d8837b0f2613440e28433026e373444643a381461014187854f0ada073c1e98423074621544c2821b031210ec44688fd0f4a031c31b879708d50e8e0e78ae70745108e4c78ae712ed1016187854f09ee13e42c4897310a63f5c4b340a3839e0c3c051840510ca108c220854f12fa4a244d344418146073c10d8895038a391404f837307a20f541e987bf0f2610d405b897c880b0dcc0e7830f01460f4c0e18551080a0c043cc898908ce119406086310c6e24041dc910d21f9101605184be86e70c3c20285510a9e073c1b9886f130a10be05b8e4486e7101418785510a9e073c21781cf0102198423684050a9a162427b830f0a9e028c1e8904f01fa0dcc3d287b125120bbc4be440588da028c2c484f7080a25b422085870af2129444444418ab225ca202c46d080a161c2bc85690b1213dc18784910146110428d847109ae070c29b44d7906612960e2853688e3073c18783d107aa413c1cc80fd0c1a127c3d287b106f6133c0e28683110111060e780a3131211bc2cf897c880b028c2ac89a70aae11b42c484f70ab614dc0e1885508de16b20e7c30f01460f541e9894312aa13e40e788150ada1014442857924ca24ac34184cf0f66110423680230b0e213c2a684d68883252c0518955039e2054202888524ca24ac187894309f20f542b68683099e1b743fc8c670f6e1b7c1e984670c6e030430588f0880b071418785db0a9e154420241cf814625540e7884f03860c3c2a8810307a2250c27c83d5093e1e941bdc3d507a615b43de41cf861e028c4aa894309f20f441ea81cf08e20dec3d987a7093e153c202c44112c50dee05189550ada0c3c4a184f907aa0dec2688885026e05042bc840488e3156c18780fd020a1bbc487443787aa1482187c0a30b4e0c3c4c980a307f2269a187c4710b4e391404f84a5061e108c1e883d50a0225ac33d84ff099e1ecc3c7899d08b64a24308897b130e11bc21b450183c2028c1fc889f105a140433d83b506f61b740c487f9131e24242d8c6370d9d169e252830f08e2108c05183d510be214c432883309fe19ec26787bb0ede21bc1cd87ad108a186c4258cb9106d1296187847104361292238c30f129e213c1fc89628847028c2b6857510ca086c44a4405880a24aa187c30f0b6211c44a7894712c6108c0c98884884715b41ea867b128613fc26786dd0ff215541da86cf0c6211e456b862506e21b0c324842301c21804457447188e216c433d856d061e073c0e183d50c2e13fc29b84cf0dba1fe42fd85a7111a0ed4367924111fa18dc4bb45fb88e22b9c2fd4617861e259c57389728bff0ed42f145fb8b6219ec2b683d512e6267444f84ff076a133c3dd872908f21624289882d0bc707f419644718b62073c0e18dcd026e11c432a86130b4d16c6051830f12fa028c4aa859f95ce269a187c1c30aa6176c2cf85b1072e178c2fd80a30386154c2ed859f0b620e5c2f189930aaa15e418785848bf7028c4b6855303860f541e988950aea1dd44c4879908de119c23280c1018e18c48e889008bc7176c051853708e213fc28181371032373429683170c1a24b22d8c0a311be16c446745db8146250c4aa85b189fe14da2cfc5530386028c2cf85b10af237342f28137134e11c61ea83d30ada1ed423845b18142154c0e183d507a616c42b685370a5e13fc38e852d03b116c62a981c301460f441ea83d312da22542ba87bf0f26262423784348b3f154c0e180a307aa0f4c27b830f0a6e264c44a85130aea208c29781fd0b6114de1ea83d30ada19ec7ef430f89ee154c0e18dcd026e0c3c222c56d09590c3e0518655134d028e1e892930a1a176c2fd859f08520c3c6e692eb09c2138c1c280a31266236c33e80a1215649ac77340a3a52617ec2cf85530a2213dc1e883d50146) (ReplayFast.packedGroup 6 0x199c09a41e39442279c515855920e6271c23f8bd31366076438987170e3e1fcc3d48a5b01820e7c50281e3144e15dc8168581144a13dc08386630bce287a0f1c575076a19ec16783870d9e28445128631077a193c16482cb0c3209240f144a5894a479a2ebcd551e16194a1cfc3a10d8e45343358667037a04d432885ef0591078e1b8820882270e7c37781130336078a241c2970906064c51545ad940628245038a0b0842031c237863889070a5c5108a2b17a6271c4fa89e713660764389871f0a4a288a230c5770a350a5e5148461149a27fc51484830caa274c2ec82d5148a0a5c4dd8c9f0b5a1c4a241ca290bae11869208a4c82d318cc31a8461090605a421a45d7949a175c4e986551451175e4f78a4d13fe28a42eb85d9941a3c1c50d867d171e29022ebc9ff076207142eb8a1b06860b6433e857508e21fdc39087690d9e296c15d83268baf0e6c65c89e28b5b1c7c2928a40858309ec11e82c119ae02aa208d0af21c610447574031874a00c22d5d169062a3522018c62b006112962ce84a486fb09ec1de837c8b4f26cc5128107140912962f9920705910cd619a85de825b04b42ef44898a461b921a5c34b150e0414557434b8202040c5eb4033875a19fc019420b8d7a4a440ef820a825b04041a38982808f011c09643358202260a17ac1410d06234a152c0c10b1507ce1bc929482530a9417a86ca80fb0b6c09484890d220d2c19a4013802601f2098d1d5199204c20efc0d703bd059e35e913f25ea082c05481670c0d07960f292c083bf0efc0fc81f30a62077a15ec0d718ca181a0efc0e7057a058c0cd87e301c601040ef420ba27e02a494183a70ace071c1df80e70336045c1058285850a1864252405f8d1a017a285d283227e02a4285459f815610da285c50b25b5165633e8a1c8b1718f4634424b84960b22009c0130dcd158606880d5004d14de11d91970655091e1de82c925e6091c08b4521816a10da285c1170cd2199406a8247037a0b2208ac399164204540cd42df84c21942001c8770dfe184431580030e0e0b7c05580d50cb10f5607480eb007e02fa182c39b0702189c16a82a9054a324c2ec830507aa142a28bc13d068a16fa283c08d04e1090e121865289230e6405a82551a46376a0fac27903ea0762238c3b30fcd0916960861f052e013496d861901c20e648aa83b7079644fc08a836103361804122808704e1090e11284ba81ef0cdc19c837f05c20b8c121824103f603da134c34704d1073e28381ce87a3198c1e8433587420cd2000c5d500010c5e01d925681a70e44069406789920c5a02ac06700a90f9e1d783e6886f0e94238421f8b86087a211c3550ce50a3e1d9828e87cf050437c412382f2048a1f2c3a50c4e1b2a1eaccf70ce907d61c9871a83bb0e8409386c6839f0f840e7416987ce0f941ea4125874219ac36240cb82062f2204dc57b0846026c05780a906f605a40fa409b8af6108c04d843702d20dec06540f781560aa204dc39f024a0772017c57b0d7a4b042b3913f25ea026c07b802e819707e41bc84910b550136115804d0092032a173c2e70be913d627a863e807301640be80388a170e5c3138a4f04ce0a92280c2e3067913f689c85f1241913d613f884089e70e5c2c582a485db0bb46d544d184921342277c663163d0966242825889af14c490744d18d0e0ce225fcca5055112ee328802d0c7d103e20d840f1d2d12b62af865a894f2fa45f383e117c9016e13d805a894b11d435142d185a2129210bc217220112965088347177912868ef8bcc893f0d145a041338d0e1a14099449d8766365a248c5350139122e245865e891b00742468fd288e7058401b44718c4e44c21bec2e106f9112e00b800b02610a1600e80f50509111e33e8bea888b0b641a18ce0888319f45a240838a26020a202c3e108690f561ea8404887719f45bc44338cfa13ba009c0130da1101600987c287ab004c36c43d38cfa2ff21e8c50909410dce20f84588147028c60343018cfa2bba14bc56703a10576308830d041e0a5a051c68d00e101fe2eb83f28027028c4ae80a3002611c441340138146004c0e183d507a6262c2b883011302154c0ae852f0e261ca41b989a100fe22640fe8525118e177c481893d187a24821b9c01301460c044c085530386140c29b43018146111203fc0a30026070c1e9807f003603044c589030ae218dc180415d8146004c0e183d507a61102069c101068e44aa009c0a30026034c4cb850512dd034e051886901a607844ae40d38146004c413850b12dd01ce03992e5023204341bd407382ba4b8c972807306ee0db406990ff1a76066a017c57b06f607d421985aa8027028c4ae80a306e600bc4d08013104e112c0f08899038a15d458284048027028c4d680a312ba4a0c07e83a70ace028c0098899038a15d42748b0511c60f442238921087624f40518cb9117110ee1da81c501460b6433e852b0ed233f487e890287a3028c1e883d507a6265c21d84f488e3415445c4447890a15843368c7902523014244444595ce26b2220c7bd0ae2262a009c57b00fe0eec89f9283002607da219c0a902d10c06180879908d5108e246816502261c22017c02f06e7028c434402f805e0dcc9668432874705540af819a86e700bc1b98423086610ec941810d01fa4bd405183d107aa265c44c849f0746))) (q (q (ReplayFast.packedGroup 6 0x4ba409a80df0a010bbe38f87f314b631f40608137250222c4230420b9986082c186833101ce4bac1df8c5117022f2c5148ba9153e3094616838f0766040431b867b0a061b3c3fb87f90e2a1e9c36e83871852157c1b48c1d0c4a11f41f8816303ee056404f82ef03b50fc60d583f086d32a7c0fa855303b50c365c08bcb14522ea454f838f02020c349758aff184a018e0318b8f0a4a1a5439087150eba4afc0e9420b809a082c1d3913f01524a0c2f38369022d179e1d382b7183a30942108ba90c6e2bfc0638575227e027c614854f0bc611a43cc92c10f1e47722f1c46f18250cd61058aff074e30b433d813f0a060cd422583698482021c13886012582186410443359796045c8eb8c290a32198c7e583691f990c365e58a9f076630b42b6867b0a06309431b86cf0fee1fe438a86dd05de177a0cfc101033e0c3419a41f9979630b40fc8a9e8bb70b640e287730a55176657881fd152516b61a084cc8ad715ac5064595950207f456d456b95c607f45444547959207f453344898122445a0dfc09106a606fc25981b8861b122438642c38aa20b6c782830d01fa19841614537974615745cc44cd868e2f0224ac1ff03b23122241c13d068a053a22cc3870dc60cca1f8c45708b20fc4212802688cf0bdc3318b6288cb0d7c026827488c30ef429b404d874e159c585804c84ff1bac13f8667079d1016269918f114504a63ae86d704ee04a219ed25b04a60cf207bc3a5222a03dc29883e481ef0efc975815b06a608dc07b8369a5d2496a16bc5310691057616b83690742057436243d58ed21dac36b87f904ee1b3c318802083cb159c1d390ff227e0a8c06a862d047a079211bc09106a608da1bfc50f03750dae1ba8c24839b07340754333872232d2127c391049e198c64b42cf8552038c1bf827d11f20cca14bcc2d0447093c94e8386843702140134129874a04a208fc09101c5043e087811f004d07e60ce8c2883eb2e040508a9e833b120427d831c81eb108431b83d480ab05d407a805508fe06742bb905101fe161c2eb855b03f20eec1e48395147607d451a41f98aee03fc2968a3b08fe15dc2c3855b20a2175c07f81f5228e27920faca4707c2291c4de8673025e283c33181071ee106760ba80f508fe067410d83bb070a064c92683c90aaa0e541118a3a833b05d402a80f503ea28ec02a80f502ea07d40ce92b5251e07e20cec0f508fe01540ba81f50a5a0f2c14b819d094a292c4f28cab0d1a290c121c46f08c1067612182cf04d60674075429780aa03d40ba81f5031207e48aa419d833a03b20fcc3b703f1088e5078a4b13e226f417e8a4683eb49048a983b7044628e40fa89ca84470dac8a983b707520a5c0589241044626c44e689d1138226fc4e281c30aa60e4c210863704f20e7c2bf89cf0f5a270a111c36b22a60edc346829708b6187c30c8081016249041e5929308fe071428d87ad01c219941b0852d0c0219443188223080a1084237846113fa27b45058a19018e11c43cc846888c319ec8674405936e28fc4f589fb1412285c1c982790afd0f562a7839f8cf612043bb86ce86d70f2c949830709050d962aa849485fb0e1c94e909c852f15b42b88a3e83f3290c52589d514020dd450e41f5946e27e41ba8a14833b363c04b80d882eb015407a8a21033a26cc515819301fe2b442b48577144e02c44f380a10842064c4e383b50aa611fc33d8a1f08de13344fa84a5219e1a340ba86310f3604c20bac46f0842193c32886110c3e10e43d1878d0f2e05d20ceca211456064c07f83f925264a0c96d89c70aee289427b8a2301fa19840e2819d144d078e23f802282eb1084237813108ce18c446041538a9e1084237840481eb2934514865514522934920915307960de41828a4d145227bc1e580f5141a0d544f140f59452454c1db8a1b0cfa49044ff89d30aea0ea40e284710fee03d436741318ad61084237846481eb18dc5204067869214c41c081c90c4e1af452e82fd0cce085c453837903f2151c06e86010ca5017e94192f5077a33b48ea813101ea0d9419e4055852e078c02a928f01620e1495a83b713aa28045218153143901560f1829700be490451d805f20e649044ea805f031249044de80550e26176202ac05f031243f41da857506e20f2c949847f07721c7c0f680c1058a0f54075800d00a9017e0338a3b01fe454c2bb83b700be28e20a9c67d171d019e1e5839f03ea019c0ba815307920eec4ea4175873e07d4033847f06d60f2c949824304d603ac0768d8f012e02fc06c800f1b9a05d427185950011019e0c9806701fd0dae2ad821b0b0e019e4e2857700ce27420fac39f08fe15d41da81f506d611844de85ad018207b439087150bb307644f845ad81d20f540758d8f001a024a230c3cb06c24a4c07f87ad08c10dae1cf83cb03ea0d84949847f0ab6132c96241f5873e0ed40e283cb06aa17641b589bd141e28044f881f514390dae1e58355076a03fc2bb868d0012176c2f185e706d616b22f3c67b13d90dae1c881d90e261b8438f836a8bc719ec4fe436b838a09e4292836b05b2285a2edc67b137117661e58355073e4a4c23f855b0b0e15dc3468009090619ec5254483848a146a1cfc3cb069e0edc8a989e4859f090c11282cb8c9e17a46678604844b08943c341e3852e078c0588a2a83c70a5c0f184828493) (ReplayFast.packedGroup 6 0xe3c2af8091027618442ba867d01e611b46128421029e143c0b187f70ed21b3c19483270c6204dc116914d03760b2494f80d10241058e54f85530e2a1e3c1b4843501fa0f7c12c414f98262fb43468c2d094a051c86b9095035e3f0a09dc091259a2a7c60e80a10aa60b641d6838f0cfa03cc2368c25084210e43c687950ece1c7430d832906d230b409b80fd06fd03ce04892cd0abe04ec616850f090a4b3c07580d101e504ee16c81cc8273004c00c92cd004a2bfc6858ba917da0eb42ba867d022f11c43fb88ee804b00640098025046e2d3a04cc55f0d86193c3348665037900960128ba90032157c0098099169d03ce6c780bf0242225a070c0d125e502661de809106a608ec97c826d0c0608ac02480ed0c8a191c897914c804b006400983b315fe00941578b4f08fa18942af83531a4e4b3c04b8227037e1b2c47c804d86de1a62012c575183a2d3c6128637004a1b3c33d8c2d02c2143c2444025884218dc06385750ff61b7c235401980260064012865507360f2c573915321fa183482a833f07522cf46858a67009a2ed45d18bb90142017e16c824e809b09e41c78b4705b21dc43ad833316c500965e5802519be0064009838f009a30a454f8bed0cc6041c0e182d905ee11643ad8c2d25c6006c1d48ba904f21dc2026c38f004a337c00c8c2915fe2a7c5f68663020e0ebc2ba82d90cfa0bdc127875b03ea1fcc60e86cf0c4a11f412b40259796004c0268099004a2ea2026c01900260abc04c815b222a0efc97580e70a6201343128ad70d860dbc974805f0679026600c80131a1602642b1862508fa2b5c361836f06da11d46148aff153e15d40708c2d02c22d3c04883530ca60cdc34283ce81c3154411183870902027c3d283730f79026600c8c29183a2a7c331909d020e1c5c3d480738bf2304a02fc515091101366148c1d153e07d414b40198026159c1d39283227e03f404f80190796415453e90fd0c1a0cfc3088b3d166a0e3c5a382d908ce1d6c3b0874b01c100665e5801300322fb466f913f250603f41d381c70d7a0e3c16c804d17520ebc13c92db258219840a5809905ee0e2c3ad876307861dc43bd8c2900e6149c1c18c2c809b004c0f28b4e80330134009913f25060a8c0448b4e8027006432a801315aa017c5bd8b7515ce0154079824505ba1572079c01300322b9c02a805f16f6195456a813d16ea0d045c9850901e629e416e83dc81e7006457380550026017c5bd865515aa04f42b3904f03124b6c9608ced1962112c5b792e901e619f409a91611f5a3ebc67b82b31fa9004e009801915ce01541cd865500be045c09d855f0d8e198409c8a890ad62b8c6478bd88273342c02a838f05b20ebc09c90fd0cfa165413c87710bb61d6c0698a58827304e4069875b0ec61c7c37088c703b22c3a09dc11715ce01541cd865502762a242b58ae317ba0e4c241413b875e342c02a838f06820b6409d90fd0cfa165413c87710bb61d6c52c8333163904ee09c84950e261c5c38f875f118e034c3318b1c8273157452c411795ce015432a8567209e062496d92c1048a32c41e5913f25ea03f433092e90c22112c8ea833f013e02a48b0811715c62e6409e867d1f5a3ebc15880d91df1045e1c782d905ee1d6c3b087670e96038456d867d0a55038613c82950cfa0a3a009c01915ce015432a805f002617649608619227e02a457392db25060e6c87e8ba30ace071c97a865515e2015435e824519624ba46018ced089647548b0850901c22ffc06c863f091a031c31b8d4109ba3c92070c51914261f747e640138032017c00940df8a4a2ffa009cbc1071e2b9c5fc865515e201541cd84cd01be2a4c08081d90e261c5c38f875f0026157c53e86c70c32198407082f706ce2d1c5ff85750a4a07b41528ba280272a4c0ec87170f521d7c389871f099a2f041c789391806053c67083d1027604e41b38529002607b40628bfe81bf19541228567209e062496d913f08962e8c97484750152458431f80d9057100665c08bcb1452006454f81010386017c5f680df06be058c5d4801b022d058e33e83af153e04040e182d906820e3c13c84710ee21da4389875b0a920ca41b480d3185a04dc60e86610af607dc1b68b6a822f2fb433e83af05b20d043468c2d20ee0f9c3b4838f0eba0a2436b40df80320cc402f88e906be3222017c12f156e3d0200ccb4f00be006489f80a925060d7c47492db258200bc30c80df0d1a12d45198a132135006602f804d00322d3c1d382b702ea44fc054928306be23a496d92c107d2457c08b8cb117da2bfc09e867d1f6100665a7913f01524a0c02f835f009a0f0c0b18117010e1194136806d003203aa0b1d283074e071c35e828519d9037e07081170c02021c232405f8636017a009c1010cc614245aa81cf05f20f1401e801280bf2d3c10583bd02d6058c19881c70ace0e9c026850b250644fc15b805f19da02a40ba82e105060cd434380de82c708ec06b823501ce181c19581630502009c04680e301d6012446a416b841608ec0ef819101ae08d42c5832b02d618ec1b8820903f106461058a2917962e040ef8a9f020230942b8838f15fe0bbc38981d903a6307404f862508fa115c226819085df0ed417741df984a15c411d850b03be2bfc1da83a70ace28a45e58cc3077a30a408285090b7e04dc96d92c108ea)) (q (ReplayFast.packedGroup 6 0x9ec1d281c90042035c1e0805b0c760b1417382c10062130a04ac09517522f2c5f68019153e0e440e180130c4e0b641d5805f068219f461285710c6e1b3c3fb875d02520ccc674402f86920cc42af802e812b004c313805f02f2330c04a8ba91796307457f9291153e30940e183910202154c1d985710c6e03140ed809f25d60a9c616820f0cf603d43678c290fee157c3ae8cbd07c9031631b857107661c4c3f986cf0cf6334a04ac05f02f2079c5d48bcb183a006454f8331072204042a980e103ad00be0bc812f005e3d0410e8a8880bf004c1558013074a015402f92b120aa07cc1e4405f8026015402f8b4f0c4e085c048835904fe08ca02fc013019e004c04a8011086e027c02f4011802203542cf822906f902565a78013019e031404f80950026017e948805e818b01540098627074a0a9c154821906f209f40628aff02a20b5c0fb40c58026189c1d282a904ee025424e9291038a15d46128ba917962a7c5f6867d0c6e0e44881409580aa0244009929101ee0d4c57f8575018a027c04a8c1d037203f46128ba917962a7c21080c70c6e0e442a981db0e261e5c2f18468819f157c1a4409582be0252062c05506a6004c07b80910c4e0e94154837904fa038c03c82ce812b0554055408f879601f604a830480bf2a7c5f68c2919be017c5e54019a522004e00983a115ae004c00c807d02f2023c3d6865517262b5478384c116f629e416e8103027a0eb42848345013715d42df408f80322e0203ec019002601549588b80804b15b417a40198032195400984c12562015401291470a8d009600980192562015401287ad0caa0e8424a87130e3e01f433e88c7011e47041aa8ac8811f0ebc3f980190caa2b6c0478b1680fb009400980190f5a4ac402a84950e26195478383a115e201cc5d191c106aa2d1a039c71f01bd009600980190982451c53340198026006460e80250f5a30a40398bed075e19f403e809b153e0e4c08183690e261fcc00d8ba9184a023e2b885b080fb2fb433e8c290a12153c0bc868d185a14642b68141090238bc03e92c680e7004c3d68c2902ce2a7c0e1839302060da438e8d0919a5009600c8013074201543d68c29004a055c97192e506ee0dec2298b4e804b004c1d08055004a2fb433e8b2f183a046c54f8553038630b424080731752181c612813708421ed49634073985a004c02a83a1004a2fb41d78b2f02362a7c0e18c1d01ea3092012c2db25ce056c073834d019e043c0794019802600645d4802500e608c42b392db2582044c335866701aa04d40de824a80e7307400987ad1852009400c8ba900e62fb457f867d0aea0eb402a811b03ea309404786cf0fee1e3c072408f97da004c3d68055183a031461681570c62045c08f80d101aa009c5a783a1011e08fc24782bf0cce049c09a866e823f004c02a87ad169e30a45f6867d183a0d642c58c131ada0f8478c8f1d0d56330478d41178c62015433e80c103d20b245a78c29183a047c11e858b24d645a460983e10a0a42ac7d984e32141031600987ad1852153c2ba81c50902134c03ec7b30f921dd2012c019175201cc5f68aff0cfa3074009807d02ea231c390871503b22a7c0128b4e80fb15d41d681c512b2004c08d8a9f03ea154c0ec87130e321c7438f87f30f261bc40f58a5b0d9e30b40a28143095a30a46128421018a05a4190401980e62fb457f801307421af415783c3022e01f41189283227e071c96d8019258101f633e807c822f01cc5f68aff0026015408b8c29095a0dac616411795fe01cc5f6867d0026015408d8575075a23bc60e81f50fee1e3c0728c2480fb2e3c6124073983a2bfc009807d153e07d4039823103b21c643c98c250f5a30a4072c15318250386389871f0a4a3092039cc1d00fa2a7c2a98013076a15d416d81c507420154072834d185201cc5d483bd184a108408b8c2d08e60584268868501e64ae409a810f024a06f40704117877a0d3416d867b09020e7c3ba86310f6631b407092c7021e04dc0794073983a01f454f81f500aa004c0728c29069a0e4c1da82db038a0e8413c8117185a058407980fd06d21c4c38c87170ee21d2c3d4815d0cc201ca08bc27900260394614834d153e0e4c0fa83b50aea0b6c0e283a10cf6045c07e8f0501e6083c09b92cb0f721eec3fe874d0e521b3c14982b50885045e54f8553072607d41b487130e321c5c3b8874b0f520574330912881e706e4048830a80fb004c60e811b02ea4a0c07e85670026044c03e8c290a9e03cc616816d25b64b04183866b0cce1864099824d026903ce2ba813f0cf64b1c3d987a709e244a202ec3b50cf60a72012d2db0cce4b0409a858b01a2035410392828033052c14d4013802600640129055165900965c08019802600640129055167900965e580198032157c00992cd004a19541cd83cb15ce454c87e8a7d0c1a415419f83a914ce2d1c30892cd1a162cd433e82d9071e09e423887710fee1da45648b5f0e920c9c2ba80a1052a08bc6b386ce804b004c00c92cd004a337c02e8a9f17da070c16c838f075e2cbc33e80f31752181c09b83d5065103ce33e8b2f075e045a04cc4af09ad0176012801300324b346858aff17da0eb4079862508fa15d402e80991751017633e84710fee0172079c02515fe004c00c8cdf02722d3c9668a9f183a02845f682d9075a) (ReplayFast.packedGroup 6 0x2cfc0c483b514d207f40808d1916ce40b4339812f028e3d420e7c5590005073634a8008839702f404940c5818a47ca0b8c48b05ca05c20e4c5ed0e9d044e0e385428197032c0898a82838f08440278da6837f0fcc6aa84aa834319f4547419fa19e42ac20590dc825b154c096419da05a49220c5c18b078e08e41c4419b9f3639ec0be8f4c832b3e740be8f4e832306447f185c31fb506462e385c51ffd061e33d84408303311c3418bf6805f061c017818102fa06547cc41819cf20604733418b878e428c2068ea282eb2a54607852d182206745e1416d8a6a48b20acc5570b26056429e92a882d70d1c68c4169a23a01d402a41638aee14442f241618ab216ca0aec67b07a504a639e812881eb29e407a8a510af203fc53d40f581ea29ba0adc575076a06840f540f581ea29dc53d839b24820f245358a73076e0dd453640f594f241440ad8a7b14d629d45738a710aea29e41d881c514e603fc07a857714ed056e1dc915314f5050e2e685d30ca504c62f086ed0c29046e69e91f28233021404882528177103423b40839d86467203ec1091d823cfc79d88d91e95006603e8b83186205a400c8c2f0a2228ac2868c2b0aee30542c9847f183e05842a78aa10206364c05081db0e32046c613407d80fa30c40b48019185e1444515850d185615dc60a929b154207f4580907325d62eac5f7867d0b2611fc60f85d7184e0f8423790b50c6e13f4859407d986211fc00c8c2f0aee309c2c38c3102d200646178511145614346158c1502c22a840818557183e0f842378f4724be3fe200cc0191602020c618847f099205a40ae851a803301f460f8169186202ec55081191456144c6138019185504660b484f7027e17fc39186dd053102ee60f8c3108fe13242ad81190b0e02ec61383f70b9a416c459813080fb309c0ad8a2b027e05a4264851b09ee058c3dd87290bfe01f455081431755056e618847f0ade07140b484f70a26309c615816102c6120455087b30f761b742a887a70eea1ca43fc838702b62f320b4d2931861059e284851682c330ac0b38c1f184e30c42ad816082cf30c405b81190ab6059c3d7922e82cf30c42ad80b7245a11520b0c019258630ba0a1c0b7013a0adc110929f16a102ee60a8c2f028613fc0b08b010ade30c42ad853b0a7a309c1da867b02c61eec36e87b10e521dbc3fc87e90d9e18c431b8bab0ca217f40b38c2b0a36006405d8c1e82cf19ec618855b0a26132c5158bcd027e0d1c29584430d762fbc0608661048e13120b1c67b0ade30c414c84cf027e120451585131855050e2c48c308233050c0b1800b001e0034618819b0442413408c851a8287058c617800b001e0034618855b0336160c8b58221209a14f402784550285058e618857725a630c20b0c023186104c600c8c2b186211fc0ae8b010cf60ed42b686cf0ff61b7c0988c1482bb493c6184019885215b4618815d160215e48398083175601541d9863700322fbc1df81f7026e19ec88592c682bb12042a784210ada07143ba87b30cf613ec2674083986211fc2bc8083185649945f7815d0ff21b7461390f7182905766189073175649945f78c670c6e309a0adcc3108fe155c5528c2f0cf615c41da86cf0b0e18dc231853b1756110c06a81371aa1055e034915a80e70ef403980d482a701bc88d414f8c4a05bc26b858d02b1052e2778ae480b711249354025804a016c0a58411081a42da0a5c4191b01051e5b28663167d051633886231929050e60f8c2b182a050c1f090a08287305427c8c2a82771a9c87841398cba18f43444133847632b2094c3610795049e2f78338824b19ec1ce412187760c7a08fd2db023b4ba48f9411b8f26054a08bc347033d032e2d380cb022704040828a9a817702dc23e811d017611543d7864e805f061c017410f8aa22a8a02dc4f700b503de0e5848c81cf363c06c40df86a64b5206ac09d01be03540d592b7004d039610f9151062d02b63e287a2813b0a040688425015a0272070d1671ab9037e07580e9010a06aa06ec08b0435033e31f85e90ca5031e074928d01d900ce0a38032818b168c64e409b8cf6111a04ac0eb01c611f405f408f85b20eac67e845c80fb0ec42b9407382aa3322012c05b0049019e0018c3080bf0dbc3f6405b80b6103c208405b8812105420b8e9a806301ac8c08078805f3d24797818b1cb900966a18eac8027013c1fb4011801a23fa001c0130556000c009838500210066012903918cd00465a780130022019c001c01100260e9435e8019005e09ec37e83b9000500be00c808f0025006600980110032297413d8627086e0e041a486670a6a06f4307864b0c9e049c2f780dd0591006602f817900221eb400c8331153e00bc04f803115fd00be0178c1c80632ea46148c250b5e0752017c011002635f4313805f02f20a9c87d851f1466404c7fd84311d9900460178013251e0042017c01300224a4402f8179005e0b5432a803117322f045448bdd15c615ac1d983450a12040c09e809a8063004c1c082d500be05e46589291025e19542d6803100fa017c00982d50caa4a4455b81d100b6153457885d90bbe01cc389407d80be004c94882d5156e2a4c02dc67d00fa3da2018cadb0b2a14da017c01300220edc1d283c88043002c09540118026025402f81790a420044661835f005e10dc14880490022)))) (q (q (q (ReplayFast.packedGroup 6 0x58e5738054827701c406687130e3e05c450388c706360252069c0e3016a2c3461f813d152101c603880d3019a1c4c38f8bd5161a3c1c0b14071820a15e407b85870b1215540828dcd02e2146c97584e300e2025207bc47f0209034e082817100aa184c0b889c90e261c7c06940f5a0a20412069c10502e200cc516852513ed0336066810505d205c407180d301a204bc18d867301f23d42069c0cd076e454c082855501c602d438b87110e261c7c0b88a3502020d1c06985791b9a2cc42c240d3961a05c451a8105034a03d2066c09505b2038c05a839105d21c5c3af810502e20d0c22280d301a2033461f40d3812a041417487170ebe1c44389876702e2038c05a85550312015408080d30a8a19840408c410aee143410884851b4e071c08985cd097a13b40958599027616dc07b418995ce11e4309902d161a186c6204171820a0f2c1a8818900fa05c42964189833204120b8c3bb0af2223c94940e382e22c14071417181c64a2460a40e381c614b40f1810481c705c4606817101c6041423f8ba70ab6062433d8c15171e064c57a40e382e2302c0828c0d084241cc57a83b50aea071494d8b7d08fe156c0718c0f0a9e06445528c110cf60e7c60a80090c620e9c95388910ca10646605907315ea038c607847f00aa01740c4d2c3182105c6082847f0ab6455496183b700f9058e46380948277058c35486950275058e0b190f90d3e43ba0b1c69d0d6643d20adc15b0d2a1a9c7c3415b9f0a1a747c64133a0a20c6c03e412981622dc2084cc1501622df2071c0e3020b000c62140e3820a1c8421483b503ce14b4094803308fe40b403e80e302122eca071c1e70a5a0e6c30680e3065a0152094c1e70a5a11fc8168c11065a06c402a40e383ce14b40718525186d04262928c3a820b10a40f3852d0e2a076405a810507f2000a082cc43076a079c29684cb17aa305487981e101fa01541a38d1901eb414462040e3806641445d740d7976600cc60a40d5979e327c61940d181fa43cc08440cd8dee0202017c02f00a902ee57e81fd153902d654a8aab063602d452a8aab15522a541da85750ab229f40e2852d0d7a025403e867d0aee058c9619051001216144da825b154e138c26d84f7232604f428b8f931a1e152c39484930932107c29740b59556064c554409597ea2fcc04a81930a5902565f98559012a2fcc961807c812b11fc5f9408387ee377c1fa407d8d1a002433d8bf080ef0ef4099401b800630c4001801b149a41545b4401b800630c403b8003164a30240bc840717c633e455e81c307760e145ca91c918aa0f2c1b8807d1776006c30380d70e760af41e6875104be025203ec571075e18dc23887f7239d01de03381c5000630241d6813d00fa2f8c16c834100ee07f41e58abd031245545dd83790aea020c19287690eda11c43938b9503de02d412a84910182099407140838aea2eec604813d075a19f4340876d0ed61c9c3fc81ef05761b3a03bc003181201dc03ec003228e2da203bc55d17c5014e04680cc80670f2c00f91cd08fe0f2c1dc83c906de007c01985890a2606dc076926b01d60304288835b22a6455483981d1094a0ee439e80530db62d946da8b3e80a72d5c5628b43080a2d62019c47b0b2603542c4853b035e06d407d401f87720f241b7907303a200cc094929f003e014c2ab847b0b264b0c0b6853b02e6115407d81aa80a711fc02a801f07720f240e88129253e00cc1b8873d07964a3c8aa915320e60abc02980d100ee03b405f802923da012403e826122de0b1c320808320a203d429689e103363e4c73380bb1f2d03d634686db01ea066c7ee80090b82049408081048107020c36d815b01eb05ec0c680f51ce239ac1468e6882b71b6c33981911fba0abc0f58105842a1cd439c875523f20b4c7c785e11ce9020e296810903c901f6076805301a202fc0248507080207ca03bc3b907960f241b881d10252014c00f929f00660dbc8aa907300ee0994135808d04be036c2b082c7040201f48288173254101f61dc83c906e20b1c2c484f700aa0dbc1e5833f0e7a454c15786730a362a3409b832f02e201f410281bd0b6a020c08281010206075c0ad8ae0820b067c0d081051515075e080810303fa2b8207ac0f5020207f456640839ebe0b4c0eb875322ea020a0ebc28b1d8901f6296807c80a70b1412f80ea803f0ee41e481d102524a7c019836f20e6007c029809d0aae11ec2c98027258614ec6b04053803e07441dc812900660f241b8836f079641cc1fa905102e64a842b08052803f07441dc8129011a012c00f41a38346060c0be8f4483473e540c68f3281c304fc0a08aea806700cc1dc91550e7a04bc259929280670ee48aa873d025e155495d81d1077204a41e48371079600cc029c2c504be014a019d2930772455439e812f20a20f241b8836f03a21a34243812901fa0e341e5915320e613dc2be84b101c21a3419f81f3080206f430186530baa1884138805500ee00cc296819f024a07f4180867f15d6090c57440338d1a00240d181250e1e1c540eb85230aa62c44626803317f507ce16f82c683db198c55c41e583ca066a0f5c101020a2ae20f2c6db1e8e11dc7a141df8306398a0edc59b1be507460e881d587960d3c0018b6883a330f41e5833f069e0d4483983b922a611fc0e841d38cf62f820e8c9e51596) (ReplayFast.packedGroup 6 0x189404c816e842f062c801403182e60f2c019834f00620194075410d842e081410782190a35035e83180d7021a1f7c74b425384a63ffa12ad0cd215205d486d4253a01e05d480b425183320252127d1b9059a03aa0e2c2ed038906762e6819c82a7038c1d08b968037054c00d424da29e006a0f6c1ed0035008e011801a834b069400d401f803e006a125c59100350086010801a84930cec00d4247a54e006a041c0830035044e089801a806700cc00d4245a586006a0acc159003506760ce801a82db05b400d42438946006a11fc613003508f62c9801a847343cc00d42379b9a006a040c081003508d617f801a84672e1400d423188b6006a117d265003508b68f8801a845740b400d42298aee006a110c50d00350876289801a8437144400d42198aaa006a10bc5790035084623c801a841f161c00d420b8b02006a104c55b0035081e2ab801a840b162400d40b7816e006a0ffc597249107e6828801a83c74a6c00d41d5872a0c4a0e4c69304e1033e067864e80c70e3c031406d80da117a0d8c0670ca603ac0769211015d066e2f685aa823f486c022c045023d05a694c8ca10ca5054e2ac8580824f18143d18126823f012c076406788fe006e00d81d500cd000e0f18002815302a48644003800633e46184115836e44f206bceb301ae42ca086ce9f01ae1f7c83141078eae000a069cfc5201a060c75840b789ae164a054d0a503123a92011c02308fe02a40bc84cb0a361622011c47f015205e42ad80230b1202dc82783cb07320f241db868d06c205cc28d8115096612c4043819903b21a5400490cf1d56060c0c48fb8816f02a40bc8bd3003102be3288153012902a60838169039202bc0d881c9015202dc23f855b09d2034c0fc92d1021a03ac0cd811f250604ec15181b500da09b208fc47f0ab613a408f819b97c219cc62b8663033507e6054810d08fe07de07c80ea821b024406e810d25062d9a069c47f01a607242288652839311fc89f92cf16cd034e2e680d2833703ac2eb81d900de054c0e4915a820f041c513401380260fac08bc597033600548b440d78312432a06ac1fd027e15bc28180d702020d1c06a811706ce1c3c34a8cf483eb2d2c5a68a6104462cda0f9c353013507660ec90cc83db06a41d1904c83cf439c0c48eb6832705d40c98eb083cb46d402b41e183da2a2a084c189021242e20efcc71062234f430241dd94c22d345a48b4b16520bf459b403d800a367c01e8e9683b342a40c48ea8833716641f78426831b066c0ec818d02f639c20ecc1df1e71075e5ef81031515072e78381cf0031071e5688a9882c7400c80381751fed04160e3810500aa2b9c0b18a4b00aa007c5738a0106ea287465589e4838f015457381630c262752082c10500a9058e0b18a4c838b0bac7bf41bd953601f454b414382861e0a09cd2b5072e0de425f40df849204ca03bc07701be04e421f41a1a42a06820ddcc2100fa305a0d2c57718c106868918338833f002c9244199a3b6167407540d783fa035a058c19915a62c740588b1e8333066457d9147158d066657d8b1d00662b6413c847f15c20e3c58f855922a602049618b13076e11d49748b1b0d1a18dc576863f0d06393c2bf4195855a094439280948087010c00d835100cd01c620e80708327104c038419187c601c20c5c46f00e10626206807082eb102c0384171883601c20b5c41900e105860e781dc81ff03fc001413ba526000a099c161000504a60c980028043156c82680410fc5005e00b8020814f453405386c28213105c0384107885e0152082cae7148503e604a82010ca103de5a58a61020e2cda032c065039500be0dd802e8127065473e400f801e005c04940ab8156158407440f58bba000a079d2e922d1038e0588002819b0334038401d803a005c06c4025804a01c206ac50304d1032e0bc80ca81a746841fd80b701d9034624f89de819b422c96c9086816b050c9244095831601c203ec3e100e302542968071016a01f2038c071182615dc07f8c14816b01c460a8071012a2bd41da852d1826038c05a855901ee033450f8aa5182219ec06884f70a2605d460783a1069a0b6c2408b2b026e04240b08287072603cc18482c281a301c460980f70b110336038809515ea15d429680e3016a0334608813f0cf601742818117181e1eb45e140cd80e2304c2ac80f7258502560388c130af203fc60a8071820a01c4296847f0af202540b883650b0d025608280710a5a0eec2bd8dd101c605c432a929320a2138439e867301a204bc07c8f7880e304140388555012a11fc9264071812a1954038817101c602d451a8c3f03fe0e145c44095819a2b9c08280cd0266041406980cd012a01c407180b501aa154c0ec85df0251035e080816a819b034c03880e3016a03d42ef8553186a327c61f83470202033408280d70762163c68c8c4081eb02545ea40d382e201545738a34812b04ec0b88a35019a04ec08280f51e0e025446387230e224a4c1e584f7067e034a09dc1050ab23c1c304807c81eb3c1c07a807c819b2c340b889c900e2041407180b5019a2b7c3d68b0703fe02c456740cd82e2272403880e3016a177c2a98ae7160501c606680710276195456f810500e204ec32a81711392020433087170f52038c05a87ad160e043c2dd8b08827701c409d87130e3e05c47838095118e)) (q (ReplayFast.packedGroup 6 0x3c408582e905e2084c74140c59cbe019c07580ed085205e40dc8e9300d6039407781aa815f019c03d83df015207640c481b50d563a4a054c07b03120f7c033809500ae086c4488099015206d43508e928153087410d80a9015e4154958811c815f026c312834d06a60312054c06701da06e41e58227013501ee02b8091036e18941e58b5080af087402b818b00fa01ec0488b6080f70f7c10d806701d601ec12780ae80f70f7c03380950b92015c0c5821d043606ec82a8b5b0f46057404c405784360f7c0c4808300ce03ac03d824f0152180482a86411d4e087460f80df026a1b3402b80990cae4b6a054c18907be190475385c90f461b3404c40a58796307a02bc057010706dc04883cb1691015e0c4821b00ce03b4075809f00ae41541e5803316b606540d7807b049e19040158e8b0f02359c753407b80ce02ba028c06704360944003842b0312019c076809f0436093c0b6824900ae08c41e58051036a397a02bc1bd183630641118bc480a319cc24b81d8806b00d400980070a3601541148075025e015c28d822900a201d60338209041d014628d805125d600d4009805500ce09147fb81cf0ce60764030c14b03fa0782028c03500ce01441b0835f0462108c01981d90c9e13f402dc6950131015e0c4842b0696397a028c3cb05a2013e84381891d2500d603382630c9d00ae83c81891d1d004e03380b68017019c00440078016001c03380a90012047a005c067000e3a94864816b21b1001e03380070016064c0f3400780ce18740fc8229099248ac8b792070bda002c102820f02ee08cc10480071902004c0c490691f8a3df419181308027014472c82010c9d002e009803500b6013c02b800b240e41c403d801702823d5c0bb8fcf000e0c8c030873f0e8645d48f08075099208a426c82210c2a113c1018f831dd6414c910802b0b6a165c10a916905d2112a03ac01702ee001c90390711eae3f3c030874523f204fc25885e11f05002e02b8013006a016c03d861d22de002c90d81a5087a08aa02bc013006a013c85f80571ede48ac7da861d0992481c8308211216204240bb81310646001a02bc013042200d485f85ed22de1874009804f216204241198221089601d46404013806a016c027807b002642fc30e922b00ce42c402b8108802715941148013010600340059169096e165c1f984a90225016e71a8de10b9a083202bc21b021a0152027c0351d3a3adc2e685ed009e02941fb404f840e1734643807b0c3a45bc114800b249208840d2843d041500d60278e9d002e015c270803524be063409e403580ae08841018e870b7a138473884df000e13641148c8700f6113c72b9207006a3a34030873f22ea085417486971d72485c0794057827e12bc0c28eb8809f05ac096804f002e015c033813f09623df40be8f571f89015e027816b09c2019c069401380261b52027c16b02e20534872804f224641ac3f5879d0aca16747e4800708923c9c03081e51dd1013e0b8816b029a4394713807b0452013c10c84850a9610f408b83f7001a002c25b404f8a7e481c835805b1dd208a42648e2700f6081c21e854b09ca139c0038fc9064601843a1874523c247e430a80571f023c9c02781ff062905360b580670282065c264822109be138410180071f8a00146cf920700b216f4834832300c21cfc3a1917523c2085430a814d05d23df407783da832f019c09f84af21d206160bb85b8827f45ac09f91e68283086c10e823322d604fe2cb819e827b015410e821b09d504b60b58067216104367da8ffd03063a72080c067033103567bb81751ed502f631287ad074206fa05dceab02d6433a051d0cf01333aac0c490aa80e3080c2e7809480c73a3c752828d1d05010610c820724d500c603380ea8047019c90e8650802f019c1024009840a08ac10e8199002e0414011808122a612cc1db868d006200240ae8041040a087411580170046454c1db868d010212cc20187ad01c60f2c19f8105006604340cc8009024a0c0421d843303fa04f45df810100c50026004817b1ef50106102821d0456005c0119153076e1a3404084b308061eb4082810d033200c40a0813f0cf6294c56e81011ef500c61158205043a005c0828023010212cc08680310332068c3d683cb22a60edc1b0868d00e239b434e826b1f7d008e1158205043a043400b810500822c8c01183cb157607f4051834f16cd01c61158205043a043400b803103323f0a020c22b040a08740868017006204140cc8041027e3e540fe80710d1a19ec7e14071802e0f2c1db834f22aa29a2020c20504560874086801700620f2c0cc810500821a3457981410cfe3f0a020c34f1595005e00c82050432083c04c8205080608ac10e810d0332015400b8c230176085c60d4017840a087402a84030f5a08ac08684f7002e071c57c8a99182e2f1c09f812c802f0814201821d00aa1eb4071822b021a066400b804103162dfc54b8bc507260352020c13f1f76400c05e86771ee6063c33d908b065e433a00bc205043a04340cc8219041e01c412b8205043a400c0c1817b030a006474f8f7321161eb420180410966005c86681150d4e431a038c205043a043433d819909ee0a643db878b04b23eec80190cf065e422c0cb86b500e10966102821d021a0864107825783162bdc04c801882df2c540fe8ab28133) (ReplayFast.packedGroup 6 0x19cc08d835900c501a6033821b033200040348695219901a610e821b042201a43398d3d23ce01ac1ac811b012a1634076406b843608740348d3d23ce0844076858d00c501a610e821100cb081c0a7820e80c7025406680630d56046c0ec404b80961ad435590da80c7025406686ab0d42180c0ec87650145017e06f824c80b73c1c600405984120912021c04302f6013a02bd267061209ba021cfbb00863eca028c1c51b6101367dd8e6d03123eca021c1751f7d00fe0f581d6805f013c0bf8fb2803b0074033803301d603a40e0802f0b9e36e430285a1019d00be033801d01d603a40e0803f01c6078c1cb83cb0086019c10280090792045408d8c81076e354c1b0401d879600569478015012e23e406d805100ae333406c806f0172038c0f1806700f20074008839704ce0d6c026812b00aa00bc02c8221033a19cc0ec8061007700ec801405980aa1a3402c809300b604940fe867b0601016e7c58fd502fa3af202cc68d00ce1b3439580a280af0d54956405180a21e1c028928f00ce033c2cc860480a34a3c00a809701b6036403780510bd2015c033864e80af038c0f18397053e0f2c1e4800b06ae0ddc08d8c8103a9014605c80e300ce0e5c02885a300ae05140058143028e0762028c05100af0de495a4051872e1e1c25f404d8bd213d200ac0330022019c06380ed002a005c08a83ca80973a4c845816b211d008605d90dc801b000c901800b01da012c05a4003809a002c0d691f5098e00fc02b8055001a000c0748f5703e2013c0b1818f0026008439e8122804306b4028400d835a47d401f800b00ca1384006800f23ea00fc0b1802109a900360068033018d015e0d691f5007e0034007823f12d2015c0e880c680af06b411f84c71eae0bcc26a816280a3002c1ec8362809f03547b9404d9eae0252009c013211500ae015907a808b019c07580e900d2052201dcff7031239da016c0670ca208943274013a10e05d4847400180ce086c10e803b00260004016824f079601140d980910136019c08f83cb009a17ac855404d8c0a47cc02840458026019c10d802d049e087408f8001009e1a8402d402d8002004c10e821b00ce00b40d980910116011410185d722260c3c8d083110f8a0bcc1e580f701363dea022c21b0202004c1e580010076086c346809b215500b610d81b08003004c10e804d0002024413a820300bd00060268013079600ec10e821b00ce0164022805f010a06cc0d6808b0342421c06a80570a6614e40e782072096194c328802d01ba18bc00081fb034e17c419c405784360874022805f035a022c0d980850796019c031853b0a82412c3298651005a037400081a724620ce2000c0670b460b8c67b809d077a158405585a90002058402b811080c7019c107405f8436017a022c067008a492202fc06704a10166026821b036216642cb804d002600ec033821d043606cc0ab80590bae174c326863f03b601ca02cc0d5210e1ad403380590ba2194a02cc3cb00ce331c81a831100ad013600983cb00760874033811f009a06cc0d68091024e172c028cc710b9e01442508f71206e422402bc2eb166d01460e7869a809b019c10d8013079608bc07680eb012e01440dc805700ee03641208089009a016407186f5048d01661e5801880af049c2e485cb020e2d42028c067043a086c00980ed01d6025c04f83cb0352057c0f68155004e012402881f51e0a0e840ef405180ce03b40af80eb012e05540138049045e09b411d88f88027015c10e80670026175c0db821b0362093c02c835300a1016e346809880a31a340284059836e087403380130bae086c0d8824f00ae01641a6805b0b921e8c028405b849a006202cc057043a019c00985d7035e06dc10d824f023a076402c8107003101661ae85c90f4618142f784a100be091a02bc21d00ce004c2eb81b701d606bc0da821b06b60d5c11c823701f2093c08e81d900ae17243d1805a80af019c07580f9006603b404b813901cd004e03381b701da0874059801300ce02d2009c05700ce06dc1ab821b0b4a08740cc809900261894339869503b1015e02b8067036e03b490881af0076086c3128063049e19040158e951f66429c02c8d6716a2098482f406380ce06dc10d825080af019c0db80ed0166087410d8013243606c2028c09b013100ee03383df007602dc01d80670ca6015c10d821d007604040c483df00ce020c076806b036a397c036806306ae08e4028406d87be012413384b90d1e328c04c81d9069a126c0c0406380d606d401d821b043a040402b808303120f7c0318b7f01c6078c02883590236355a035c0570076086c10e810100f60f7c041802b03120f2c60c819100d63a0c031879f019101ae02b821b043a040404183cb03123a4c60d806701da03ac04b8c75009201ac0dc8e6d00e2129c18c806d1d1501c601d821b043a040402b808300ce03ac076809707be0f2c0c48e931836012403581b901fa01c460c848109ee08bc0938af704ba15bc19c8679099e1ecc3d386ab225207642a680190cae029a035cc19018201ac0a8802715ee055420284a680f7020c00340578436087401d8101085610b403e800720123b8c0d680db1f8208b479181e9016100ee033821b0332019c03d80ed00ae10a40c483df02f202a40ec80af1cbe00ec10f849b0f0a1c1406281af1cda))) (q (q (ReplayFast.packedGroup 5 0xe660f800100aa0d54211812f0696056a011c06700020132001c003183e019c00080170012007428d85ab07fa008a001cc1f0002019c00b801f0012146c2eb8245045214cc00e84bb0ca2000c55f401d807219040168385003900e6000801f059500de03380170002002c28d8229047a175a019c05100c6002c019823f00b600dc025816f00d200e455a404b8096314a02dc24b0067002c031805100ce000402e8c2700662ad46228c4f176e040c1d985d700fa019458c81fd0aea3d0c0b3805b025d019602e806518a6014455a81c3184e00cc5db83cb067e0e1497591c902422e446008395026e19f40478bda80cb01740058c4f188a014455a8c2700c600e41c291c917220e54050822317b500e601c81fd1631017603381cf048a00de094800b00c601440008037038e017201bc1cf00ce0144031800b0252083c2b480010066454c04083a9076e198401b81730d1a05740b780e11f5e0194034cab103fa02c2032d2c70f661eec36e87a70e521fe408786cf14ae29fc15a81ee80bb2be4610805d1845018e03380090002015411f820700ce28f4122800100a226dc02a801709ee28fc082848115a2290c18e8c8514110146033800100b2013600480208097313c01cc05d163100de0ae851c8043146c00b401380ce002400980010a3604ea009c1cf00ce0912000c06700020812008c09500fe3c2c0254001843a086c0008011036e06cc048808b0796008400980e32506077403391db02a60b6c34680388027086c00891db043a019c01085d7036e0f2c0488001009a00dc0098fa700a2425c34a909880a31aac35090ec8027004c3558254809b087403380210bae00440db808b012206cc000821b0ce605a4026800500a219cc7d381d321321aac876404d8796040433980670942095201bc1ad036e0004033821d043634f40ab925b219e026c01b81190671008600881b70796022c04281b3035a008201cc187219d00860008067043a086c11e81590a76053c0d5904b1aa21a3433984a1013643b2008c067043a004403280670436066403380ed002202cc10e821b0072047c92481db00d2008201cc21d0022019c10d809500d2028c3468fa706a6018a008c067043608742eb81b1049e00e40ec80111122028a01cc661007204cc0354039843a019c2eb821b0362093c00086ab0d2a033405181af036a12e40268f73000a00e41788e9709362f245ad9055015901ae10d8067043a175c0d8824f00c60d341ac8695015a028a008c21b043a019c2eb81b101d603b404b819900d6038c09486a1019a06d494180bf002200cc036834d06b2061a036c21d043607cc08e406b843a) (ReplayFast.packedGroup 4 0x2fc02380290092007401580030c9e00cc6b4818b03b2035c0028f7305e21714399401d8002005c033800f0012146c1148075047a363c1228041001a45bc07c400f8062003603380170002002428d822901fe006400b800100ce0f2c004851b0452016412580ff00aa0f5c006808d228e09ac211812f001e48542708121003a0734129401d80c200740bd8f711efe05d47c2401d9fa23edc0ba8fc6801f00040978067004a058c12a8061046a05941bd400d801a005c00080670012146c11480ff04960072006c0670012000400b851b00b2003c5c6824b07ae01540068651004a0804022401b831600ca008c33f0796008c0338001002203d45154011868a05e435086b5067e08a401080d105a22fbc0e78c850f5a017c126813300ce02f425385a30c02006c86084df09c62ccc008802f010e015a010c229068e019c01082431799008611480670396083a005c00b004100960218162800700940338c1f004608ac2eb80590006000402a8017079632ac1358355025e0d2c02780c30071009603380eb183e000402a8067004601641158003014a0d541a5812f004a18042eb8017009601341ff805103123d1c0c18f3480a33d0c0c18f30809b3dcc0c48f6a8097000409783151cbd00960338c1f004608ac2eb80590006025401284df0796)) (q (ReplayFast.packedGroup 3 0x38c00440038002002c0068067002a00dc0008011019a099c0078075002e0884009800304960d5427980ed00aa011c01a803f1ee5000e00b8221001a019c00a803700220334133800f003a0ba4002823d0036000a002c00d006e019c003802b000a00f41f6401d801a00dc0338001002e28ac0078075006a04bc0658f72802b003400e800f01fe000400a85e90c0a166400c801f0c7d005603380eb01da007400780ff006e008411e864f005a004415080cd0032472400a402180ce066c00ec00d00ce00dc0fb400f800208a4005400980ce0034076800f002e00340008067012e002428d8229048a01d411e81cf0082) (q (ReplayFast.packedGroup 2 0x6647ab920709b209c41398053004e00140e4864c800b0bec18180fa8007000403391e901d5000601b80670002003404a4001802a00dc00780170002019c006807500220334011822100060014211824b06aa00ec0ec805500c2048427186950145001600c80038006190400a8067001a00dc00880cd04c2) (ReplayFast.packedGroup 0 0x68001002a005c03380ed01d6025c03782010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30174 : (runProg 6 (evenMask 217) (s30174,get4 s30174 0) p30174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h63 h64 h72 h80 h88 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s30174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R Z7451 u80 80),(R u1 Z3 1)⟩,⟨(R (R (R Z803 u8 8) u32 32) u48 48),(R Z4977 u62 62),(R (R (R Z803 u8 8) u32 32) u48 48),(R (R (R Z803 u8 8) u32 32) u48 48)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5685 u62 62) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2661 120),(R Z6588 u35 35),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4207,(R (R Z7657 u35 35) u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R Z5110 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3011 63),(R Z6791 u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z471,Z4399,Z471,Z471⟩,⟨Z1344,(R (R Z5266 u32 32) u62 62),Z1344,Z1344⟩,⟨Z2251,Z6206,Z2251,Z2251⟩,⟨Z3412,(R Z7078 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z569,(R Z4603 u48 48),Z569,Z569⟩,⟨(R u93 Z1494 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u128 128),Z6430,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3633,Z7273,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4095,(R Z7492 u35 35),(R u65 Z30 65)⟩,⟨Z925,(R Z5003 u32 32),Z925,Z925⟩,⟨(R u45 Z1873 45),(R (R Z5725 u32 32) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2772 120),Z6630,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z267,(R Z4254 u20 20),(R Z7734 u35 35),Z267⟩,⟨Z1141,(R (R Z5146 u32 32) u62 62),Z1141,Z1141⟩,⟨Z2159,Z6058,Z2159,Z2159⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6849 u35 35),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z500,(R Z4451 u48 48),Z500,Z500⟩,⟨Z1377,(R Z5298 u48 48),Z1377,Z1377⟩,⟨(R u45 Z2297 45),Z6264,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,(R Z7139 u35 35),Z3462,Z3462⟩⟩,⟨⟨Z590,(R Z4675 u48 48),Z590,Z590⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z6468 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3691,Z7309,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R Z7535 u35 35),(R u65 Z63 65)⟩,⟨Z970,(R (R Z5031 u48 48) u103 103),Z970,Z970⟩,⟨Z1957,(R (R Z5777 u62 62) u100 100),Z1957,Z1957⟩,⟨(R u120 Z2867 120),Z6678,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z300,Z4313,Z7757,Z300⟩,⟨Z1192,(R Z5194 u20 20),Z1192,Z1192⟩,⟨Z2185,(R Z6110 u80 80),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6902 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z522,(R Z4506 u62 62),Z522,Z522⟩,⟨Z1416,(R (R Z5352 u20 20) u32 32),Z1416,Z1416⟩,⟨(R u109 Z2321 109),(R Z6318 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R Z7191 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z618,Z4923,Z618,Z618⟩,⟨(R u93 Z1593 93),(R Z5593 u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,(R Z7365 u35 35),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,Z7592,(R u1 Z102 1)⟩,⟨Z1024,(R (R Z5077 u20 20) u32 32),Z1024,Z1024⟩,⟨Z1987,Z5966,Z1987,Z1987⟩,⟨Z2946,Z6757,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z392 72),(R Z4350 u48 48),(R Z7792 u35 35),(R u72 Z392 72)⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨Z3337,(R Z7003 u35 35),Z3337,Z3337⟩⟩,⟨⟨Z548,(R (R Z4546 u32 32) u62 62),Z548,Z548⟩,⟨(R Z1463 u124 124),(R (R Z5390 u20 20) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3568,(R Z7232 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4942 u20 20) u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1723,(R Z5641 u62 62),Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3818,(R Z7406 u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R (R Z7456 u35 35) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R (R Z5700 u48 48) u62 62),Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R Z6596 u35 35),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z175,(R Z4215 u100 100),Z7694,Z175⟩,⟨Z1096,(R Z5122 u48 48),Z1096,Z1096⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6803,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z481,(R Z4415 u62 62),Z481,Z481⟩,⟨Z1353,(R Z5271 u100 100),Z1353,Z1353⟩,⟨(R u60 Z2258 60),Z6214,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3424,(R Z7086 u35 35),Z3424,Z3424⟩⟩,⟨⟨Z573,(R Z4627 u103 103),Z573,Z573⟩,⟨(R u93 Z1498 93),(R (R Z5471 u62 62) u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6440,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3641,Z7285,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,(R Z4104 u48 48),(R Z7509 u88 88),Z35⟩,⟨Z933,(R (R Z5007 u32 32) u48 48),Z933,Z933⟩,⟨Z1924,(R (R Z5733 u32 32) u48 48),Z1924,Z1924⟩,⟨(R u120 Z2776 120),Z6638,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4262 u20 20),(R Z7738 u35 35),(R u72 Z275 72)⟩,⟨(R Z1145 u88 88),(R (R Z5152 u48 48) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2170,Z6070,Z2170,Z2170⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6853 u35 35),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z504,(R Z4470 u32 32),Z504,Z504⟩,⟨Z1383,(R (R Z5316 u20 20) u32 32),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z6278,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3467,Z7154,Z3467,Z3467⟩⟩,⟨⟨Z595,(R Z4688 u62 62),Z595,Z595⟩,⟨Z1553,(R (R Z5537 u32 32) u48 48),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z6478 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,Z7318,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,Z7540,(R u65 Z67 65)⟩,⟨Z980,(R Z5042 u48 48),Z980,Z980⟩,⟨Z1963,(R Z5797 u48 48),Z1963,Z1963⟩,⟨(R (R u120 Z2887 120) u128 128),Z6684,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),Z4318,(R Z7771 u35 35),(R Z321 u8 8)⟩,⟨(R Z1197 u88 88),(R (R Z5203 u20 20) u48 48),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R Z6122 u88 88),Z2189,Z2189⟩,⟨(R Z3208 u128 128),(R Z6932 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z533,(R Z4520 u32 32),Z533,Z533⟩,⟨Z1440,(R (R Z5364 u20 20) u32 32),Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R Z6334 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,(R Z7195 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4927 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5601 u32 32),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2549 113),Z6524,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,Z7378,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4171 u48 48),Z7607,(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5086 u20 20) u62 62),Z1031,Z1031⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨Z2989,Z6765,Z2989,Z2989⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4364 u62 62),Z7809,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1307,Z5249,Z1307,Z1307⟩,⟨Z2232,Z6170,Z2232,Z2232⟩,⟨Z3352,Z7017,Z3352,Z3352⟩⟩,⟨⟨Z556,(R Z4556 u100 100),Z556,Z556⟩,⟨(R u29 Z1477 29),(R (R (R Z5410 u20 20) u48 48) u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R Z6402 u88 88),Z2382,Z2382⟩,⟨Z3574,Z7246,Z3574,Z3574⟩⟩,⟨⟨Z729,Z4957,Z729,Z729⟩,⟨Z1735,(R Z5656 u32 32),Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3858,(R Z7419 u80 80),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R Z7466 u80 80),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R Z4991 u32 32),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1833,(R (R Z5711 u32 32) u100 100),Z1833,Z1833⟩,⟨Z2734,Z6608,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z184 72),(R Z4222 u103 103),(R Z7700 u35 35),(R u72 Z184 72)⟩,⟨Z1114,Z5132,Z1114,Z1114⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6826 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z489,(R Z4428 u32 32),Z489,Z489⟩,⟨Z1357,(R Z5283 u62 62),Z1357,Z1357⟩,⟨Z2275,Z6238,Z2275,Z2275⟩,⟨Z3434,Z7092,Z3434,Z3434⟩⟩,⟨⟨Z578,(R (R Z4644 u62 62) u103 103),Z578,Z578⟩,⟨(R u29 Z1506 29),(R (R Z5486 u62 62) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R Z6452 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3674,(R Z7296 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4122,Z7523,(R u1 Z39 1)⟩,⟨(R Z957 u20 20),(R Z5015 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1943,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1943,Z1943⟩,⟨Z2787,Z6648,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4272 u20 20) u32 32),Z7743,(R u72 Z285 72)⟩,⟨Z1154,(R Z5165 u103 103),Z1154,Z1154⟩,⟨Z2177,Z6082,Z2177,Z2177⟩,⟨(R u60 Z3068 60),Z6858,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z509,(R Z4482 u103 103),Z509,Z509⟩,⟨Z1406,(R Z5331 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z6294 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,Z7178,Z3488,Z3488⟩⟩,⟨⟨Z605,Z4904,Z605,Z605⟩,⟨(R u29 Z1567 29),(R (R Z5546 u48 48) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z6486 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,Z7351,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u32 32),Z7546,(R u65 Z71 65)⟩,⟨Z984,Z5058,Z984,Z984⟩,⟨Z1969,(R (R Z5823 u48 48) u103 103),Z1969,Z1969⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6694,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4332 u100 100),(R Z7776 u35 35),(R u72 Z329 72)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5213,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z2211 u35 35),(R Z6136 u35 35),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3317,(R Z6944 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z538,(R Z4528 u32 32),Z538,Z538⟩,⟨Z1445,(R (R (R Z5371 u20 20) u32 32) u62 62),Z1445,Z1445⟩,⟨(R u45 Z2336 45),(R Z6354 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3545,(R Z7199 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z682,Z4931,Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5610 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6538,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3793,Z7385,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4184 u62 62),Z7618,(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z5093,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5990,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2994 u124 124),Z6774,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4379 u32 32),Z7821,(R u1 Z408 1)⟩,⟨Z1327,(R Z5253 u48 48),Z1327,Z1327⟩,⟨Z2239,(R Z6186 u88 88),Z2239,Z2239⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩,⟨⟨Z560,(R (R Z4572 u48 48) u100 100),Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z5433 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6414 u35 35),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3589,Z7254,Z3589,Z3589⟩⟩,⟨⟨Z767,(R Z4964 u62 62),Z767,Z767⟩,⟨Z1756,(R Z5666 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z6572 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3875,(R (R Z7431 u80 80) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4083 u100 100),(R Z7477 u80 80),(R u65 Z26 65)⟩,⟨Z921,Z4996,Z921,Z921⟩,⟨Z1837,(R Z5718 u32 32),Z1837,Z1837⟩,⟨(R u120 Z2762 120),Z6618,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4235 u48 48),Z7710,(R u65 Z226 65)⟩,⟨Z1128,(R (R Z5140 u32 32) u103 103),Z1128,Z1128⟩,⟨Z2154,(R Z6042 u80 80),Z2154,Z2154⟩,⟨(R u60 Z3055 60),Z6841,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z496,(R Z4438 u103 103),Z496,Z496⟩,⟨Z1368,(R (R Z5290 u62 62) u103 103),Z1368,Z1368⟩,⟨(R Z2291 u124 124),Z6254,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3455,Z7118,Z3455,Z3455⟩⟩,⟨⟨Z583,(R Z4656 u48 48),Z583,Z583⟩,⟨(R u93 Z1529 93),(R Z5516 u48 48),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z6460 u35 35) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,(R Z7300 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4128 u20 20),(R Z7531 u35 35),(R u1 Z43 1)⟩,⟨Z962,Z5023,Z962,Z962⟩,⟨Z1948,(R (R (R Z5763 u48 48) u100 100) u103 103),Z1948,Z1948⟩,⟨(R Z2810 u56 56),Z6660,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4295 u20 20) u48 48),Z7749,(R u72 Z289 72)⟩,⟨Z1165,(R Z5176 u62 62),Z1165,Z1165⟩,⟨Z2181,Z6094,Z2181,Z2181⟩,⟨(R u60 Z3072 60),Z6875,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z513,(R Z4493 u48 48),Z513,Z513⟩,⟨Z1410,(R (R Z5342 u20 20) u100 100),Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R Z6309 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,Z7183,Z3495,Z3495⟩⟩,⟨⟨(R Z612 u80 80),Z4915,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5567 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R Z6498 u35 35),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3722,Z7360,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4158 u103 103),(R Z7579 u35 35),(R u1 Z90 1)⟩,⟨Z1017,(R Z5068 u48 48),Z1017,Z1017⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R u113 Z2928 113),Z6743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4340 u103 103),(R Z7782 u35 35),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z6144,Z2217,Z2217⟩,⟨Z3325,Z6956,Z3325,Z3325⟩⟩,⟨⟨Z543,(R (R Z4533 u32 32) u48 48),Z543,Z543⟩,⟨Z1453,(R (R Z5376 u20 20) u100 100),Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R Z6368 u35 35),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩,⟨⟨Z695,(R Z4938 u20 20),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5620 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3800,(R (R Z7399 u80 80) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4198,(R (R Z7643 u35 35) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R Z5097 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u120 Z2070 120),Z5998,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,(R Z6786 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4385,Z7840,(R u65 Z447 65)⟩,⟨Z1333,(R (R Z5260 u32 32) u103 103),Z1333,Z1333⟩,⟨Z2244,(R Z6198 u35 35),Z2244,Z2244⟩,⟨Z3378,Z7066,Z3378,Z3378⟩⟩,⟨⟨Z565,(R Z4592 u103 103),Z565,Z565⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6422,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R Z7262 u35 35),Z3596,Z3596⟩⟩,⟨⟨(R Z774 u80 80),Z4970,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5675 u48 48),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6580 u35 35),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3883,(R Z7445 u80 80),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4054,(R (R Z7453 u35 35) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5688 u48 48),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2667 120),(R Z6590 u35 35),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4210 u32 32),(R Z7669 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),(R Z5116 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2089 45),Z6008,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 Z3018 63),(R Z6797 u35 35),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z472,(R Z4403 u48 48),Z472,Z472⟩,⟨Z1347,(R Z5268 u100 100),Z1347,Z1347⟩,⟨(R u60 Z2252 60),Z6208,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3413,(R Z7080 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z570,(R Z4604 u48 48),Z570,Z570⟩,⟨(R u93 Z1495 93),(R (R Z5462 u32 32) u62 62),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2483 u80 80),Z6434,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3635,Z7278,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,Z7493,(R u65 Z31 65)⟩,⟨Z930,(R (R Z5004 u32 32) u103 103),Z930,Z930⟩,⟨(R u109 Z1905 109),(R (R Z5726 u32 32) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),Z6632,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4256 u20 20),(R Z7735 u35 35),(R Z268 u8 8)⟩,⟨(R Z1142 u88 88),(R Z5148 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2160,Z6062,Z2160,Z2160⟩,⟨(R u60 Z3060 60),(R Z6850 u35 35),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z501,(R Z4452 u48 48),Z501,Z501⟩,⟨Z1380,(R Z5301 u62 62),Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6270,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3463,(R Z7140 u35 35),Z3463,Z3463⟩⟩,⟨⟨Z591,(R Z4676 u48 48),Z591,Z591⟩,⟨(R u93 Z1534 93),(R Z5527 u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z6470 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3696,(R Z7311 u35 35),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R Z7536 u35 35),(R u65 Z64 65)⟩,⟨Z971,(R (R Z5034 u62 62) u103 103),Z971,Z971⟩,⟨Z1960,(R (R (R Z5781 u48 48) u62 62) u100 100),Z1960,Z1960⟩,⟨(R u120 Z2869 120),Z6680,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z314,Z4314,Z7761,Z314⟩,⟨Z1193,(R (R Z5197 u20 20) u32 32),Z1193,Z1193⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨(R Z3205 u128 128),Z6907,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z524,(R (R Z4515 u32 32) u100 100),Z524,Z524⟩,⟨(R u60 Z1417 60),(R (R Z5353 u20 20) u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),(R Z6326 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R Z7192 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4924,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1604 u127 127),(R (R Z5598 u32 32) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3738,(R Z7368 u35 35),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R Z7597 u35 35),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z5078 u20 20) u100 100),Z1025,Z1025⟩,⟨Z1993,Z5968,Z1993,Z1993⟩,⟨(R u60 Z2962 60),Z6759,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4351 u48 48),Z7797,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z5242 u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨Z3339,(R Z7004 u35 35),Z3339,Z3339⟩⟩,⟨⟨Z550,(R (R Z4547 u32 32) u62 62),Z550,Z550⟩,⟨(R Z1464 u124 124),(R (R Z5398 u20 20) u48 48),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2363 109),Z6382,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3569,(R Z7233 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4947 u20 20) u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1727,(R (R Z5645 u48 48) u62 62),Z1727,Z1727⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3823,(R Z7408 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R (R Z7459 u35 35) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R (R Z5708 u32 32) u100 100),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6602,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4216 u100 100),(R Z7697 u35 35),(R u72 Z178 72)⟩,⟨Z1107,(R Z5125 u62 62),Z1107,Z1107⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6809 u35 35),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z483,Z4422,Z483,Z483⟩,⟨Z1354,(R (R Z5272 u48 48) u100 100),Z1354,Z1354⟩,⟨(R u60 Z2262 60),Z6218,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩,⟨⟨Z574,(R (R Z4631 u48 48) u103 103),Z574,Z574⟩,⟨(R u93 Z1499 93),(R Z5473 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6442,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3656,Z7288,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4114 u62 62),(R Z7513 u35 35),(R u1 Z36 1)⟩,⟨Z934,(R (R Z5010 u32 32) u62 62),Z934,Z934⟩,⟨Z1936,(R (R Z5736 u32 32) u62 62),Z1936,Z1936⟩,⟨Z2778,Z6640,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),(R Z4266 u20 20),(R Z7739 u35 35),(R u72 Z276 72)⟩,⟨Z1146,(R (R Z5155 u62 62) u100 100),Z1146,Z1146⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6854 u35 35),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z506,(R Z4471 u32 32),Z506,Z506⟩,⟨Z1394,(R Z5318 u20 20),Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6280,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3469,Z7165,Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z4702 u48 48) u62 62),Z599,Z599⟩,⟨(R u29 Z1564 29),(R (R Z5540 u32 32) u62 62),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6482 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3712,(R Z7323 u35 35),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,Z7541,(R u65 Z68 65)⟩,⟨Z981,(R Z5045 u62 62),Z981,Z981⟩,⟨Z1966,(R Z5800 u62 62),Z1966,Z1966⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6690,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4328 u32 32),(R Z7772 u35 35),(R Z323 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z5206 u20 20) u62 62),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z6128,Z2199,Z2199⟩,⟨Z3209,(R (R Z6934 u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z534,(R (R Z4523 u32 32) u103 103),Z534,Z534⟩,⟨Z1441,(R (R Z5366 u20 20) u32 32),Z1441,Z1441⟩,⟨(R u109 Z2328 109),(R Z6342 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3531,(R Z7196 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4928,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5603 u32 32) u48 48),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z6528,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3763,Z7380,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4172 u48 48),Z7613,(R u65 Z125 65)⟩,⟨Z1035,Z5088,Z1035,Z1035⟩,⟨(R Z2003 u35 35),Z5980,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2990,(R Z6767 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4370,Z7810,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1321,(R Z5250 u103 103),Z1321,Z1321⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨Z3353,Z7022,Z3353,Z3353⟩⟩,⟨⟨Z557,(R Z4563 u100 100),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),Z5418,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2393 45),Z6408,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3575,(R Z7248 u35 35),Z3575,Z3575⟩⟩,⟨⟨Z747,(R Z4958 u103 103),Z747,Z747⟩,⟨Z1736,(R Z5657 u32 32),Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6562,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3861,(R Z7421 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4078 u32 32),(R Z7469 u80 80),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),(R Z4992 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R (R (R Z5712 u32 32) u48 48) u100 100),Z1834,Z1834⟩,⟨(R (R Z2756 u56 56) u62 62),Z6610,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z191 u100 100),Z4227,(R Z7701 u35 35),(R Z191 u100 100)⟩,⟨Z1116,(R Z5133 u48 48),Z1116,Z1116⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R Z3051 u127 127),(R Z6830 u35 35),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z491,(R Z4431 u100 100),Z491,Z491⟩,⟨Z1358,(R Z5285 u103 103),Z1358,Z1358⟩,⟨Z2281,Z6242,Z2281,Z2281⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩,⟨⟨Z579,Z4651,Z579,Z579⟩,⟨(R u29 Z1508 29),(R Z5489 u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R Z6454 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3675,(R Z7297 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4123,Z7524,(R u1 Z40 1)⟩,⟨(R Z958 u20 20),(R (R Z5016 u48 48) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1945,(R Z5754 u100 100),Z1945,Z1945⟩,⟨(R u63 Z2801 63),Z6654,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4280 u20 20),Z7744,(R u72 Z286 72)⟩,⟨Z1155,(R Z5166 u103 103),Z1155,Z1155⟩,⟨Z2178,Z6086,Z2178,Z2178⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6859,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z510,Z4487,Z510,Z510⟩,⟨Z1407,(R (R Z5332 u20 20) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R Z6298 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R Z7179 u35 35),Z3489,Z3489⟩⟩,⟨⟨Z606,(R Z4910 u32 32),Z606,Z606⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5549 u62 62) u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6488 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3718,(R Z7353 u35 35),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,(R Z4151 u100 100),Z7552,Z87⟩,⟨Z985,Z5061,Z985,Z985⟩,⟨Z1971,(R (R Z5826 u62 62) u103 103),Z1971,Z1971⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6696,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),Z4334,(R Z7777 u35 35),(R u72 Z331 72)⟩,⟨(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),Z5215,(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56)⟩,⟨Z2212,Z6138,Z2212,Z2212⟩,⟨Z3319,(R Z6950 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z539,(R Z4530 u32 32),Z539,Z539⟩,⟨Z1447,(R (R Z5373 u20 20) u100 100),Z1447,Z1447⟩,⟨(R u45 Z2338 45),Z6358,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3546,(R Z7200 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z692,(R Z4932 u48 48),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5612 u48 48) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3794,Z7390,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4190 u20 20),Z7625,(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),(R Z5094 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),Z5992,(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨(R Z2995 u124 124),(R Z6779 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4380 u32 32),Z7825,(R u65 Z434 65)⟩,⟨Z1328,(R Z5256 u62 62),Z1328,Z1328⟩,⟨Z2240,(R Z6188 u88 88),Z2240,Z2240⟩,⟨Z3372,(R Z7038 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z561,(R (R Z4583 u62 62) u100 100),Z561,Z561⟩,⟨(R u93 Z1487 93),Z5434,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),(R Z6416 u35 35),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3591,(R Z7257 u35 35),Z3591,Z3591⟩⟩,⟨⟨(R Z771 u80 80),Z4967,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u100 100),(R (R Z5667 u48 48) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6574 u35 35),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3880,(R (R Z7432 u80 80) u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4087,(R Z7481 u80 80),(R u65 Z27 65)⟩,⟨Z922,(R Z4997 u48 48),Z922,Z922⟩,⟨Z1838,(R Z5719 u32 32),Z1838,Z1838⟩,⟨(R u120 Z2764 120),Z6620,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4236 u48 48),Z7716,(R u65 Z227 65)⟩,⟨Z1131,(R Z5141 u32 32),Z1131,Z1131⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨(R u60 Z3056 60),Z6842,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z497,Z4443,Z497,Z497⟩,⟨Z1369,Z5292,Z1369,Z1369⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6258 u35 35),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3456,Z7134,Z3456,Z3456⟩⟩,⟨⟨Z584,(R Z4666 u62 62),Z584,Z584⟩,⟨(R u93 Z1530 93),(R Z5521 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R Z6462 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R Z7302 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4130,(R Z7532 u35 35),(R u1 Z44 1)⟩,⟨Z967,(R Z5027 u62 62),Z967,Z967⟩,⟨Z1950,(R (R (R Z5766 u62 62) u100 100) u103 103),Z1950,Z1950⟩,⟨(R u120 Z2817 120),Z6664,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z291,(R (R Z4296 u20 20) u48 48),Z7751,Z291⟩,⟨Z1167,(R Z5181 u62 62),Z1167,Z1167⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,⟨(R u60 Z3076 60),Z6876,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z517,(R Z4494 u48 48),Z517,Z517⟩,⟨Z1411,(R Z5345 u20 20),Z1411,Z1411⟩,⟨(R u109 Z2318 109),(R Z6310 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,(R Z7188 u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z613 u80 80),(R Z4916 u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5579 u48 48) u62 62),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R Z6500 u35 35),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3724,(R Z7362 u35 35),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4159 u103 103),Z7581,(R u1 Z91 1)⟩,⟨Z1018,(R Z5073 u20 20),Z1018,Z1018⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z6748,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4343,(R Z7784 u35 35),(R u72 Z380 72)⟩,⟨(R u93 Z1281 93),(R Z5230 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,Z6146,Z2218,Z2218⟩,⟨Z3328,Z6968,Z3328,Z3328⟩⟩,⟨⟨Z544,(R (R Z4534 u32 32) u48 48),Z544,Z544⟩,⟨Z1456,(R (R (R Z5377 u20 20) u48 48) u100 100),Z1456,Z1456⟩,⟨(R u109 Z2359 109),Z6370,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,Z7212,Z3563,Z3563⟩⟩,⟨⟨Z696,(R Z4939 u20 20),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5630 u62 62) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3811,(R Z7401 u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4202,(R (R Z7652 u35 35) u88 88),(R Z163 u8 8)⟩,⟨(R u93 Z1070 93),(R Z5100 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2071 72),Z6000,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6788 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z455,Z4386,Z7844,Z455⟩,⟨Z1335,(R Z5261 u32 32),Z1335,Z1335⟩,⟨(R u60 Z2245 60),(R Z6200 u35 35),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3382,(R Z7068 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z566,Z4595,Z566,Z566⟩,⟨(R u93 Z1491 93),(R Z5449 u48 48),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6424,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,(R Z7263 u35 35),Z3613,Z3613⟩⟩,⟨⟨Z776,(R Z4971 u103 103),Z776,Z776⟩,⟨Z1763,(R Z5678 u62 62),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z6582 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3884,(R Z7446 u80 80),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u20 20),(R (R Z7454 u35 35) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4980 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5693 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6592 u35 35),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4211 u32 32),(R Z7680 u88 88),(R u72 Z172 72)⟩,⟨Z1091,(R Z5117 u100 100),Z1091,Z1091⟩,⟨(R u109 Z2110 109),Z6010,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,Z6798,Z3041,Z3041⟩⟩,⟨⟨Z475,(R Z4404 u48 48),Z475,Z475⟩,⟨Z1348,(R (R Z5269 u100 100) u103 103),Z1348,Z1348⟩,⟨(R u60 Z2256 60),Z6210,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩,⟨⟨Z571,(R Z4615 u62 62),Z571,Z571⟩,⟨(R u93 Z1496 93),(R Z5464 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6436,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3637,Z7280,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4102 u48 48),(R (R Z7503 u35 35) u88 88),(R u65 Z32 65)⟩,⟨Z931,(R Z5005 u32 32),Z931,Z931⟩,⟨(R u109 Z1906 109),(R (R (R Z5727 u32 32) u48 48) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2774 120),Z6634,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4258 u20 20),(R Z7736 u35 35),(R Z269 u8 8)⟩,⟨(R Z1143 u88 88),(R (R Z5149 u100 100) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2162,(R Z6066 u35 35),Z2162,Z2162⟩,⟨(R u60 Z3061 60),(R Z6851 u35 35),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z502,(R Z4462 u62 62),Z502,Z502⟩,⟨Z1381,(R (R Z5305 u48 48) u62 62),Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z6272,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3464,(R Z7141 u35 35),Z3464,Z3464⟩⟩,⟨⟨Z593,(R Z4686 u62 62),Z593,Z593⟩,⟨(R u93 Z1535 93),(R Z5530 u62 62),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z6472 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3707,Z7312,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R Z7537 u35 35),(R u65 Z65 65)⟩,⟨Z972,(R Z5037 u48 48),Z972,Z972⟩,⟨Z1961,(R (R Z5794 u62 62) u103 103),Z1961,Z1961⟩,⟨(R u120 Z2872 120),Z6681,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z315,Z4315,(R Z7769 u35 35),Z315⟩,⟨(R Z1195 u88 88),(R (R Z5198 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R Z3206 u128 128),(R Z6908 u35 35),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z529,(R (R Z4516 u32 32) u100 100),Z529,Z529⟩,⟨(R u60 Z1423 60),(R Z5357 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R Z6328 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R (R Z7193 u35 35) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4925,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5599 u32 32),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,Z7372,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R Z7598 u35 35),(R u65 Z116 65)⟩,⟨Z1029,(R Z5081 u20 20),Z1029,Z1029⟩,⟨(R Z1998 u35 35),(R Z5970 u80 80),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2978,Z6761,Z2978,Z2978⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4352 u48 48),Z7798,(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1299 93),(R Z5245 u62 62),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z6162,Z2229,Z2229⟩,⟨Z3341,(R Z7006 u35 35),Z3341,Z3341⟩⟩,⟨⟨Z551,(R (R Z4548 u32 32) u62 62),Z551,Z551⟩,⟨(R Z1465 u124 124),(R (R Z5401 u20 20) u62 62),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3570,(R Z7235 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z722,(R (R Z4950 u20 20) u62 62),Z722,Z722⟩,⟨Z1729,(R (R Z5653 u32 32) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3830,(R Z7409 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R Z7463 u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4986 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R (R (R Z5709 u32 32) u100 100) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z6604,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4219,(R Z7698 u35 35),(R u72 Z179 72)⟩,⟨Z1108,(R Z5128 u100 100),Z1108,Z1108⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6813,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z486,(R Z4426 u32 32),Z486,Z486⟩,⟨Z1355,(R (R Z5275 u62 62) u100 100),Z1355,Z1355⟩,⟨Z2269,Z6220,Z2269,Z2269⟩,⟨Z3432,Z7088,Z3432,Z3432⟩⟩,⟨⟨Z576,(R (R Z4642 u62 62) u103 103),Z576,Z576⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3671,Z7290,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4115 u62 62),Z7514,(R u1 Z37 1)⟩,⟨Z936,(R (R Z5013 u100 100) u103 103),Z936,Z936⟩,⟨Z1937,(R (R Z5738 u32 32) u48 48),Z1937,Z1937⟩,⟨Z2780,Z6644,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4270 u20 20) u32 32),Z7741,(R u72 Z277 72)⟩,⟨(R Z1147 u88 88),(R Z5157 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2173,Z6078,Z2173,Z2173⟩,⟨(R u60 Z3066 60),Z6856,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z507,(R Z4475 u100 100),Z507,Z507⟩,⟨Z1395,(R (R Z5322 u20 20) u48 48),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z6284,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3471,Z7168,Z3471,Z3471⟩⟩,⟨⟨Z600,(R (R Z4703 u48 48) u62 62),Z600,Z600⟩,⟨(R u29 Z1565 29),(R Z5544 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6484 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3713,Z7330,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u32 32),Z7543,(R u65 Z69 65)⟩,⟨Z982,(R (R Z5049 u48 48) u62 62),Z982,Z982⟩,⟨Z1967,(R Z5805 u62 62),Z1967,Z1967⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6692,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4330 u100 100),(R Z7773 u35 35),(R Z325 u8 8)⟩,⟨(R Z1199 u88 88),Z5209,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2205,Z6130,Z2205,Z2205⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6939 u80 80),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z536,(R (R Z4524 u32 32) u103 103),Z536,Z536⟩,⟨Z1442,(R (R Z5367 u20 20) u32 32),Z1442,Z1442⟩,⟨Z2329,(R Z6344 u80 80),Z2329,Z2329⟩,⟨Z3533,(R Z7197 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4929 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5606 u32 32) u62 62),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6534 u35 35),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3773,Z7381,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4182 u62 62),Z7614,(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z5090,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2030,(R Z5982 u88 88),Z2030,Z2030⟩,⟨Z2991,(R Z6770 u35 35),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4374,Z7815,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1322,Z5251,Z1322,Z1322⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨Z3355,Z7024,Z3355,Z3355⟩⟩,⟨⟨Z558,(R Z4567 u100 100),Z558,Z558⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6410,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3578,Z7250,Z3578,Z3578⟩⟩,⟨⟨Z748,Z4960,Z748,Z748⟩,⟨Z1737,(R (R Z5658 u32 32) u48 48),Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6564,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3866,(R (R Z7429 u80 80) u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4079 u32 32),(R Z7472 u80 80),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4993,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R (R (R Z5715 u32 32) u62 62) u100 100),Z1835,Z1835⟩,⟨(R Z2757 u56 56),Z6614,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4231,(R Z7703 u35 35),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z5138 u32 32) u100 100),Z1119,Z1119⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6839 u35 35),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z492,(R Z4432 u100 100),Z492,Z492⟩,⟨Z1359,(R Z5286 u103 103),Z1359,Z1359⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6246 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3452,Z7100,Z3452,Z3452⟩⟩,⟨⟨Z580,(R Z4654 u48 48),Z580,Z580⟩,⟨(R u93 Z1527 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6456 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,(R (R Z7298 u35 35) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4126 u20 20),Z7525,(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R (R Z5019 u62 62) u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1946,(R (R Z5759 u62 62) u100 100),Z1946,Z1946⟩,⟨(R u63 Z2804 63),Z6656,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4290 u20 20),Z7746,(R u72 Z287 72)⟩,⟨Z1158,(R (R Z5170 u62 62) u103 103),Z1158,Z1158⟩,⟨Z2179,Z6090,Z2179,Z2179⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6863,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z511,Z4490,Z511,Z511⟩,⟨Z1408,(R (R Z5335 u20 20) u48 48),Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R Z6300 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,Z7180,Z3491,Z3491⟩⟩,⟨⟨Z607,(R Z4911 u100 100),Z607,Z607⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5554 u48 48),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩,⟨Z3719,Z7357,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4155,Z7559,Z88⟩,⟨Z986,(R Z5063 u100 100),Z986,Z986⟩,⟨Z1972,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4336,(R Z7778 u35 35),(R u72 Z332 72)⟩,⟨(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),(R Z5217 u48 48),(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R Z2214 u35 35),Z6140,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩,⟨⟨Z541,(R Z4531 u32 32),Z541,Z541⟩,⟨Z1450,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3547,(R Z7206 u35 35),Z3547,Z3547⟩⟩,⟨⟨Z693,(R Z4935 u62 62),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5615 u62 62) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6541,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3795,Z7393,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R (R Z7634 u35 35) u88 88),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5095,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R Z5994 u35 35),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R Z2996 u124 124),(R (R Z6781 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4382 u100 100),Z7830,(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5258 u32 32) u100 100),Z1329,Z1329⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩,⟨⟨Z562,(R Z4590 u103 103),Z562,Z562⟩,⟨(R u93 Z1488 93),(R Z5438 u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6418,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3593,(R Z7258 u35 35),Z3593,Z3593⟩⟩,⟨⟨(R Z772 u80 80),(R Z4968 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1760 u100 100),(R (R Z5670 u62 62) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2614 113),(R Z6576 u35 35),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3881,(R Z7442 u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R Z7484 u80 80),(R u65 Z28 65)⟩,⟨Z923,(R Z5000 u62 62),Z923,Z923⟩,⟨(R Z1843 u35 35),(R (R Z5720 u32 32) u48 48),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2768,Z6622,Z2768,Z2768⟩⟩,⟨⟨Z244,(R Z4246 u62 62),Z7725,Z244⟩,⟨Z1139,(R Z5142 u32 32),Z1139,Z1139⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6843,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z498,Z4446,Z498,Z498⟩,⟨Z1370,(R Z5293 u48 48),Z1370,Z1370⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6260 u35 35),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3458,Z7135,Z3458,Z3458⟩⟩,⟨⟨Z585,(R Z4667 u62 62),Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z5522 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z6464 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,(R Z7303 u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4132,(R Z7533 u35 35),(R u1 Z45 1)⟩,⟨Z968,(R Z5029 u103 103),Z968,Z968⟩,⟨Z1951,(R (R Z5769 u48 48) u100 100),Z1951,Z1951⟩,⟨(R u120 Z2820 120),Z6668,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z293,(R (R Z4306 u20 20) u62 62),Z7752,Z293⟩,⟨Z1172,(R (R Z5185 u48 48) u62 62),Z1172,Z1172⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6879,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z518,(R Z4495 u48 48),Z518,Z518⟩,⟨Z1412,(R (R Z5347 u20 20) u48 48),Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R (R Z6314 u35 35) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R Z7189 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z614 u80 80),(R Z4919 u62 62),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5587 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R Z7363 u35 35),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4162,Z7586,(R u1 Z99 1)⟩,⟨Z1019,(R Z5074 u20 20),Z1019,Z1019⟩,⟨Z1976,Z5960,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R Z6749 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4346,(R Z7785 u35 35),(R u72 Z383 72)⟩,⟨(R u93 Z1286 93),Z5235,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z6148,Z2220,Z2220⟩,⟨Z3333,(R Z6979 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z545,(R (R Z4535 u32 32) u48 48),Z545,Z545⟩,⟨(R Z1461 u124 124),(R (R (R Z5380 u20 20) u62 62) u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2360 109),Z6372,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,Z7224,Z3564,Z3564⟩⟩,⟨⟨(R Z718 u80 80),(R Z4940 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5633 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3813,(R (R Z7402 u35 35) u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4203,(R (R Z7653 u35 35) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),(R Z5105 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6002,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6789 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z459,Z4387,Z7846,Z459⟩,⟨Z1342,(R Z5262 u32 32),Z1342,Z1342⟩,⟨Z2246,Z6202,Z2246,Z2246⟩,⟨Z3385,(R Z7069 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z567,Z4599,Z567,Z567⟩,⟨(R u93 Z1492 93),(R (R Z5454 u32 32) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2466,Z6426,Z2466,Z2466⟩,⟨Z3620,Z7267,Z3620,Z3620⟩⟩,⟨⟨Z778,Z4973,Z778,Z778⟩,⟨Z1811,(R Z5681 u103 103),Z1811,Z1811⟩,⟨Z2628,(R Z6584 u35 35),Z2628,Z2628⟩,⟨Z3885,(R Z7448 u80 80),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4062,(R (R Z7455 u35 35) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5696 u62 62),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6594 u35 35),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4212 u32 32),(R Z7688 u35 35),(R u72 Z173 72)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,Z6801,Z3045,Z3045⟩⟩,⟨⟨Z478,(R Z4414 u62 62),Z478,Z478⟩,⟨Z1349,(R Z5270 u100 100),Z1349,Z1349⟩,⟨Z2257,Z6212,Z2257,Z2257⟩,⟨Z3422,Z7085,Z3422,Z3422⟩⟩,⟨⟨Z572,(R Z4623 u103 103),Z572,Z572⟩,⟨(R u93 Z1497 93),(R (R Z5468 u48 48) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6438,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3639,Z7281,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4103 u48 48),(R Z7504 u88 88),(R u65 Z34 65)⟩,⟨Z932,(R Z5006 u32 32),Z932,Z932⟩,⟨(R Z1920 u103 103),(R (R (R Z5730 u32 32) u62 62) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2775 120),Z6636,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4260 u20 20),(R Z7737 u35 35),(R Z270 u8 8)⟩,⟨(R Z1144 u88 88),(R Z5150 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2164,(R Z6068 u35 35),Z2164,Z2164⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6852 u35 35),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z503,(R Z4464 u62 62),Z503,Z503⟩,⟨Z1382,(R Z5313 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2301 45),Z6274,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3465,Z7153,Z3465,Z3465⟩⟩,⟨⟨Z594,(R Z4687 u62 62),Z594,Z594⟩,⟨(R u93 Z1536 93),(R (R Z5532 u32 32) u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R Z6474 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,Z7317,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,Z7539,(R u65 Z66 65)⟩,⟨Z979,(R Z5040 u62 62),Z979,Z979⟩,⟨Z1962,Z5796,Z1962,Z1962⟩,⟨(R u120 Z2878 120),Z6682,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z320,Z4316,(R Z7770 u35 35),Z320⟩,⟨(R Z1196 u88 88),(R Z5201 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨(R Z3207 u128 128),Z6912,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z531,(R Z4519 u32 32),Z531,Z531⟩,⟨(R u60 Z1429 60),(R (R Z5358 u20 20) u48 48),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),(R Z6330 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R Z7194 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4926 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5600 u32 32) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3741,Z7374,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4170 u48 48),(R Z7599 u35 35),(R u65 Z117 65)⟩,⟨Z1030,(R (R Z5083 u20 20) u48 48),Z1030,Z1030⟩,⟨(R Z1999 u35 35),Z5974,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2979,(R Z6764 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4362 u62 62),Z7803,(R (R u72 Z402 72) u88 88)⟩,⟨Z1304,(R Z5248 u100 100),Z1304,Z1304⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨Z3351,(R Z7007 u35 35),Z3351,Z3351⟩⟩,⟨⟨Z555,(R Z4555 u100 100),Z555,Z555⟩,⟨(R u29 Z1473 29),(R (R Z5406 u20 20) u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z6394,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3572,Z7240,Z3572,Z3572⟩⟩,⟨⟨Z724,(R Z4955 u32 32),Z724,Z724⟩,⟨Z1730,(R Z5654 u32 32),Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3854,(R (R Z7411 u80 80) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R Z7465 u80 80),(R u65 Z21 65)⟩,⟨Z883,(R Z4989 u62 62),Z883,Z883⟩,⟨Z1832,(R (R Z5710 u32 32) u100 100),Z1832,Z1832⟩,⟨Z2731,Z6606,Z2731,Z2731⟩⟩,⟨⟨Z181,Z4220,(R Z7699 u35 35),Z181⟩,⟨Z1111,Z5131,Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6022,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3049 u124 124),(R (R Z6820 u35 35) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z488,(R Z4427 u32 32),Z488,Z488⟩,⟨Z1356,(R Z5280 u48 48),Z1356,Z1356⟩,⟨Z2272,(R Z6234 u80 80),Z2272,Z2272⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩,⟨⟨Z577,(R (R Z4643 u62 62) u103 103),Z577,Z577⟩,⟨(R u29 Z1505 29),(R Z5479 u62 62),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R Z6450 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3672,(R (R Z7295 u80 80) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u62 62),(R Z7522 u35 35),(R u1 Z38 1)⟩,⟨Z953,(R Z5014 u100 100),Z953,Z953⟩,⟨Z1940,(R (R Z5741 u32 32) u62 62),Z1940,Z1940⟩,⟨Z2785,Z6645,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4271 u20 20) u32 32),Z7742,(R u72 Z284 72)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨Z2176,Z6080,Z2176,Z2176⟩,⟨(R u60 Z3067 60),Z6857,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z508,(R Z4476 u100 100),Z508,Z508⟩,⟨Z1396,(R (R Z5330 u20 20) u100 100),Z1396,Z1396⟩,⟨(R (R u45 Z2312 45) u61 61),Z6288,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3472,(R Z7173 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z601,(R (R Z4704 u48 48) u62 62),Z601,Z601⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5545 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2518 113),(R Z6485 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3715,(R Z7341 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4147 u32 32),Z7544,(R u65 Z70 65)⟩,⟨Z983,(R Z5057 u20 20),Z983,Z983⟩,⟨Z1968,(R (R Z5821 u62 62) u103 103),Z1968,Z1968⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6693,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4331 u100 100),(R Z7774 u35 35),(R u72 Z328 72)⟩,⟨Z1200,(R Z5212 u100 100),Z1200,Z1200⟩,⟨(R Z2210 u35 35),(R Z6134 u35 35),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6941 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z537,(R Z4527 u32 32),Z537,Z537⟩,⟨Z1444,(R (R (R Z5368 u20 20) u32 32) u48 48),Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3542,(R Z7198 u80 80),Z3542,Z3542⟩⟩,⟨⟨Z671,Z4930,Z671,Z671⟩,⟨Z1659,(R Z5608 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R Z6536 u35 35),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3774,Z7383,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4183 u62 62),Z7616,(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),(R Z5091 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2031,Z5988,Z2031,Z2031⟩,⟨(R Z2993 u124 124),Z6772,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z406,(R Z4378 u32 32),Z7820,Z406⟩,⟨Z1323,Z5252,Z1323,Z1323⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨Z3357,Z7028,Z3357,Z3357⟩⟩,⟨⟨Z559,(R (R Z4571 u48 48) u100 100),Z559,Z559⟩,⟨(R u93 Z1485 93),(R Z5426 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3579,Z7252,Z3579,Z3579⟩⟩,⟨⟨Z750,(R Z4961 u48 48),Z750,Z750⟩,⟨Z1755,(R (R Z5661 u32 32) u62 62),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6570 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3868,(R (R Z7430 u80 80) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u32 32),(R Z7476 u80 80),(R u65 Z25 65)⟩,⟨Z920,(R Z4994 u103 103),Z920,Z920⟩,⟨Z1836,(R (R Z5717 u32 32) u103 103),Z1836,Z1836⟩,⟨(R (R Z2760 u56 56) u62 62),Z6616,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4234 u48 48),Z7709,(R u65 Z221 65)⟩,⟨Z1120,(R Z5139 u32 32),Z1120,Z1120⟩,⟨Z2151,Z6038,Z2151,Z2151⟩,⟨(R u60 Z3054 60),Z6840,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,Z4434,Z495,Z495⟩,⟨Z1360,(R (R Z5287 u48 48) u103 103),Z1360,Z1360⟩,⟨(R Z2290 u100 100),Z6252,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3454,(R Z7111 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z582,(R Z4655 u48 48),Z582,Z582⟩,⟨(R u93 Z1528 93),Z5512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z6458 u35 35) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R Z7299 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4127 u20 20),Z7528,(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R Z5021 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1947,(R (R Z5762 u100 100) u103 103),Z1947,Z1947⟩,⟨(R u63 Z2807 63),Z6658,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4294 u20 20) u48 48),Z7748,(R u72 Z288 72)⟩,⟨Z1160,(R Z5173 u48 48),Z1160,Z1160⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6869,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1409,(R (R Z5341 u20 20) u32 32),Z1409,Z1409⟩,⟨(R u109 Z2316 109),(R (R Z6302 u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3493,Z7181,Z3493,Z3493⟩⟩,⟨⟨Z611,(R Z4913 u103 103),Z611,Z611⟩,⟨(R u93 Z1580 93),(R (R Z5564 u62 62) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3721,Z7359,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4156,(R Z7571 u88 88),(R u1 Z89 1)⟩,⟨Z988,(R Z5065 u103 103),Z988,Z988⟩,⟨Z1973,(R Z5841 u62 62),Z1973,Z1973⟩,⟨(R u113 Z2921 113),Z6726,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4338 u103 103),(R Z7780 u35 35),(R u72 Z334 72)⟩,⟨Z1254,(R Z5225 u100 100),Z1254,Z1254⟩,⟨(R Z2215 u35 35),Z6142,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3323,Z6954,Z3323,Z3323⟩⟩,⟨⟨Z542,(R Z4532 u32 32),Z542,Z542⟩,⟨Z1451,(R (R Z5375 u20 20) u100 100),Z1451,Z1451⟩,⟨(R u109 Z2357 109),(R Z6366 u35 35),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3548,Z7207,Z3548,Z3548⟩⟩,⟨⟨Z694,(R Z4937 u20 20),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3799,Z7395,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4196,(R Z7641 u88 88),Z141⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R Z5996 u35 35),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R Z2998 u124 124),(R (R Z6784 u35 35) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4384 u100 100),Z7835,(R u65 Z441 65)⟩,⟨Z1330,(R Z5259 u32 32),Z1330,Z1330⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨Z3375,Z7054,Z3375,Z3375⟩⟩,⟨⟨Z563,(R Z4591 u103 103),Z563,Z563⟩,⟨(R u93 Z1489 93),(R Z5443 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6420,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3595,(R Z7259 u35 35),Z3595,Z3595⟩⟩,⟨⟨(R Z773 u80 80),(R Z4969 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1761 u100 100),Z5673,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2615 113),(R Z6578 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3882,(R (R Z7444 u35 35) u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4090 u103 103),(R Z7486 u80 80),(R u65 Z29 65)⟩,⟨Z924,(R (R Z5002 u32 32) u100 100),Z924,Z924⟩,⟨Z1871,(R (R Z5723 u32 32) u62 62),Z1871,Z1871⟩,⟨(R u120 Z2771 120),Z6624,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,(R Z4247 u62 62),(R Z7733 u35 35),Z247⟩,⟨Z1140,(R (R Z5143 u32 32) u48 48),Z1140,Z1140⟩,⟨Z2158,(R Z6054 u88 88),Z2158,Z2158⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6848 u35 35),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z499,(R Z4450 u48 48),Z499,Z499⟩,⟨Z1374,(R Z5296 u62 62),Z1374,Z1374⟩,⟨(R (R Z2294 u100 100) u124 124),Z6262,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3460,(R Z7138 u35 35),Z3460,Z3460⟩⟩,⟨⟨Z588,(R Z4668 u62 62),Z588,Z588⟩,⟨(R u93 Z1532 93),(R Z5524 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R Z6466 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3689,(R Z7305 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4134,(R Z7534 u35 35),(R u65 Z62 65)⟩,⟨Z969,(R Z5030 u103 103),Z969,Z969⟩,⟨Z1956,(R (R Z5772 u62 62) u100 100),Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),Z6674,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4308 u20 20) u62 62),Z7754,Z298⟩,⟨Z1186,(R Z5193 u20 20),Z1186,Z1186⟩,⟨Z2184,Z6108,Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6898,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z519,(R Z4496 u48 48),Z519,Z519⟩,⟨Z1413,(R (R Z5350 u20 20) u62 62),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R Z6316 u35 35) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R (R Z7190 u80 80) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z616 u80 80),Z4922,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,(R Z7364 u35 35),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4163,(R Z7588 u35 35),(R u1 Z100 1)⟩,⟨Z1023,(R Z5075 u20 20),Z1023,Z1023⟩,⟨Z1980,Z5962,Z1980,Z1980⟩,⟨Z2942,(R Z6755 u35 35),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z386 72),Z4347,(R Z7789 u35 35),(R u72 Z386 72)⟩,⟨(R u93 Z1287 93),(R Z5237 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z6150,Z2223,Z2223⟩,⟨Z3335,(R Z7002 u35 35),Z3335,Z3335⟩⟩,⟨⟨Z546,(R (R Z4536 u32 32) u48 48),Z546,Z546⟩,⟨(R Z1462 u124 124),(R (R Z5385 u20 20) u48 48),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),Z6374,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3566,(R (R Z7229 u35 35) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4941 u20 20) u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R Z5636 u62 62),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6550,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3816,(R Z7403 u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4206,(R (R Z7654 u35 35) u88 88),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),(R Z5107 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6004,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u60 Z3009 60),(R Z6790 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z465,Z4388,Z465,Z465⟩,⟨Z1343,(R (R Z5263 u32 32) u48 48),Z1343,Z1343⟩,⟨(R u60 Z2250 60),Z6204,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3390,(R (R Z7070 u80 80) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z568,(R Z4602 u48 48),Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z5455 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,Z6428,Z2472,Z2472⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z802 u8 8) u32 32) u48 48),(R Z4974 u48 48),(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5682 u48 48) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6586 u35 35),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3886,(R Z7450 u80 80),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30174 ok30174)
