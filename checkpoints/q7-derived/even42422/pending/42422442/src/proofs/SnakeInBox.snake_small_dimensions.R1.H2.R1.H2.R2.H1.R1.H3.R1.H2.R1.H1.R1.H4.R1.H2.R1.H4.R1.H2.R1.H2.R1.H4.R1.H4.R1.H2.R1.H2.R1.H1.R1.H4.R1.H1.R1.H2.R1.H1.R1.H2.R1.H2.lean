import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 7084252369413516525592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 810727102260609040) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218149) (lf 105563585773596) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 127552879132686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 109964249595944) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864357) (lf 14227767326) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 882790749182656534) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 7674638259462424887334) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 918813493921300496) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1044931880975925296) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 134154378182736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 7084324427007554584600) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 9371954901322555981888) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 6493992579054663139336) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758505099) (lf 878287699444989976) (lf 13758505099) (lf 13758505099)) (node (lf 97318524477583) (lf 109955994943518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 1130485979371716622) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324271) (lf 114359142055956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 918828887084204072) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 1130500274499485732) (lf 16309182611) (lf 16309182611)) (node (lf 1007731) (lf 8707908129171172032550) (lf 1007731) (lf 1007731))) (node (node (lf 221195) (lf 6420241635954756255760) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 9371954890327439704108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 1130534360702631992) (lf 6241820749) (lf 6241820749)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 138548666662936) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 138552156323916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 7674638242969750470664) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891648376964) (lf 89620666974236) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 35737416622121) (lf 11677319198) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124504285601153092) (lf 16845488142) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880243) (lf 129752439291926) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 12214255656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1130538757407031332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544365527102) (lf 9003056039848619868208) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4362330137) (lf 7084369458605781860368) (lf 4362330137) (lf 4362330137)) (node (lf 9224227824150015983770) (lf 123156980039726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 936857584546742342) (lf 8523620447) (lf 8523620447)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 864776894657396764) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 2056219) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 134149546344456) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95667109314694) (lf 98960543219742) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318457409680) (lf 1144014369366392862) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449698375) (lf 882790749048438804) (lf 7449698375) (lf 7449698375)) (node (lf 139104664461493) (lf 101166076067876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 7379382255796850196496) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1008922871206674472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1071947981182058534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 9002902928456405270596) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207314849808) (lf 9371846788543219826704) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1071971070926241872) (lf 123709958095056) (lf 123709958095056)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 83565568311320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 8265060184905422045248) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 878307490117713936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34637904994343) (lf 9298077833243826683932) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 6493992585651732906004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 1335336) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337380) (lf 1144031961552699422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 936833944711200790) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896633) (lf 7231952430489609371686) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462601) (lf 1134986279256309776) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130534360165761072) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 135255768875116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 98966247473176) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 112163608428616) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537279621) (lf 89620398538776) (lf 10537279621) (lf 10537279621)) (node (lf 131403384938639) (lf 139646432772126) (lf 131403384938639) (lf 131403384938639)) (node (lf 614411) (lf 1130494775464869902) (lf 614411) (lf 614411)) (node (lf 140203773452463) (lf 6125057705276382412822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 819750793317302312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045637) (lf 891802896575283236) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056435) (lf 101166881374256) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 7822194185559232315408) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 7084369475098456277038) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1130512371275055172) (lf 8389369885) (lf 8389369885)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 783712100156686364) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 138552693194836) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 918833285130780702) (lf 26941055115281) (lf 26941055115281)) (node (lf 15906480331) (lf 1071941932995690510) (lf 15906480331) (lf 15906480331)) (node (lf 68727329415253) (lf 6494001601647080685604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 12885426216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1130504672680280102) (lf 65426781003847) (lf 65426781003847)) (node (lf 9408965512754617893054) (lf 8781532985775163473976) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 9297978747454954586128) (lf 6510092319) (lf 6510092319)) (node (lf 4362575901) (lf 7379562419573154644020) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1044943975603830854) (lf 6376054815) (lf 6376054815)) (lf 3277113))) (node (node (node (lf 13355901063) (lf 684626312694005776) (lf 13355901063) (lf 13355901063)) (node (lf 11068316686594672508964) (lf 7084333436405832597532) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 963880284776317062) (lf 1130484879457419272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 82472901722126) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 109955995164702) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 963875879145439262) (lf 1466419) (lf 1466419)) (node (lf 12322848423588385046542) (lf 10403086356) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826975260727) (lf 108862657576996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386017198226) (lf 702640708720492560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558581) (lf 1144037459110920232) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1107976778201088038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 130855037943876) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 8265006136212335362102) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 15570526312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 954846689523646488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656622) (lf 8265096213702441074752) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693637) (lf 6493893499862860808200) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609030) (lf 954842291477438480) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 25841409253391) (lf 123155772080156) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598604) (lf 6494001592850987663380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 16912449566) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329702032) (lf 1130531059885998102) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007273) (lf 8560118003799113007142) (lf 2007273) (lf 2007273))) (node (node (lf 101165338640532) (lf 819734300642836496) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 9298059827641410191404) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395)) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 8265006119719660945432) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7231871349203642138632) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758603409) (lf 878307490654584856) (lf 13758603409) (lf 13758603409)) (node (lf 8781442908838841073806) (lf 1008900880973791262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 1130504671069667342) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663150) (lf 91269531746326) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 819754091852234792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879316) (lf 1044925283906158628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675216444) (lf 107763951239216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873428) (lf 7084333429808762830864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 13154607172) (lf 15101304989) (lf 15101304989)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 918820090991067164) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 139652339056726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 10940022812) (lf 3154370575) (lf 3154370575)) (node (lf 11215841098488869093392) (lf 1135006070465789982) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832738501) (lf 1130538755930636302) (lf 14832738501) (lf 14832738501)) (node (lf 16980549875) (lf 8707610890496253411364) (lf 16980549875) (lf 16980549875))) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (node (lf 100617327796375) (lf 954873077803057192) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672326) (lf 1130512369261789222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089153) (lf 127555697705016) (lf 2089153) (lf 2089153))) (node (node (lf 4362313745) (lf 8265006115321614434320) (lf 4362313745) (lf 4362313745)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1130534361642156102) (lf 15101321431) (lf 15101321431)) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 89619861585936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532865973856059428) (lf 98966515908636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 747682759421771784) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473609) (lf 123156241842206) (lf 3288473609) (lf 3288473609)) (node (lf 16308936883) (lf 1144019866924613662) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 1107970730417373204) (lf 5436448841) (lf 5436448841)) (node (lf 17114783987) (lf 130852890460196) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 8264843985735028801552) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 7084333445201925619756) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 882802294390292528) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 9298167898639304491024) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 16846258284) (lf 1876163) (lf 1876163)) (lf 3457357)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 783709901133512728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 117660629778496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 7674521149379438624776) (lf 6778560549) (lf 6778560549))) (node (node (lf 1400971) (lf 9664225296) (lf 1400971) (lf 1400971)) (node (lf 91277957943850287122169870) (lf 95660598951966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 1130538755527983112) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298226494919463764140) (lf 8707655917696434176020) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 819754099167117364) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 810742494416699432) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1130538756467507222) (lf 14430150867) (lf 14430150867)) (node (lf 135256306679992) (lf 114360350015526) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269787) (lf 963849490866176016) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 116559775957036) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1044936279022436408) (lf 6510321749) (lf 6510321749)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 112160387203096) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 8707610875103090622472) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758734469) (lf 10201096216) (lf 13758734469) (lf 13758734469)) (node (lf 1450033) (lf 864786790262095902) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 1130512367651176462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 8707691947592964833302) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 13691543628) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 12080021544) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 9335178535360133824700) (lf 114361021104176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080612369) (lf 7084360451406527102992) (lf 2080612369) (lf 2080612369)) (node (lf 2056371) (lf 9371810776238875213870) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 1071964473856475204) (lf 16980353181) (lf 16980353181)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 10469228572) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 85221681618958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79174434898054) (lf 13086556190) (lf 79174434898054) (lf 79174434898054)) (node (lf 97318524526737) (lf 954863182198259742) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376005703) (lf 747682760227078164) (lf 6376005703) (lf 6376005703)) (node (lf 16980549813) (lf 8560081973902582349860) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 5756068777307456864272) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 1144024264971190312) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 16845684774) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980385985) (lf 8707908139066776682552) (lf 16980385985) (lf 16980385985))) (node (node (lf 6509764625) (lf 7527172381168909221904) (lf 6509764625) (lf 6509764625)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 6510321745) (lf 16846028880) (lf 6510321745) (lf 6510321745)) (lf 3522881))) (node (node (node (lf 79791760605869320014209028) (lf 107212047712272) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 103915728511141) (lf 7527136358968959959068) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 828747552714588168) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 107761669537806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456911) (lf 548894) (lf 11879456911) (lf 11879456911)) (node (lf 8929043885775664726162) (lf 1008918473160097822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 747682760361295894) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 9003056033251550101540) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 783705503086919696) (lf 3825410071) (lf 3825410071)) (node (lf 31339638497305) (lf 9297969755648862617644) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 936845489918836784) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 9003056051943247773766) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 9372080975723843518480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 16846323828) (lf 1892547) (lf 1892547)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 1026919682631049378) (lf 7379400274593406222360) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 9298059838636526469184) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 819744752043212816) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486564) (lf 109961632350236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 936833943771676680) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 130851414065166) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11879456905) (lf 112163272884264) (lf 11879456905) (lf 11879456905)) (node (lf 64325255864341) (lf 1144030862041055262) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 1130511268676403222) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9372058511608756486326) (lf 96768163708966) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410057) (lf 954842291477135376) (lf 3825410057) (lf 3825410057)) (node (lf 101717107974297) (lf 7822284272944942678060) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 135253889826896) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8264916047727113371672) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953526449) (lf 138551351017536) (lf 12953526449) (lf 12953526449)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611119755) (lf 89620398456856) (lf 11611119755) (lf 11611119755)) (node (lf 131403519221927) (lf 112155286634526) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 738675560569667598) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735143) (lf 127553281785876) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 963864884028997672) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 828752501791981604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007723) (lf 9003056034351061729318) (lf 1007723) (lf 1007723))) (node (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 138550008840236) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130537659237564472) (lf 8389369941) (lf 8389369941)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 139648178307096) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 139651667968076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 96766150443016) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453732490) (lf 107212853018652) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 26941189333009) (lf 1135002771930857502) (lf 26941189333009) (lf 26941189333009)) (node (lf 12249124504285802504260) (lf 1044920335231418382) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16309182643) (lf 130851950936086) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 918839882200645672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 792724804284579878) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457101795695841518534718) (lf 9003074054247129382960) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509813785) (lf 7379517363785671557136) (lf 6509813785) (lf 6509813785)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 1130517868967493702) (lf 6510338079) (lf 6510338079)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416811) (lf 10469310492) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 138004682096667) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 135249057988616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 105564055535646) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 900825483422728222) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862215) (lf 891797948303196180) (lf 7449862215) (lf 7449862215)) (node (lf 9298262528114529304756) (lf 8560118002699601379364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145159) (lf 7822104113566684741648) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 14227767336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1130534359494672422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 114362363281476) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 7379562420672666271798) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130534362313244752) (lf 843877) (lf 843877)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 774702701744472088) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 112163071557696) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 900809545336029200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 9127813128) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 6789140490831622602772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936845489248256136) (lf 548904) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 15033171998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 10403102742) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023657) (lf 7305739406784581795878) (lf 2023657) (lf 2023657))) (node (node (lf 101715094446217) (lf 1143993478645268496) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 9298023798844391161900) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1130537658700693552) (lf 1728715) (lf 1728715)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 100065759117336) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 116561655005256) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021445) (lf 810737553325326360) (lf 11611021445) (lf 11611021445)) (node (lf 131404458745999) (lf 783720896249823262) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 792718756098211854) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663206) (lf 6493992586751244533782) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86321931657349) (lf 12885426211) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 864786790262095912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 8560118009296671146032) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 94567664025616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 7896026214343152943150) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 936856485035114564) (lf 15101305045) (lf 15101305045)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 819740897712521244) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 963877533110681628) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605713) (lf 954862082686615582) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 1130534357884059662) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329169461) (lf 6789149506826970382372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 1135012667535654952) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 882796796832153638) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089213) (lf 108863999754296) (lf 2089213) (lf 2089213))) (node (node (lf 1946361873) (lf 9371765723749927010320) (lf 1946361873) (lf 1946361873)) (node (lf 8389140541) (lf 7527136372163099492404) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 1130531063107223622) (lf 1040479) (lf 1040479)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 95667980976156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 1130485978969063432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241481) (lf 90169483231246) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473615) (lf 112155286855710) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 1008911876090232862) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054862) (lf 16845537300) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 65428660084791) (lf 114360215797796) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026202252887867526) (lf 702640709391581200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 16912449576) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 1130538757541249062) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 134153572876356) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 9371900831738748370960) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 105565330604086) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 16846225512) (lf 1892581) (lf 1892581)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 963853888912605208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 78074452492296) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609028) (lf 1008895936393117712) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34637770711055) (lf 138548935098396) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 91269397528596) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 17046683678) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 1071941933532561430) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007225) (lf 8707691956389057855526) (lf 2007225) (lf 2007225))) (node (node (lf 828746454143238280) (lf 864770297587630096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 8265060173910305767468) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 936849887965347896) (lf 1663131) (lf 1663131)) (lf 3244321))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 105563317338136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 7674593206973476683784) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734481) (lf 918817891968114712) (lf 13758734481) (lf 13758734481)) (node (lf 8781505959783715651726) (lf 11543085086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 882790748645785614) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 96767089967126) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108257235077) (lf 1135012667535679552) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 864790088797028392) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1130531060825522212) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050138345532) (lf 8707746005082144538672) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080563215) (lf 7379481334988652527632) (lf 2080563215) (lf 2080563215)) (node (lf 2056383) (lf 7896071250339426730030) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 954848888546902044) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 138553498501216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 7674728314962298044424) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 10469531676) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908654132681310224) (lf 1144013269854748702) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15906480325) (lf 1130485979774369812) (lf 15906480325) (lf 15906480325)) (node (lf 16443662517) (lf 9002758795676143108132) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 17046986878) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 963880277192015912) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 936839992360697894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114603713) (lf 129754720993336) (lf 17114603713) (lf 17114603713))) (node (node (lf 6509797393) (lf 105562780467216) (lf 6509797393) (lf 6509797393)) (node (lf 4094009373) (lf 9298023803242437673012) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1130537660177088582) (lf 17114603743) (lf 17114603743)) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 79169333739536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410596) (lf 7379517370382741323804) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535120453701) (lf 1130494775062216712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 8560081961807954444302) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 123158389325854) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 13422362654) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 1130538756333289492) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 134151425392676) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910037) (lf 85771570872336) (lf 1677910037) (lf 1677910037)) (node (lf 31339772715033) (lf 95669054717996) (lf 31339772715033) (lf 31339772715033)) (node (lf 778315) (lf 1130511270421233712) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 130855172161606) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338053) (lf 9371954874934276915216) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 8265060179407863906358) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 15973179502) (lf 1876131) (lf 1876131)) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 864774695634141208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575609) (lf 9298122889031309770816) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 82472499068936) (lf 15906709733) (lf 15906709733))) (node (node (lf 1663115) (lf 13087408144) (lf 1663115) (lf 1663115)) (node (lf 91277957943850287122137102) (lf 98959536488478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 698139315632504846) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413527748780) (lf 101165002326036) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 819749693805658152) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 127554489745446) (lf 2056315) (lf 2056315))) (node (node (lf 237595) (lf 9664004112) (lf 237595) (lf 237595)) (node (lf 516139) (lf 117659287601196) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130531062167699512) (lf 6510321741) (lf 6510321741)) (lf 3260709))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 31338833158153) (lf 9298077831044803428376) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 9298113888429124780108) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 9002758780282980319240) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758734493) (lf 13087473688) (lf 13758734493) (lf 13758734493)) (node (lf 26941189365801) (lf 900815587817930782) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249052440094493458500) (lf 936833944174329870) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 13690830915) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 900819985864507432) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 1098968479434702884) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 8560226095687728234544) (lf 2089087) (lf 2089087))) (node (node (lf 4362330141) (lf 7379508356586416799760) (lf 4362330141) (lf 4362330141)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 1134992876326076444) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 90170356359204) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 94568939094046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783057) (lf 963870381587218462) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449747527) (lf 1130494775867523092) (lf 7449747527) (lf 7449747527)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 684626310210977808) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 1008918473160097832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1044926383417786406) (lf 122609976533143) (lf 122609976533143)) (node (lf 1843393) (lf 9003074058645175894072) (lf 1843393) (lf 1843393))) (node (node (lf 6510092313) (lf 7822320286348798918672) (lf 6510092313) (lf 6510092313)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1044949473161969744) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 783715955024183312) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686309) (lf 7822284264148849655836) (lf 11879686309) (lf 11879686309)) (node (lf 44535120453641) (lf 1130504670667014152) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 1597470) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 13690830878) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 792718756635082774) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 9003074047650059616292) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301641) (lf 819734300642754576) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 7084369473998944649260) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1130517867491098672) (lf 1810643) (lf 1810643)) (node (lf 3490059) (lf 127557308317776) (lf 3490059) (lf 3490059))) (node (node (lf 88255274414891845003001860) (lf 702645106767003672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 123157516910646) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 16846340214) (lf 1892515) (lf 1892515)) (lf 3539279))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8264843990133075312664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 864780748316999696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 1130517864806744072) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 135249460641806) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14026940553) (lf 123158389325864) (lf 14026940553) (lf 14026940553)) (node (lf 64324987297813) (lf 14362001438) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 891797948437413910) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 1008885487810887696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 7896071249239915102252) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130533260654116912) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 129757942218856) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 139650862661696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758603403) (lf 83567380250648) (lf 13758603403) (lf 13758603403)) (node (lf 131404458762415) (lf 116553870016542) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249731208) (lf 1130493675953225742) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 129752305074196) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626131) (lf 963877535526600768) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 11543085096) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1130504672546062372) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 7231952435987167510576) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 6715389541134645952528) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 139649520484396) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1130538758749208632) (lf 6241820701) (lf 6241820701)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 85764591566876) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 117661971955796) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453683332) (lf 774708756574732316) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 35737416622097) (lf 1144009971319816222) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432139) (lf 1130531059349127182) (lf 14027432139) (lf 14027432139)) (node (lf 9224480056519836713138) (lf 135249997512726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309060) (lf 14362894422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 954868679756480552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1130500274633703462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783983) (lf 107764488110136) (lf 17114783983) (lf 17114783983))) (node (node (lf 4362330129) (lf 7822239221555506102288) (lf 4362330129) (lf 4362330129)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 13288824902) (lf 778327) (lf 778327)) (lf 3178809))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 8264916049926136627228) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023044231) (lf 130852286586990) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059530792) (lf 8707908112678497615880) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1140973577) (lf 105557613084702) (lf 1140973577) (lf 1140973577)) (node (lf 105564995960976) (lf 918839882200645662) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449665551) (lf 1130512368053829652) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 8707691955289546227748) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 8264825971336519286800) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 14362001448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1098969578946330662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 9371864802941729341456) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 7527136373262611120182) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 1130537660848177232) (lf 876647) (lf 876647)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 864774695634059288) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 9371864829330008408128) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 900827137522073616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060967) (lf 9298113862040845713436) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 16845438984) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497500845) (lf 90169885884436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 1597480) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1135030259721961502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 16845553686) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023609) (lf 7674674288259443916838) (lf 2023609) (lf 2023609))) (node (node (lf 828746454143238280) (lf 783705503087001616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 9371810775139363586092) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 882806692436803640) (lf 2056403) (lf 2056403)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 7379562404179991855128) (lf 57727649128487) (lf 57727649128487)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758505093) (lf 819744752580083736) (lf 13758505093) (lf 13758505093)) (node (lf 7010555477762724118670) (lf 810742494416699422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 1130500273023090702) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 90170020102166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 12886237248) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 900815587817930792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879364) (lf 11007123492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 8707691961886615994416) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 9371720687753653223440) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1130517868833275972) (lf 15101305037) (lf 15101305037)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 864776894657314844) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 101164197019656) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 1008895937198424092) (lf 2080514063) (lf 2080514063)) (node (lf 35737416572945) (lf 1008905279020367902) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432133) (lf 1130537656418992142) (lf 14027432133) (lf 14027432133)) (node (lf 13724936101522781798484) (lf 91270471270436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 1144019866924613672) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1130511269750145062) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114833121) (lf 114361557975096) (lf 17114833121) (lf 17114833121))) (node (node (lf 4362313753) (lf 7527136352371890192400) (lf 4362313753) (lf 4362313753)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 1130533262130511942) (lf 778271) (lf 778271)) (lf 3391803))) (node (node (node (lf 1122313) (lf 734172510832263184) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786292772) (lf 7379508363183486566428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8486466154191170060422) (lf 738675560167014408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 6494001589552452780046) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957263) (lf 116553870237726) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 12885426206) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879004368910) (lf 1130533258775068692) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826975162455) (lf 127554355527716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963870386017198214) (lf 7084252365015470014480) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813337) (lf 17046683688) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 828759098861748272) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 9298023808193998979228) (lf 9298023804341949300790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 15838576667) (lf 1925349) (lf 1925349)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1008889885857398808) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575921) (lf 9298113881832055013440) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 8559928836122088685576) (lf 7852564549) (lf 7852564549))) (node (node (lf 9814001136677396004875) (lf 1008913528579162128) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 96766955749396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1144052852273938462) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 16443580601) (lf 107763280150566) (lf 16443580601) (lf 16443580601))) (node (node (lf 101165338640520) (lf 900799095143464976) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992472) (lf 112161729380396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 12349300792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 9298023787849274884120) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728707) (lf 9372081006510169096264) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567))) (node (node (lf 11611119749) (lf 1008895936929988632) (lf 11611119749) (lf 11611119749)) (node (lf 8781505959783715618958) (lf 1144008871808172062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921925) (lf 1130511268139532302) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144045712696983726) (lf 8707655918795945803798) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508531) (lf 900818886352863272) (lf 65424767508531) (lf 65424767508531)) (node (lf 117112149942421) (lf 1130533259848810532) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852565098911132447113276) (lf 108863462883376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572064459407374) (lf 95667175669776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 1130531062973005892) (lf 14832803997) (lf 14832803997)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 963856087935860764) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 13087506460) (lf 96216999387271) (lf 96216999387271)) (node (lf 11215908654132547092496) (lf 864791188308672542) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132676) (lf 738675560972320788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 6789194542823244169252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84022336846697872777953286) (lf 17046683715) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 13422362664) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1130517866820010022) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072801) (lf 130854232637496) (lf 2072801) (lf 2072801))) (node (node (lf 6510092317) (lf 9298023783451228373008) (lf 6510092317) (lf 6510092317)) (node (lf 8389107757) (lf 109963242962996) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1130538759688732742) (lf 17114587351) (lf 17114587351)) (lf 3408193))) (node (node (node (lf 79791760605869319544422404) (lf 107212047630352) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 100066027552796) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 792718755695558664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 5436219409) (lf 286750) (lf 5436219409) (lf 5436219409)) (node (lf 16308953267) (lf 954875276826345502) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 738675561106538518) (lf 5436448785) (lf 5436448785)) (node (lf 16577880247) (lf 135250937036836) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 79167521800208) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 7084360466799689891884) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 891809493645049904) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 134153707094086) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 138548129792016) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 112162400469046) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 123158187999296) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 8707538817509052563464) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537279627) (lf 1144003925214478352) (lf 10537279627) (lf 10537279627)) (node (lf 97318524510375) (lf 100059182333982) (lf 97318524510375) (lf 97318524510375)) (node (lf 936859236700815496) (lf 1130484879860072462) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 8707691946493453205524) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 864785690750451752) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 1024123) (lf 129753513033766) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 1134986279256391696) (lf 253979) (lf 253979)) (node (lf 516123) (lf 123156845821996) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1130533261190987832) (lf 8389402717) (lf 8389402717)) (lf 3309861))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 57728185999397) (lf 117657945423896) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 117661435084876) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 6789194527430081380360) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479498884) (lf 89620666892316) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 35737416622125) (lf 918829986595848222) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124497688531386436) (lf 1130517865209397262) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443662515) (lf 114359276273686) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822122132367603810436) (lf 13691805772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 963870381587218472) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 1130537657895387172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902529118) (lf 127555160834096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509813789) (lf 98965710602256) (lf 6509813789) (lf 6509813789)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1098986071620747332) (lf 6510338135) (lf 6510338135)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1144000075715035164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839069255) (lf 96767426125872) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 129751499767816) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667176464522) (lf 94562496643102) (lf 95667176464522) (lf 95667176464522)) (node (lf 106114751766673) (lf 12214255646) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436399631) (lf 792718756500865044) (lf 5436399631) (lf 5436399631)) (node (lf 16443547829) (lf 9002803831672416895012) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 684626310882066448) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 13690830888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654889996480) (lf 108864805060676) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 6510092305) (lf 109960827043856) (lf 6510092305) (lf 6510092305)) (node (lf 12953559197) (lf 123157382692916) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 1130531063778312272) (lf 15101321425) (lf 15101321425)) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 878297594512916496) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304007577765) (lf 7896071240443822080028) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 882790748243132424) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 114358739402766) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 97316511015049) (lf 138546787147806) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412501) (lf 1135019264605519902) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 1130500273559961622) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 6789194543922755797030) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 864770297587548176) (lf 1677893641) (lf 1677893641)) (node (lf 11511056563710617616424) (lf 8264961094718503436332) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810635) (lf 11812429872) (lf 1810635) (lf 1810635)) (node (lf 3522827) (lf 129756331606096) (lf 3522827) (lf 3522827))) (node (node (lf 99517413499013) (lf 702645107438092312) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891)) (lf 3244369))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 85772107743256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 7896125303430559924288) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 864770297789153296) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189349415) (lf 112160655638556) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 9127026696) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 82473304375316) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14027202705) (lf 327715) (lf 14027202705) (lf 14027202705)) (node (lf 93089501971846011145191444) (lf 1135024762163740702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 1130512368188047382) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577896681) (lf 9002803832771928522790) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094462613) (lf 9663922192) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 8265006130714777223212) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1071953478740197424) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 130857453863016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 9372081002112122585152) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758734475) (lf 107212584501272) (lf 13758734475) (lf 13758734475)) (node (lf 131403519221903) (lf 327710) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 747682759824424974) (lf 630859) (lf 630859)) (node (lf 140203773485231) (lf 9003074038853966594068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 1008911880586788928) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 1144008871808172072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 882795697320525860) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089211) (lf 7674674293757002055728) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 7084324422609508073488) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 98967723868206) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 891820488761327684) (lf 8389369933) (lf 8389369933)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 774704900767727644) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 9002803816279254106120) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453732484) (lf 864780749122306076) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737416605737) (lf 900818886352863262) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980293) (lf 1130533258372415502) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 8707908120375079010326) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1008911876090232872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 17114718399) (lf 8707746009480191049784) (lf 17114718399) (lf 17114718399))) (node (node (lf 6509813777) (lf 100065222246416) (lf 6509813777) (lf 6509813777)) (node (lf 4362575917) (lf 100067638165556) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 16845946950) (lf 8523604055) (lf 8523604055)) (lf 3211577))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 1130481580922486792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621353596925313064) (lf 9003056017858387312648) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 26939175854089) (lf 107215269134366) (lf 26939175854089) (lf 26939175854089)) (node (lf 105564995944592) (lf 954868679756480542) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322920488879407054918) (lf 936833944576983060) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826975260759) (lf 107763145932836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963853893275631750) (lf 83572547584016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 15033172008) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1130537658029604902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 8265096187314162008080) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 900803493189894168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 7896161332227578953792) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 6124958618387998687240) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 918813493921603600) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 1044920334828765192) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127393965) (lf 8707601874500905631764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 900814488306475052) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 1144037459110920222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912656949392) (lf 1044920335768289302) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798329) (lf 101166210285606) (lf 16577798329) (lf 16577798329))) (node (node (lf 84122707067016) (lf 810727101253877776) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526453) (lf 109962706092076) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 891813891691561016) (lf 1728667) (lf 1728667)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 7527136356769936703512) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 11611119761) (lf 864780748853870616) (lf 11611119761) (lf 11611119761)) (node (lf 8781505959783715651750) (lf 864785690750451742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 828747553117241358) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 8560027923010472411158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 11677319208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544200348022960848916) (lf 16845668388) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347516) (lf 8781478938181588418608) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832345237) (lf 6715398548333900709904) (lf 14832345237) (lf 14832345237)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 13153894427) (lf 16980386013) (lf 16980386013)) (lf 3440941))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 7181017131) (lf 900805692213149724) (lf 7181017131) (lf 7181017131)) (node (lf 117111747289221) (lf 138552827412566) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 3154255887) (lf 3154255887)) (node (lf 91880723694654925561987088) (lf 12080021534) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15906513101) (lf 1107970730014720014) (lf 15906513101) (lf 15906513101)) (node (lf 13724904574675183108148) (lf 8560036937906308562980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 918844280247222312) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 891803996086911014) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089185) (lf 8560226100085774745656) (lf 2089185) (lf 2089185))) (node (node (lf 6509797401) (lf 7822284257551779889168) (lf 6509797401) (lf 6509797401)) (node (lf 4094074909) (lf 8265006135112823734324) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1071965573368102982) (lf 8523603999) (lf 8523603999)) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 878287698908119056) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865974057410602) (lf 8264952078723155656732) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1035945575395639430) (lf 1130493675550572552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8560036925811680657422) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 117660831105054) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170899) (lf 1135012667535654942) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1071941933398343700) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 129753378816036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 7379400270195359711248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 1144052852273938472) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 1130504673351368752) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885)) (lf 3440973)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 10200793112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362543153) (lf 9371900858127027437632) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171595) (lf 10939924496) (lf 1171595) (lf 1171595)) (node (lf 91277957880799342247591950) (lf 94560953106462) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 8560081965106489327636) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 783720896249823272) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130537656955863062) (lf 5839167571) (lf 5839167571)) (node (lf 1908921) (lf 108862791794726) (lf 1908921) (lf 1908921))) (node (node (lf 101165338624136) (lf 954842291477217296) (lf 101165338624136) (lf 101165338624136)) (node (lf 499755) (lf 8265096202707324796972) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 16845832248) (lf 1810525) (lf 1810525)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 109961363914776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758603397) (lf 10939990040) (lf 13758603397) (lf 13758603397)) (node (lf 8781505959233624260750) (lf 819750793317302302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 891797947900542990) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 954875276826345539) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 1008905279020367912) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1071946881670430756) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549869) (lf 8781541988576371720240) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080612377) (lf 6715425569931664982032) (lf 2080612377) (lf 2080612377)) (node (lf 1466523) (lf 9298023799943902789678) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1130533261996294212) (lf 14832738461) (lf 14832738461)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 1008892084880654364) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959))) (node (node (lf 783705509597364358) (lf 10939072542) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783085) (lf 918834384642424862) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436432455) (lf 1130493676355878932) (lf 5436432455) (lf 5436432455)) (node (lf 16980549861) (lf 96768029491236) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615582834835) (lf 17047249022) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 1135017065582231592) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 11141341222) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072769) (lf 135252279214136) (lf 2072769) (lf 2072769))) (node (node (lf 4362280977) (lf 9371810759746200797200) (lf 4362280977) (lf 4362280977)) (node (lf 8389107741) (lf 112162266251316) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 13959913552) (lf 1843297) (lf 1843297)) (lf 3506497))) (node (node (node (lf 79791760605869320014209030) (lf 89619861667856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611234469) (lf 7379562406379015110684) (lf 11611234469) (lf 11611234469)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 8781442890692871716878) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956873) (lf 1335326) (lf 9731956873) (lf 9731956873)) (node (lf 16308920467) (lf 963882476215304222) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 1130493676490096662) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 8707908128071660404772) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910025) (lf 774698303697960976) (lf 1677910025) (lf 1677910025)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 1130512369932877872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293449) (lf 135253218738246) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608610) (lf 139647641436176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 116560447045686) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 16375832692) (lf 1990887) (lf 1990887)) (lf 3408207)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 10200875032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 9298167925027583557696) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021451) (lf 734172511369134104) (lf 11611021451) (lf 11611021451)) (node (lf 105015240155303) (lf 105557411561502) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 698140415144149006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735147) (lf 108861583835156) (lf 8523735147) (lf 8523735147))) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 900814488306286632) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 792723704772952100) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 135251071254566) (lf 1040507) (lf 1040507))) (node (node (lf 221203) (lf 1143993478645350416) (lf 221203) (lf 221203)) (node (lf 417835) (lf 9298167914032467279916) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1071957876786708536) (lf 6510321693) (lf 6510321693)) (lf 3326245))) (node (node (node (lf 1613957) (lf 3195253) (lf 1613957) (lf 1613957)) (node (lf 57727112224777) (lf 123155503644696) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 123158993305676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 7231916385199915925512) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095555354756) (lf 107212852936732) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 26941189365777) (lf 1008901980485435422) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124504285802504266) (lf 10403037198) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577880275) (lf 127553416003606) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 1135019264605519939) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 1008906378532012072) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1107975678689460260) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902398014) (lf 135251742343216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080579601) (lf 9297969740255699828752) (lf 2080579601) (lf 2080579601)) (node (lf 2056347) (lf 117659421818926) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 1107993270875504708) (lf 794719) (lf 794719)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 783712100156768284) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 107762542403652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760168) (lf 130851011411976) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95667176464518) (lf 95668450738206) (lf 95667176464518) (lf 95667176464518)) (node (lf 105564995961004) (lf 1135007169977434142) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747471) (lf 1130500273425743892) (lf 7449747471) (lf 7449747471)) (node (lf 16443416757) (lf 9076590807967389319204) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 7084234350616960499728) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1144026463994478632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1130533259983028262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 10625612833327407104016) (lf 9298059812248247402512) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 16980123837) (lf 138550545711156) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1130533262801600592) (lf 15101305041) (lf 15101305041)) (lf 3195205))) (node (node (node (lf 110511187370119) (lf 810737552788455440) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250925) (lf 8265006121918684200988) (lf 15906250925) (lf 15906250925)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564993069) (lf 8707800029585975410702) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114908697059465) (lf 109962102112296) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 1144026463994478622) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 828747553654112278) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 7231916401692590342182) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 900799095143383056) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 100067101294636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 16845766704) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 130855843250256) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 6346382606463792283672) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p28754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ec2a250c78e02159222bc42f08ad211e1da82ac85a7083c16987a1908e1e82862c3a70559430e19b8210a17710bc01f90baa0b7079482d50c18cde1a1285fc5f90bf6008a853c28501b51fa6214833f213642ac85387e8a17b10c430d803f091242ee269845489a3134426385948aab15542ca50b982be06521abc6f10c090d4e1a98357078142de244866c904b212441285e8843b07a410e446f8e0211ba85ac09701f2036a82dc64120b501e6338869480ef01dc0008078a1670d3410e50b1884e00ac22150af8ce21aba803c187200d412612c83c08fbf41243ef50ad835a050a855c1e50c860842854c64b0a6d20ce145820e8adb00ec2b647a990661ea2853c8170f4d42963f490a1a1421972851c58509a9428640b8830a06f0a3410745678862122c81b45658aca160c2b3509f80d63faa84ec5190ac5208e217882290770cfc41d48338fa220cc32f509b8c7e153c22f5099a106013c41880750eef205c3bb43638ca6017c236436186c20eb41b15097806603dc83a502583c6409241dc1e5107542560f28339046208448208664a12700340048164a12300240b3483b8c6e014c10844678862119a3bfc83b0efd0cc6032846a865b0cc41d2832ca11f16ac846c5d10bc13f660358fd896f304bc2da854082db0f2c1e283c716f105a60b6801502d1422e0f3803d04014226086813a8d3716ac2f046978d3617b434b50878e3a169c261868104de421642987b1907a1ec2841c6350cc50a661258298a10314d42ca507f88160d6a83ec10d02cd3e5614c871f1f2941ee3e88832a0f31d5c3495077821a050283ac097018140c617583a12062212a839d071147e071c50b5071837e0764585506fa0de28cc0df8aeca0df075c0e28a16a0db025c06d506b885e16ac2d68458a03f407c8354345868a217c3e1c8450f8541ae8358a0503722852835c1bf0396295a834d06920d607740e38a0ca0d741a450a81c5146141a60df81d903ae2baa833c3590e3105160a281dd03b2074c5005065812e02fa831c1a7034602fa41fc849107d418604b80d8a0bf1d14355505d92b625640de8964a0b70ce41085059880e109282bc0170c094156214805708bd210641d8840a0a70bb41e0505183d21944302504f83ca05dc19f8071042241363588770a09701cc3cbc797209321243b95047905a1ee642187b8a08b1984821c20f20831ac44144847908e1ed281fc0150036036281ec48508f2320281dc52d20732144401c845100540de01c8456a06b274c4b981bb130d1afe30287290d7e1652816d035204340b48105035a056259a819ca9113de06e4585503190b61f2a817c3f30831110621384408fcf211c3f34a7786722cea527cc0115e6070451b41f983c607e2501ca77149e0704501502d83a2072c519472f8e3a1cba815c9d3039a25ca814c2ad0d5d1aee39486baa04f109c306847f08811aee35d8594a04b0bfc307802d03f51f161bf87a1108e1f122b6c10d0279031e253859b0975030e061800b018d130e1ea86810e6512f625e856d0985408e2cc85daa043281c0df8a58a03f07640e981c713f505160a28a0503a228c20a2c1cb03ae29fa09fc13f001a0512049c1e7006e18ac18e82068123024c00480908ec7010c2294761800e1d8c3b046778cee12c280ec09b098a030280bc069202d406e42c8818a0330b5c7e1501788621574329846e8e93103c3a450158c3e1142809c6210cd9404630781f88a6f07a41a5821c8a6714cc29b8594a01f192c10e500d8c621992805c6df0e314026176835c8f8f3fdc3e35007821a05aa3a4c7270e911f2641d87c8a00b10bc0f380450045400e28c8594a0033ff43314fff999633242ca4ffd9fee20aa7fdc62d008a11527fcc8170fc53fde42487969feb12343cfc6491fe11d9e3b3879e9fe70a7c14e83c088d310c42344ff1886211aa7f5c4311fd51af67e98caa862b0c5431586bd0dc53fbe1d382b29f33006c0b7478b8ed61e2a3fccf990ff13fb633886aa9fd7195c2354fe98caa08727f3c5050bc13f961f381b0826f04dc09380229fc7048c0998022836316d40d84fe18b6614fa7efc43108dd3f76218865708dd087e0f48657043d1fd642d87f4906f210c41b4fdb90921f7a7ecc6570439201642d88048ed71dac3fc47ad909e1eb2404c82110111da63b488069faf1f8c40b879c9fab1f7c424882a9fa7069c06c4fd18ce21a4a7e7c7bf108a21427e6c64d0d553f2e12882ae9f9317dc2fe86aa9f8f17ac2f686aa9f8b21644254fc387b610927e0c38d0f093efe1b28fbd876a0ada7ddc1eb03da0f027dcc7a1108e1f727dbc2cd13b93e7638e8f9c9f6b018406c4f9f87e23e7a3c1c84f0f053ece7d3841897230f2c1e38b909f631f543dec84f0f793ebe28b85309f5b145c2a94fab85da3ea612883e107813e9e42687d49f4b0f8c0968f8c9f4726cc0e28aba9f4327740e28af29f3f0bac1a24f9d8b521cc27cdc135032d208e31484568d671e54358c8470f41037e35885f50d65037606e801301bd1f6643284190edf1dbc3ec475f8ebe208c2f44f959f2a1d027ccc83d10c13e5e0ad81949f2b21843d9c83d0f653e4e08680229f2314642a0484d909e21323c4c85b0f113e3e431878d90421e3242cc85b10b11e161ec84248edb1db43c241b1834604bc0d84f8d834606c27c5c4ab09a9) (q (ReplayFast.packedGroup 6 0x41ec03951a3852a44aa8d0c487103d467e306919aa33b187c249881e9047010c411481f807e207a8cdc4430882168428b84bf0fe2202a81bc63d206d466631091978636081a8c7c301231d4656034879ea32712cc8c8c6190881461e3249186a31f185c0fd518d895619e28c5c2ed06bd1f1e3e3837ea31301cc826820ea30f123419851858c9219b28b3c06722cd460e32b821aa30311e4330517f805e0bfc0fd480d900620328bec62b040d45c6018847522e207ea823c2d1208e19928bdc5790ac545e62f58ff0a2ef056408a517580b6062404751738c4208128b8cff71056420a8b7c53f22db160c2f0516b80b60232169c051051618dc16951699f8a1d02800d001101d459e3258621043a086c1038fab040945963168206a2c700e424a808ca2c318b4102515f84f608128aec05b031202228adc0370401456681291579fee20ac32f515580ba0222866c05f21992cf61b38361066e2cf28a9c0590111454609683e3229f16dc7c6514d8c1e198a895c6370466083a853c6b1214e42ac00d912aa14f190c02b86b1214e083a518c2a914613bd677a8eaca29720ac7ed84f5204d45261c384248ceb19d412e51478efa206a8a2c2ed064d450e12c86048a7714ec22c51418bea1a4212ec09904b944fe25a87cea27b19148574667845a199a89bc5b72239443625b90269cd74434735440d881a0f02886d137221944ee21182e6a14b182485251398c12197289bd1371cd5430e02990c2a26f017c77584df1fbe193c778513590561972899c64f1fbd44c62d5853e8ccf199c875512f8b5a1352896c8310cc9199e3588666a2570ccc0b551298c16198a893c61508852a860a5845e943b28745a9814915414496145820ea24700e4890c61f08a9447e02e808ea23b0f747c64ef58a9e3bd288dc4fb15f544661798114a09f413c7718ecb045a3b5288bc5850bc1445602e9044a227115422986290a81199e41486658cce178c332509ba1363b82886d10d1dd54446414865ca21f0174046510d89ba3ba2411c53b1045442e02f8468a213017c80851079a5234ac2ca4fbf88163efa87fc61b0cd943de86a860d005e20ac7ed8442a1d701441458637041d4356306866088db193c23650cf8c4a1152850c6450cda1d3c7e3509b9dda090c76b50999f8e212284ac09d0045421e77484791dd9413e8278ed904523b3a827c23104863b22822c2a31463194410d4a158c12197a502ca31142a06ec50250438cae11b2808c64908d93e7e025904e90b718dc84a484f88fa4262422c6372089210e31b9042907b18dc85048338c6e43aa413c04d21a920861ea9086903f10bc87f481780b243da40ac04910651fa602b87e8902710a484d481180ae433a407c1e32021130e38e84c2818f13cc06347358e3a1cd20fbc1e303ed07ee0f181fa8357066c0d5443f884e10fa3edc3691f3d06d60ce81b488bf10a422f420f83ca083a3a1c71f0e851cfe38f873e8e7b1c7c39e47318e3a1cc2399c71d0e651d0638f8740812b1f6c04a478f8fb61e3a3c3c7db0f0d1f3641087cc8ecb20843b247f39042207a3e8c8210fe51de63e88778800f205c00347f1907a1fc23dfc8450f7d1df6427877c8ef7213c3bd47ed909e1fb23e7c85b0f9d1f0642d87c08ffb210c3fe479390861e4a2f4c8270bd115de40a8576901b203c2bb480b902215da3e7c80b0aed1f3640985768efb20342bb43a18f9e0e823bdc7cd074102563be80948ecb1dec04a40078eca001a882c5fd0d25440e3278466a157015c855436388620d8a198c431066119de2198676a04b08f48124763885e1d8a80cc4072031405621790148a6f019c29b51018c96404a08ac1a502291b1639486c484bb07ac12e421b83d2086a10cc1e9043112c621984b08413079c104420783ce081a101c1e7040508160f38204842f07a410b4453885e114a22cc42f08b119e6395867888db10c423642f983da0be2291c4350a4508060f382008e731c9439c4f9d87ae3e7222ac42f08a9114621784509fd3019c7f4455d8ca61572854c0672151087e035821e9ff710bc7fd50ff899a115287ec3b5075e0d72108c63703ca41041084317862e0f0287dc05d03d20a8410d50f98e021c6287bc0fd011143d63298ff088df10c42375045845a4112879c64f1fe142ee31290ba9f57102c7d550f18ca21aaa877c05d2165430e11890c2a08708b40f2900d051a410a850c22d0cc941160f2828d20891f8e85087e2a1db17543a448078aee201c2a950eb8462416c820d0410cc543a604490e78016036a7f4c1e906b23fa21a6c1e9069a195410c50b383d242ca400c84f100143960348fdca1c709fc173508180d63f7229cc5392101110e2138442a1c3079410850c383ca18dc8614fd983d23f6281bc1e5206d201e4038845101d3f661a58fd8906718dc41950df80ca3f7a86ec60d0c621982859c6552165417e338905ea1b719cc2ca507b8ef241ec33050d38316434a2acd04d00e115562ac8554a1b319242388ff08abb10c4034855d08d9435e2d9854088d710c402f846a909319143364835909220d286ac22f06721f1482d47a18f420b42169c1e505a5434e01a808e8f97216c3e583a0906707941158832a1a3186c03c50cf866e42aa866c4310c92124423550cb83d23f62864c70106c1403e0c2808e8a8b07a480745438a86) (ReplayFast.packedGroup 6 0x8263158208861b16e461a42b5873e0c32158c2b5075e0ac2615c59b23d2130a3d5c33515e630ac3d5520785763e86125826e985706ec60047ab866a1eac600488d894e22325c8c5170f9d1eae54187ab0e9e30ca445c12f0a7d1eae4458af30f563e84615875501621a5c5c892290b9e1c7c1fa819d171e30a461884a70d02169c399884b0f1221643e7873f243a15362a68f7d09be06d2615cb8f0a12489c09791ef18561d5434b9206a4531d5461685b123de42342848697244e04bc5c78c2b240f30c4903841718521a047a952078b462f544ef885110ae1efc3b7920716a9489e0828196a44b22344ef51f582ba06523d5c3910f5547be2d88fa4986b04b451b47ab8eaa1eaa51bc3eb1f191eae19a8af311161eac60081c506ce277451b8b8f18621a040588c28946f05b41fa8b8f17aa2d5416381f108321f543d682728f572654600433591162bcc51b875b244a0f741c9819d03621eac2128a6d0ea21d5c1f7840717e22e3c6178b55185630c46198c351776071c2e1859907aa092c15d89dd016230a434b84c30d02212c79688590f960cd439f47ab971e489c8f78f8d0b72067491483ff0f560f5461847aba452092c5aa8f8d0b6e16e415c839324562f544ee8c31185202a438e86810f560ba48fa83270dba0812915d22904960ae40d881f104d21ec44298c2b186230a4365920ca44f04b461781c716aa2f5491483cd0496489a914c9dd05b62eea913c2b9036207c413487b110a630ac2cc875713be30c2912cc2f037a2a0a911c6550431208612582bf104148860968196a43f147c08a52158b9e100c3779214a2934524428521d8806173c3a0521b880e0b6c21252118c4e08128e6c40724211e1e1e991cd0d961e1c42b920ca433034473b5217a10a1cca90ac1530e863e3c0da4a3795e61d6c61781c3146d1ebe1e682eb06d607c418387af04e530d638f871d1869484e31586270e71484616d8fc0a41b1a042d38734a417169c261520987d606c23d7c7bf0f5d09861cf82610611481e1e3837503e21b2c20c8399061147f63868564a3e31b2c8f051e7894e12fa8a4c8030a6141fe109907e9f6f0fdc39f4fa386ea40ba536c4052291280e27985da93bf0f4436587309117222c57949db9012154a445d1f1111630024ecc4a70f9d270e28485ad0bc126ee055809f004526560dd8a8292df1f3c40184b5896a14b2445c1c50376222c8f3896e92c3189422b488d8f9a2152445c1c503760f9c50780af0b6225847c689bb025a3edc44589c305d60da4905920c911706ec0e28a03141e02bc4b089bb07ce16c47c6812d1fca276c7db80bb111622348fe811707ea29b4174896102b627642d083c5032a01744ca907f06ea3e8c160875513be48167d9873094db3edc53689949f6f481c9064a6d86ea0f1418587bd0faa3edc20c4a0f839230ba501d205039230bc90291f1141e280c0578960941f48140e281bb141e482417589bb072229b24ddc3e7015e16c47c6812d137548261c89208a41f10647d38732a41348140e281bb2412479c906c75513bd48261b3920923ce482e4b789bb07ce02ec7f285b11f1a27644ed81170b424782904d1e7240f25bc4dd8fe50d96276a902d1f11801480e25384b8a40304d42a051ff8b6247f67c6803b0146047c01151e187a247843984be38c521152539c5b11f1928b603182b2941f47c45078a2d14e625840e2838b138528b65f18a2c94e747c40578a0314e62f8a8fdc5d30bc147e628d8114a3ef08947824a73815e06ec1c58a7297c70e2c5f151e58b9a47928fac12d065547ce28c8560a3e31d6c8f789dd185e06f48f351ef838e30ba8f6c135065547ae03180228bfb17bc2fe51e990aa1fcc2ed4a0f836e283c8f3c0af1505479606881b4941f06fc4ee478b8f1613aa4bfc405071210924b0c97f038a07044b0497f941e075c4bf4a03940647940e681bb141d479651681b715c509ae842826a8ff7194c23347f781a2173438f86a509d61fdc3fd876b0efa1e3c43081b50a9a1d0a8efc5cb094e477a8f1c6a50e8147867e7830aa3bf1d043fc84ea865f0cbc8eec3b50505476e1d78282a3b310dc08b853ea3af04e47c651d58d022a4a8e9c7cd10c5474620382b2a39f1bbc39f51cd879a168408e81aa9013202443151cb8ca611aa3e8c7d110a93afe74081b31d7d47262588594a38f214c3f884be8f0b010c86745fd8bfa1a421c0c40507021e128e2c0410401470e3108202a3830344597510980d211a27c9c18520f91f1e01b82048ecb124488445d9a31e0c043e344a9830245fc3cb8076835f00ec0a181a3035e165220ac0f100e50e860308f9283c3190c107410f821e0be204ac4a9012a1d943fd8577074213ac2ec841503c1453631b914ca37f01cc3bb8831210546f603290f2a24f14ac893481190220cdc3e24a3180c628c2149c6370cc50a4630780290c6e01243b987711fee1ac440781fb102a44ac87082eb079a0a4414987ab8f961eac13751bb807a08128dcc62b040546de2428664a16f187c85b51a58c5a46928ccc041233142b601d90ac864b01043158325040d46d62798a3ea36700fc22951b180e61ddc41890d48ab7156c7ef51af8c5a011422c51ad880a3f0233bc09b0ced44b63bb912ca35718d423e802920f7183c83d51a9805601d28d3c31d040d46960228456a0f7))) (q (q (ReplayFast.packedGroup 6 0x343e6c0853719ea33ec11c8d0ea4670a049194fdda30a34b47ee881700b2017402f805b193e33e46828227245f343c38a905d89ca344a7eec81720ba3f7491792a506964942952c5890b1e343c11392bd19f148be0d285890b1e0594687822719f242cc86585689fbb06940b38d0f044e33e488a8d131fba34149528217054248ba952c1e9252e340488a8d131a0a11d419a92a521f648ba952cd051a26069c85f82150106035c917c4e5193d41760d2870f20ba059c6855185806e469a82ec5890b1e124482e855e892316242c784910abd417630d9184902f00cc40b4a4f8346407c82e48b1a5c6355a40bd2e5245e205c21181a7034a160445880230b12293a458c5890b0217844585261834a069c9524a4f8bc2293a908c1a5034e17fc3008022902f4984917881725ca017c02e92e907760ec46ed8715056e09fc1704ddba56e376c96484dd2422353a964ccc3044e329a95bc5890b2616042c78eeb252a441a930c05f00ba48bc40b92e925ca164c2c485810b1e01f438b92611dd6441c69892a188f20cd2930cddb066a4b24950822708f2353a928cde9044e355a6edcd53044e376a917d2e925ca48bc97492e5028e16242c7808f011203dc9288d81092215846ab8e6b044235f2928c147034a16242c781a703d242cc01184310ad239ac92882390e2e4ada917c1470b12163c02c805d00be360438a870f0ad239ac91782211aa64b04653522f9af24b046554d81a45e36049308d42a5d3189c1408204a5734ae465552e78c9a1aba972c1050122022424c805d1aae4b8c8d38de9045a35f2971cd2d044e37a2908cdc9044e34a28d3c27d24213e7e31591a68c8319047cf52e1807e133483152df820a4b76019808ca5b706940d381e900d6008a96cc6190062412e82581f8a5af0a9c06e51b1854246c296ac31b0a814b4e11284850c6e41ea91ac06524694ad630482330cc146c60d3806301c131f663e91b11b55471e0d192b5238d4b464c281b712e14b3e6bc8de1206e354a966c5a907ae1cca965d25900be4a9a964ccc308f232da963d2c125754b160d281a7066a020c0438023149f068c44fca4f118e227c0ed88cc949f293c961c8af036e238a527c1cd149d460e0359182a583137c95fc4dd1b9d49160359244a57b42cc2b152bb8b2616242c0858f19763ffc26d8cb6a573330c1168ca6a56f330c9508ddaa56b4ad44b481c912e14ad60ea81bb1309471e0d191c6a5674acc6a182451ab54ace11582331b014ac61208d468e2b005c00c86450e291e8614687a1206d4abe1ad8229066e2ca2956c64f215d4aae338865107620edc30d928d20a21bd41af4889834621bc43a81bb1111471e8e389d0a5530cd4953cdb11bd211d46e252a58be217cc01152a39a6e139465152598c4a00e424a9258a54313746e4528fa51e369a919c03724654a7e32590fea53b021c336529b8716057c380835e91634a6c94e81cd11614a7694d88e7125306f4494529b834622fc46781c9119122a60d188a8a533346c1458ca2a52f06940d3842f0072008a94ac4dd194522a645488c1036e235a940c3bb07624a02949c4dd196549366d3804f09b613746dc8cb30ce2191435782a9249a352a948c22918f148ee2c983bb0b120ec42c0858f034e0abc91d528f89b636e2946c1e90e294a2e6d884811bad1c5630d83b70b1e19c430287150e1e1b12944cd530902352a2acc04d0ab240da943cde1090236e285bc649216d4a166b08d4f250713946535281855e48d293fc2bd135549f65da8ac124f706ec53552798566086a93bc3a9076e192c8e19233043a1b640209275870a0caa939c74b0d5549c632286aaa4df3224936cdb108ee3712641c4831b6131f663e8483090a36aa63ecc8308fe31f2935c4e5196549a66f990dd1b61499e0248cbea4cb369c69391ab809e46aa931c04f08bd22c60d188a1114e06ec4585261844e347a92fc62524b14976306860f1ae2011468f525b8c66198a92cc4cb08a9140e0de8502a4af23c40dd8926a17f06940d390be8de31bc438886c4a4ab13946555251a4a235d2929cd7509b635e2928cd7909ba32aa598c339166101c6025817500e1493e41584710cc949361158643231146fe0278609048a11f48df524b9b8a11ec6eb52498fbe01ca923c1a705520382922cfd92166490e2b18fdca4830d2c849523f834a05c40c081751a4633d41a5816485ab1ee420b82d4a47b013481b523b81c23ffa91cd239051e0a2c6b052398b2616242c0858f194e48de1468ffea46b069c0705233834a069c919502987760ec48145189834e03847e9828501c64622826d04d00e548ce10281e70be2008a918d231044208dc63852319a3608ac636522fa45e08e41168d1aa45f34c41108d5a9f5f07747d7522d8c4a188c29e522b83d607a41565229807628da913c1d503b62562906c5190a7d1b862cd91e68dab1b543708604872f092c06783968b17129424e86491fbd0e5e15f84010d4a3e52139c58b0b0a158a136c273072e09b28e3cfaf207325b40de897c9f5f074c0e38a4c949f228c0e488b48e6b168c365873520723eba3d5c67309610cd619a87ab149d283e2d391c724191eae19a8af30f56283a51bc5b9146d283e5078c009f4304b41964c35878e0af47d0488d9c523bdc1198ed089872234261430f9f9e0c3a1cfc0650ad1) (ReplayFast.packedGroup 6 0x133c2698daa991f07a410c8def034a068c0d38025005600a463c8a4f09ca31b40318023085e499414080c5099e136c6d54a4f8b26068c2c485810b1e069c8838a4f1b4d31e60d181a71b72293c69b4c6d8346069c6598a4f19452b6e0128ada92f703ec7e9492987760ec415789291aea361c272897b19552b6e01580291ae2347c527c4d3145b0a04062497ba4a603ec06e49299252013410c819912f631945168009004a00f40398d37052248ea516c97b18ca013410c8def0332068c0d38a2d099e382c06280fb0502332469b8029052201ca516c97b1b9e01b410c8def0346069c8d58d3705020314509c33509a6127a4bdc04d043237bc0d181a7206e21143d087a70c1a097c3bb8073004a031426784d3251e36aa494c2191bde068c0d38d4f1ac246ac68d8281007a031426784db1aa51d163a28925876e163c39b86c491e7097c16848ef8c1a11023a2c6710e8a1ab2473d2951dd5233e243925e912b356c6b090dd1a9511be24384cb1ff508666f78219092211ba437c86f2562350a437c22b045e35b2248c03d25d111be2488d2d046e35f21a6c3bb07620d3451690b2869f48c46a18d1f044a31d210ccdef069e124410c886f1aae0894696421988de37cc32590450546006403392ab043111be437864b2362124444a870f119e01ac23790ca919f164c2c485810b1e239a44ad29f2362164c2c485810b1e225465188cf1946123426f8eea912b1624325929f236212442c7823b112a10c403590cb091a3f7c96d856302be490465784df1b25225624891b104761c5c44a48e7912a08ec65188cf89ca441a44accaf09ca363a444c045234d0d3e6f7834f10df00f48d3481790821b3a1a7c0ed069e3222248c0ed19110d3e6f4823f1a590a861a78c6d18e2088c63c421b8542086c647434f869e08ec1178d1a869f351c1128d2285430a846ad82251a610a86119823f1a35086e638822718d903b610d833501da4a7c0f4805d252e3fac95340ed9aae03b440b82b904464a1210dc81701da461410d8d57044634b210dc8170b12160410d8431091e4b6c2f0803501060214527817f19d1086e076911500ba11c440b91850436222424882a1069d12462c485810212233a1a7c5890b02471c44a84990bc1086e1a780ed230a205c88a805d03d2124410d82a1112a12643ad886e8543069c15080d6912b225411e8cc31b9213946ff48958b2616242c0858f2546441a10dc1a3043602143ad901e84370d3c02e9261217e484410d901920f121be0d281a710de008c01a8085149e05fc9638ce690df068c43a886f037a2252444c05d03d206940d181a720422b6c0428022902f0d3c6ca449180ba0ea490d8083217e086a076c34f07760ec4248888900b20174156881700f603b467f8d6d195e351c07581b3051625e2076c889102e01ec1a783b70762124402e835b00b200241d4842524a224940d988e701da03ac7058d7891cf25f41b7897a902f222402f805d00b20d3c47988e72572205c6ed84e51ac208c46ff48179b32205c6b648e79112017c02c88f3069e239c6578d8f09ca367a473c5890922222402f858f11ce126487f86470ad20cd402c805d11de24966538229195523ce33888e707620d3c1d4842503464084444805907760174156805f092216242c786af25ce037c2f586450ad223cc19a807d238e14143a6869091e7222402e80592572239c92c805f069e23bc6cc8d8f08ea3632477c88900be01742488ddb24a211740d981791425239e1d8888900b20eec02e82ad00be00241a792e91b02239c89e92c691cf354c6c982291af122261d8834f075210942c4858100662224047808908e20414467c5e103464b14464c8c911cd22260199261217e48cc1d8834f075210940d281a71112008c0f488f31b01232e95d92c109ca3782444c3b1069e0ea4212843115b622240828087066a343c22e81a30b0223bc465908d119323240dd81c9119d232649488c89197232c0dd892491df1604473908d11dd343e1a792a51b1d2b6e0d1922e892306940d3805b006648cc2488d8103d23fa494b802308623f746878adb1c16126a7eec43100b606942c4858f0abe059a687c0872551124602d8033034a343c0b38165011e1c042484d0f80b600cc93090bf07620d3c1d4842511e7343c33648e78346239c45f81d511e5343e0d281a30b1216040d38499010e17848e38fdd1a1e008c82e88f2a54b164c2c485810b1e35d411a9233220d4a166be91851a59494667c8229044633ec8c28cf49bb7353c1148d74902f090c1168d468e2b126c046434f8b12163c1a781890e2a205c0f490b3252e158c6ed925120864aa2928c1e9034a068c0d38087010a42fc011821d070e2224917d05d11ce074445f505d837207144644fdd83463ebc8e34e0b899e418a6edc64b07160872687c1a31126342e46681b911e12b6e046833500724a9a458c0f71fa5205e38b8715246622c238ac34f00fe0cd41a7818900fe016402e805f0e2a00240c585810b1e4b2c9538ddb12c2024c2a047158b12163c2b083b1076e1c543878365102e4a146e285890b2616042c78d0b1c163ffc19f854f03662b6a685c4e5197d205e64f905d1a090d3e40b8fdd069e016402e805f00b633e467d8c9f1a0a08b4917434f9fba205c0d28033011e42fc9198d0f1a16059c0b2834f0921)) (q (ReplayFast.packedGroup 6 0x326a24fc0e300d63f4c0728caa83f715b4071843125b600f4035860d0432039c20a849f0c6220ac41890f71fee1ddc0fd80751fa6499a2b6c06b248e15b2333c0e7197515b665f80e71af9138e66e80e7193501e606b843125b600f401d86570c1a08646f7866700f24374677925b20be33c203cc21901ae10c496d803b007a183433380c31bde138c3b98fdb1fee1c8c893856d043237bc6968df7101e188c12f80788adb10dc93444e388624b6c01d803d0c1a199c03580730092499c923849fa1ba10562c985890b02163c7ff897b1bc1030e06b8219093e1054004803f007600f4271856d0186491c038860d0cca199e004882b10623f6c7fb8777088601dc67481fb8d7a48fa038cd2719c2183c6dc86310cc220ac4188ff70eee409403b80711b1a05c49208d008187002401f856d007a00ec21882191bde030c6938ce11966183c02480730ee61ddc7fb883103f6198418286330c6236f46df86671b71030e004856d007a00ec277843100da08646f781a30e42409c259810b0186097c3b387730eee3fdc418880f21ba435466a8633224e1ae23b3c07300ee01240be8c9a8e431f947ed8779105601cc03b90d50092012c0b88633193e333c1ac90928d7b046c0fd46b99a6e34fc69d86678ce21ae4311905089c7105400484e30adb038c07980e90d79138e24f821909c601cc281c04d1aad138e20a803d007600fc007849f01ae08643bb883109c6140c02692d28a071ddc41887731fb610c410c8def1a96225466c86710c9e449c86a8d650c66188c6b486b90c09138e6938d1b0c1a0a4a20ac49f01ae10c410c8def034a069c96d84150966134c2b684e30a0601cc3b987711fb61ac456d90271a4e352c0f38815004601946364503834a069c023804d0046079c68d44e3893e10542b68def09a612cc06b843125b6086428184e28adb37bc0d181a701c603cc05e8a4f1fae2b6a271c4e300e5140e6f784d3096608643b987771fb620c4813914d1a95138e0d281a3034e011c02680231a96230446b90270fc21ff4281441581ae10c424f8219034a068c0d380c520c6097c0718415101e1e743bb807300ee011c0b888a90045105683180e31bde069c0d180c5050210c496d82191a3e346c026863700e61dc43bb86b11062205489590d50829127e06b8431043237bc0d181a7004a00ac014892925b603cc0f184d3018a097c1408d1b0cce411c20acc6d050a48d20f1c4911a4d035e0368def09c615b406b8025005600a40f184ef1426068c0d380c50502105469341e39bde068c0d38caf018a0a0469640d7843237bc0d181a701ae078c24f80e3017e382c05e872304be0a043f287671dd5127e0f180d7043237bc24f804f00e61dcc7ed87210e4712cc4778cae8e43086402780730ee63fdc6f781a3034e031412f8281101e34b224fc2191bde068c0d38dc1099e382c07d80c5196e097c14080491a5201cc3cb880e83c7078c277806d1bde105625190ba83c713bc036849f0669035e6f786710432002401f803d03c61c8425980ad01ae3f6c4778da7195e349c07991aa83c700f401f80090432164c2c485810b1e097c05580d71fb63fdc40791071a4e03c40f140d781ae1dcc20a40d7834e013c02680491a9e32dc15480d68e4300f401d803f0432068c06180e30e421dcc0398077009e013402581711b4e338c6948d4f1a0a183425492411b1d1c8610c8def1fee1c846708d270c1e07ec34a83050c4636f2390cfdb1b8a078e306842704320664027863500e61dc43bb87e71062117c67387210e46316c0f1875e8adb08646f781a3034e35d4027856d125201cc3b987771fb63fdc4188a4f15b6031492e908295b712cc26784d31af2409c6b84a4f843237bc12f8281101e347a494c1a3034e2b6a2b6c04f1bde068c0d380e30ada009401580bf09a635c22b6c0e3043237bc0d181a70ada02fc70580bd0966134c6bc825f050235c48138d1f0fca1d9e3b3880e8adb038c31a8c5d043206640d1803f007a49746b88d1f0ada030c12f880f0f2a1e743f38ff908be110425385c509ea467a2b6c03f1ae218d410c8def099e35e48a590d489c737bc2b680e3125235d46c3804f149e00942714a4f9b0e382c92944e38c6a317410c8def0332068c01f803d1ae2347c26d8d79099e030c12f880f0f2a1e743f38ff908be138c270919e9253038c6f785930b1216042c780e701e624a45278fff1bc2382c0048fd2949f18d410c8def0346293c65790630186009401f803d04be349c3079000949f18d40278219033200ac86e860d105620a47ed87e70882117c25984e309c2418c8cf800920c23162494c2191bde068c6e78dc1099e382c97080c3004a00f46d3825f1a5243747fe880e8adb08640d281a3125207a46478c791b9e18c452790dd0c1a20ac4188fdb0eee110c03980770a4a011c02581711a0a05941a58d8f030215b46714a4f843237bc0d281a71b4e10bc01f8023149e011c83d4c79843237bc0cc81a3034e013c31a80730ee61dc43bb8fdb1fee1f9c418845f1992319467f8ce71b7231e4269880f1a1f097c0624ce78b8a18d4306918119ce110267fcc650b8a18d410c8199007e00f46dc8d370c1a46448c08ce7894e466a664c2191bde139426d90dd2356332401f803d24c9332665781a3034e31b405f80c501f6330e1408eea995f) (ReplayFast.packedGroup 6 0x35e061809508e235f40388def029e035c023879e829f038c07980e71c1632ec0328fd281af02542388def217601c406b91872515035e6f7843101864b6c03883bb07620ab40f180c3012a11c46f790bb00e2035c8ca814e81af37bc01580d71b5632cc26f8db8829f10c406192db1afa02542388def217608640a79289250e15640cc848109be32ca0ccc1771a11053e6f7843101864b6c6be82190346069c26780c504be355c3d08df2812b35f40618def00e20eec1d8814f012a10c496d848d230e0ab495692391775053e0a78095812a37120a7cd7d018601c410c8def08624b6c85e8287029e3f4c07185031b6210c496d81a7034a008c0f38199034600ac03987730eea3f6c3dc9189246a178c1428441096623cc06241998332352a0a7c43101864b6c0a7804d0092329a0a7c3b10862030c96d83bb055a35f40d381a5050e008c0f3921100e237bc85e864904321abc0a741998346069c68d819903f64b62143c0711bde42f421880c325b635f410c83bb0762011c03282ad03c612440a741e38c9242ba0a7c66703c6053c6d592cf005641320f1c1a3034e34dc6dc802925b201cc12f8773018a3f6c8c9414f8346069c0a7825f018a12cc0cc90370f4e1ddc03984df005632ca0cccd1b1a9600a49249190829f1e8468d92d91a95025604a80291a5a37bc03880c3012a035c22d806d0346069c14080c509a6138a06bc0290056068c0d3834d1a4e133c5164095809e030c03882191bde068c0d381e3012a0d342678e0b01f60314071825f05024a8c96c8414812b078c22d8d7d0186086404a88cb00c6069c0d281e9004610bc22d806d09c502560278429077606641d882af0c76035c064928101ba018407180730ee61dc43ba86b10fce1e4c967845f09b613646328d611a2607940f090ab02ee152c1448287067a053c0a980950ec1035e22d92bb258e035c6a941e39afa37bc038861b043219c432281e30d221a4c267825f05020b3c6f784d3099e1914338804f04321abc142868f0552199c96c8721a52636aa333c0f30ccd1a3e6f784d3099e12cc02782190d1e03cc6a98caf03c23ee48c8468f809e01cc96c87711a961ac40f042cf809e3bac07980730ee21ac426e86af19460a1415481e11a35078e03886451bde19c4027845b1afa030c30d82190776068c1d881a703c61bc434780e300e61dcc3b88fdb1fee1ac4357828503c21c841569051059e031493b84b3099e1c8c8c888e68e4710bc6f7861b0ce21914378845b0e450b3e02782191bde030c34780e300e61dd43dc8d7d04be0b3c209874503460cd428588c88e8b01b40854723a49a36aa390cdef01861a3c036821901f60aa4390825f0502346c0fc86170e6e3592390c3350346069c06284d309391a3e0d181a7017e1a3c05e46f18032415a0f1c64503c518ee31d86431ac11af600b80190c3619c432286050d560edc2c786f08d7308646f781a3034e02fc05e84b304be0a0468f86190adb11047eb81f8869b124c92f41fb8966343a061cd7d001201c41dd83b1069a192c0fd80c324f110569358db881870024036803f0186105483080fb09c7127419a44a983aa07244fd449f837a280220ac03f24d907ee038834d0c9600446f7861b0ce207ec828434d882a030c00780111bde01c430d834d0012353c6b09281250510560618009007e01c410c8def041601349368415250248e424f87710d6240dc10786431b9d127e01d802500e601d40be84e2882b003c008861b069b19c4322860503f707ec0f1d05f1249035e026820b01ce01cc3b886b1206e4afc96740c380e237bc06180d70c9200fc6d8803f2516013401e8025043237bc0f187730ee23f6c35890371bae03cc1a684411a5a37cc25992d904be43421a6c03d043237bc2f18619041e34dc142834c83c7078c039434d801e004430d86710c0a1d140fdc69101721a4a061c07100123fd406181e381e6375a061c071007a030c6ab803f043207ec0f18db11a5a365430c84a8852318648bf41e38b1e002432480111bde16240f141fb807633a20f1d0a9251a0d3492140d78c92123487f40c380124364038cdef00e211c485d8c831bd101e60f3803d004501c66f48def0346069c06b80c300e200940158029195e078c062856d198501c606180d71bde01e414880710d7210c496d803f1b6101c606b80c300f20a44218821903f64b6c01f803b007a35c403880e301ce3f4c65941fb81ae030c03c8291043237bc0d281a703f640142b68eeb1bc235e46a9860f093d07ee6a581fb009a35c465980e7082a01ca2b6c625234110566b892390ad90a466f78caf043206640d181a70012011c0358065018a418c35e828101c6233c693807318be352c1488cb280f3030c06b82191bde0eec0d183b1034e10dc03c84150012011c03282ad0d7a133c9568e0b018a038c12f828100e64b6468f92990ad91af66bc86bd1aa5105603c80c301ae37bc20a86b98e42354c02686b88e430eec1d892ad12f60ab235cc6370d711af665d80e7209a205235cc2191bde0eec1d892ad23120ab220ac0790c1a10dc06182191afa07ec91c8415009215b407380728adb1dc43bb86b1106244ac44a4415994e105424fc04d108907ee03680c91fa6105407180fb0c62354c0268c7c80f3030c06b843100d64b6c01d807901c6127c07381fb1fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x360610982ac9af31884103429b853a43f214bc29b07360a5a6bac70102be43248c185649ae316a408e91f09adb01148b24d69801a00540444d658506358601e917c9ab7123c2b04d57807a00ec193487b8d4e21ea137c3c704dd354e004813c9a9f0acc157806320c1352e00980090181007e00f80110179351e019910e9a870f8c69d4d3f99c600dc1934d3b825a33a23e8c4bd0fa2482a69bc05f01191cbe3408c3e88c31184251426584ca1cba698c6210c3a0cb2696c519088a3f82694c6230d25349e03382b09a4711747a54d1f83d607a41574ce3864e338c1024d1b8c4e1a4a369c2ed0dba1b4c10a4d138e564122687c5f50d25342668280670559341615982ad1a03194410e4cff8b66400a67cc00b011133c664f8033002602f2677c51f0b2933a667191bb064d339e905908519c1338e193862b06553386340826c99b3092c1344ccf847a3c12664ce2f1c3e08f471b4cc38b1a15fc29f431f8b7228dc18f8738996732cc76c91f71c8932ce6598233047e3b2265fc837105932ee02c805d055932de0ad907e996738841138e2c995f0904122822b1e2132ae1148e3085e3147437986d305e1329e176835a9947212c42c853a993f00cc0444c9b991e31ec1218c90991f31dc6b782471b05320e6b78d45045e31da63ec05921ce0232189c313078131e602c90e898db016c0b543478f860d1a632c05d0439317e238866298b73e3c90e48d9881e236210fc75f2221085e911821f042e019c2b24a2d85da28b47d5872918b531761e5873098b70bb47d5840b0e56085262cc6df026a0cb261ac64d0e05236635486a711b12eee2e591e2965b00fc29f4adba196159252fc15d08c61592527c1ed11cd28b61f081ff0dba0ca250ec059011928660ff86dd0659284e0cb916b0321280628c8b7893f706941778fa890f3482c3e8887893bf07bc193499983fa41924bdd06d001241d243cc5a70d0221e24aec3b5074e0eec4644929876a0e9c19442f185e21b12492c041040924164a589470c0923ce37c90ec91cf0bbc01148d987c23ea47dd82f10c09233e12b82b6919700fc25248c191823e32464cfbb22860f02461c03d22e5230601d80c091633e3401d907481b7018406d48a9807e116244ac01b02d521f602e821686230c441e0487b8d5218122b6c5b50ad921e627a91e6909f1a04137481584aa4632409c7b118691ff612a86788fc300f48af46b987c61ae237fc1350a851bd63728718842b181437a821506b91b2636488248deb1bd437f86048f4f0f8c7c6479d8c6e4ad2130c3cd04c1186630c917085a708b416947978c6a460209cc6df02711e4e2de8fac8eeb18c489c41e3837e078a3b9c51911151b8627986e0872f172c1cb477183ba489a3b3c23f23551d8602691a28e8b014489245598b9e156229dc3fd0a750d3602f834c8e4700c48c841e180ae0782390c5a313bd1bde01791268ab7193c2ad46bd80b63e4a35cc5b523ad1a3e11690ea80ab0154409466787ba06c2167c629059d18ee02291608bc7125c891458980d6410a2b6cf8d012e04da09cc2ed027249d22acc4030e7d14ee2e391ce8a071b7c2a044e387ce47fa26cc5790b06133e36f920089970abc159809723d50d5e1f091dd06510d2637b8356868f0d241cc8346891b00a4307884e88bf0134895434d891e4b7a167c0430a750a2602d810d030a05aa143c287051209141198e6c851339cc1158e6e850f383c708822d1c2901e60d281a700f10a0633881fb8c9e1aaa0f1c1b7038625c20ccc0091fe1053e265869681c3410410740d780c2038204ac1b3153101c60388c89029e03dc0a782191bde0eec0d183b10332035c02f805d00f60ab40f18437254e1af404a92391432297c0db8a9883c737bc0cc80d700be371465f8db124b213746eb40d788e200cc85f80d721763fc46e28db108e6375a0ccc14f006608646f785890b02066406b85e1066a00cc0d281a3034e021c4548023118623640de890483330eec2c483b10b1e017c03e805d00b601ec1568561165a28741a6414f806608646f781a50346069c0cc8471029e035c83180bd050212cc269825f050e07ec0f480231162078c43c41fb829e41840a780331bde0a040cc847120c6134c14381a7034602f412f84b301ae08641dd81a507620ab40f181fb253221ec43e802283f708640cc84711bde00cc0a780d70502418c25984d3034e068c05e825f050e078c0d282cf0862225c01141e383f60a240f1414f833211c401982191bde16242c7805f00ba01fc02c805b0ac2117c0a790630502134c1678e6a88bf0ec41dd82ad131a25744ba899902920d3667d8cf90516327a04ac05f012906660198def0b12163c06b828121760d3485f805f00ba016402d85611cd60b3c953864503310b3e0d381a3017a097c83184b304320a24167434d80660d3404642898c320a221a6c03320c637bc0d381a3017a1a2406b805f00ba01641a6441582de06421a6d02903310cf605986908503068c0d3828101790b3e3908da6851300c42b642879a3e35c401886b8833306642c985890b02163c6f08dcf09ba3ffa0ccc3bb07620abc0cc41fb9b5603bc65941e39dd603bc65140d7820a382a061c0310c3207e204acd751b0e016492a40719bde030c04a80d700e249b41a6924a8333037496392bb09ca37020a7c0e31c15) (ReplayFast.packedGroup 6 0x120c8d44da59bd611f46464d198dde36946b583371a3129fe6468dc708ee36ca52bcdb308fe37624c2cfaf1c1e26144e881bb12e1281624f8a0514ae07040db8a7e94af2bac0e68a56a2c31bf42af514da29a11e423f8da8a29b370c23a8daca297371c23a8db2a293193c35a51438e561ca40f3842f0c5a181289ec2850d6944ae31a86371aa1449e6f892591bb144966ac8d7f0d1e3302891d1a50a0a46ba321c64304421d1435980c2a22308b402b80e0a21f0144116828b01c1389e02e8e26a1fb27d434089e2a1ef26ac4cd82c713a543b618d908a81c318dc07048d98e4e23626b0c31d1ac1403e02d8035201d43ae071850e8f8b1f1485550e984f618ea873c04d045601ca461c27b118541563219054a1b7117472b50d986ea1062863c1bb1609375e6eb8bdca17f2a4c85ec1bb162142be0de8a92a14f2e643408c38a127071c0e98a58a10b07c47774e29a10a38a472882231c714216842823b045e3b42842cee5044a3c4a6a9c0151aa53e462d58f90a0ff48b4348872b21b541ee1b484189fbb19242334e6d8e421b2c8a44d47880606d2445c5b51115123611f848c85df0f2417743fb87f639b25ddc1031a8d14862008bba82730f8c09c42f785ee14822adc0690ab5393e03090a68997347c26547f788061fda59ec147167922fe7fc8e4e9143228445f81cf114d22860de81c311413c9672a847f1cb53c261ea87309147076c4514f0183923f7277fc15f218d0bbe1e982ee951b2b5429d8af0949b29345464c5987223162724c0130012031228fc1210a3d390672082251e0132ae6558f0904563922655c241195538fe71f8eff045e3c92584c5c10b8616f458450698c521162831c5c10b86262a82fc06720f9417620883c0a093195c30248a9a0923ce2269c4d3115141667f4855e84b7096c33c40e781ce41240798e12a0af1ccc42683f7209b1f5420c504981ce39f2802cfd31caa401472d496992d2396c1168e34a08f0eb41d18328a087006c00680c0a083044409e5039844208dc7194ce383ce40e24ccc3e113320a0a64dc5b90e710c4665983111b0631dc1198d44991f326c6474b8b87b24162177c3d7171504a600682ef0252338a05fc0bf03fa47746ab41e38bae078a722c4831ec5326e64d8241048a366a657ccaf1c893f4e7e98f6508ee3dba81cc1eb050540a67e98e55200b11d472b4fd388fa120c7ae4f058b3616646024a979fa62a5c1668f049fc33ca4721823b1dad2a5e54b89749f5b19ec038451f8a3e3f824bbcfad12ed400e7fd84510ec618a419650019c8208bc780461d8c3a188419449698456091478d495b8c3e115a18fc3e5063d256675b8f57067e3c3a0f1d01f03c6175c80f895b039e25a20f1c1e3037a256236ac3e50daa1ce2727ced71e0608947214caf995e393c11682431c5d393e6578e370452393a7ffc391032d3fe67fc8e35044238927fcc23704563b327fac5b709a93fae05680229fc30bbc8bb4fa986363ea2544c59d0b3e166c5444f0592ee0b1c7e94a8d91c606f44634a4d8392075445e4a0d8b3a167c2cc8a8c89533db47bd847d1cb10cbe1f0832e893f12a424f84a9141a073c52644a983b612a224fc1c3093d3b8e3128450915318944544ecf80be389e01b808c863300dc50e431186320c42206c72705da1032664c18f063606524b6c96d1d9e389c113823f19913b3e4b6824704623322713ce2304663b2a4b6c96d1c4e088c11d8cc89c4f3c441128e4e92db3b8c767822f1c4d257e4af896d044e08fc71a496d9c4a08cc766495f9dda396c1128f1a8ee3175c3b8814512da073c4af4e459c8a3bf478282471c5939167f08e45046238f27f0c233045e3caa653c06100c6329a7d7cfaf207207540e48968952f0b2c54b4b2b89f630aa4c6c98d16553ea67fd831d0a853b661f181a311cf3eec47383c09ce7017c08540e781ce03bc72c4b2b965639cc7d48b1c96572dc459582c91361263676c898c95333fac7f082c5059a2a627f5c97912fa0b044ba4fe195720b0c54f4fdd838622ba7ebcfd715560b144bb4fd7857a0b2c4bc4fd3953e2abc164897c9f7308b40f0434387e20d0a7d6d20b13113ea615d82bf132530ee2ce859b0b3230ea7c9c5d720d23e4c0e181db12f93e4e4ad81c912bd06067948e4303023a524d0ceb31c8605d474a498da4fe2684163898c9db30b2c16282cd162d22560098894941f1a041ea8a0e9ce70b0c15d89a69cdf005400481429cdb17240a981b495633f8c0cb4a23956206dc5114e319f8a1cca67cc15b04260d823b9c5b50ee5036602c8cf901b13856005800901b1384601b80888d831b0417c44eb8b96033c2754e0f9c1e07440e28a569c1f29fc0dc8aea8fb31f6429d4e0b87960da43908fa7205d37fe36f91ec9bef054c1a24df382ba378602c81949bb71ef41834dd796ce07c45ce430b878a0c2a6e7c3cb0e651afe32986be9b93092c1e6877a89d71a942754dc198a61cbe3978b9c9b7f0bac0a983409b7b0fa41e04db98c4e1a42361c6c30a3e0be26d8c2eb061136ae2058fca8a43148436246db8a7e150436d84549b4f17ec30086aa9b3f1b2c2d1811b23c132fe65f868489d7129c27a84ea9b3331543528bc09b2b0bcc1af47db8dde1f6a6c9c3a71a9d363e33d86c70e71363632486049b0f082c06482ac868b0ff437783450a75)) (q (ReplayFast.packedGroup 6 0x26be5ab8b510d962cd241fc0370636062c41ecd690281197604a865c8d9b183435b865d10563f6c41f8e09088610fc366918d192520ce27087ce904f0d741178a76817f209c6f580bf1bea18fc04a872b0e4e037c35582850ca220cc414883d1a9a183432e483d8c7e025441e865d0c1a18248d44833906618346d94833812a1f9c02a86b11ab2015c7dc883308be323401b8d0d1afe365c084915c843f01048cb40bf92ca1b9434e882708b6087c32c863f012a161c2c68db30abe183405f865d105620a47ed87e700aa3434033834b200e33ac37b87131bf102fe24886e5104e1c6404a89651be21dd42728cc110563f6c6d9860d043e17ac39483ab0afe1c941dc832519d6330c01786e3088212cc674809701f609ec7c680be92cb209c6f549578212024210fc63f0dca209c22d8429012a161c2c68deb1b66157c306821f0c4e18ac6f88df90cde1adc32e882b105220943f381e500aa356438c85371a19087e30680950e561ca439381e70c0a087c433c4911be1087e337886712ae2514373821e904f259441389af15321884395872903ce19a43028d7f0b0e116c2c686e50abe25142a78d0d121a08ac1208d592152365a54cc9af12ca209c310872b0e52079c33486051bf61c3c6cb8d7f048224324d7c9650c421cac39481e70cd21814008915e92cb025419a4827812a323424c833488df19a4302409592ca11bc8a186470c9635b417d8471234a025428191991bf632346cb8d590306209a237c09508de29fa4b8c5910afe124426a45038afe1634281496592ca02542378da51b9525962378095191a1dc623e8dc68ad3407c0f192d112c905160a2877112ca27440e6897083ff40f4642847d1b850256237803703fe35e46b680952296372a04ac1ff1ada00dc6bc917100b2016c02e8569135e36d404a8d02935f11d46f5456983fe00dc13d820083ff45c402c846f08e207fc2b489af21d22a643108849156e11cc65e84e51bc52ade65a84e51b752a668a69176935f07fc23789af0c4218b48a68dca935f15a401b915e8ad311bc8b881ff07660ef402c805d055a1c9c06f85691b8632e426f8dd08ad30ecc1de82ad0e4e037c2b48cbd0f8b136c66545698e4e037c27284dd1bc507fe23881ff020a024204ac3b3077a0ab46a68cb51ae60a2c116809483ff0ecc8b8805900b6017400c846f0e560ef439483b903ce01ec0ff8cb91aa2341c3e28dcb0c4215a430282ad1aee191c14583651baa0cfc4d780cd156d1f168b8805b08de341c02e8d5100b232e403d83b307722a641b38231066e0d6c4c880cd153907fe8b8817105f6016c02e81ff15323564686833704621f1254cc46f08e215fc2c6914b1b2e469404992d483ff07fc6f58569a2e201ec02e805908e20ef41d9862110920adc288875b05c907fe8b8807b076601642c3805b00ba11bc1de858d055a07fc54c86470c8a15a41c88b3d1b1213946564b3d87660ee41b28b3d1a2a13946504b3d975632a46588b3d19a12eae6888d491ad6358c2a7833b051e2eaa688c4e51b42383459ec2290a9e2cf254cc3b3077a0ab46628d831aba34441458fc1071a06cc54c4fc19a2235741d983b9255e366a0ffc3b3077a45c402c805d055a01ec00c872b0e52079c302862103fe360c7e0898ca2ef36d42398ddca2e311c496f8471006e023c237857f0b1a45c46b684cf234945c66d98dc708e63762237c47108de3234767810308de32341a68471234e11bc6468d8b14ae11c48d3846f191a362c22d83b303ce18ec31691432092193c7e58d7f22e235646f28f9f851a2cba6f2c22d1afd362e7678d8d1b6a32fe31d883981663fea40bcd8d03ce18b48248d5d0c76360c115918688df467c8d38471090a362c23782470466205c84f8d4c902f10c422d872b0b220efc2c3857f03ce011431d862d1ada450c7fd91a504be412435f82fb0c9e12cc29291771a9235ac6b18f9f2182359c41c86b7102d11be22d81e71b6618ec31691431ff6097c824862f0c9e12cc65f8df5228618bc32f804d1ff612cc31d825f105620a441a86b12182116c2378ddf11123792237c46f1be132fe8bb8d630cde32fc50a51a99b6e346c6b94d8ba34e116c2388db31ada469436f8d8aa34f467c24191a708e211fc8d48c8ca2cb325463983bd07660abc63b822d22c946a60f387290e5610c4302864f209200dc767820504be038c6ec8df501fe04246608d7f1ab208b402887a0a34f467c241847122f2017c64651a3851e2dca8cfcdeb1b1b079c3108d8ca2cb0a3459442d585aa20b2025c04b02f645928cdc65700d6464e2528ff0a32300ac88650498e561ca421890488d0720d43648682a31b19f40028824a1e31cac39390f0a31311d437b4fd58cbe46dc6c54e098c1a120c8584de59af61a3c81b8de31b8646f465e4d8b8c12182c7048de508de374a67ec72b0e4e452266fc637009a35cc015860d1faa362c331860d105620c47ed877721621bdc8b2852519be05c4020831b028204340bb8cfc9fab18343948725063a18ac371852508863f54149518784be450c316804d1b06193c70091a11bba03cc3d04d8d8e561ca42188d8ca30b12cc8c0c03d04f603e483a517f830645928bbcd551a9a35442378d5e9a371cac3928d1aa2e71cac39381faa2e3371c6d98df50c9e450a68dc27d1a3545ae306865ea2cb) (ReplayFast.packedGroup 6 0x44002804909de25c404a872b0e4e18240708d4d0f3a0a2441482850d621f848c085eb196a1d8448040e1809200440028095009746447ed882b0f3a3562008c04b1be1001602484ef12e200440f380050c4236346d48c81006e35e40258dcd096e0a3c6e8867d01c10a3e39587290c8a24f43024005802200146e340e189be32e2002c00510cd012e02484ef12e21b2201ec4df198d00160028c8d1bd636cc01e805f03ce412431590cb0cae3f7c87c85870b1a3f6495e403d809212dc2778971012a00f40258d591bca18dc32786090e561c9c330882b1fb64434000913d01c1012e6b18d89045a2d7201ec049096e18246ac804909de25c431b803d04622d7201ec049012a00f43f19026807b025401787e3012a10fc2928d97107e33aa002c005007a31dc02484ef12e2460426f8c66807b01240028c7f096e109c64886310d3a19ec21884ef12e202541de83b30e4a0ee42c682b90fbe2ef45ae8c41051e0abc01e8c8f00ca3f6485984cb017e045464c8c9706361b343658bd6800b012421884ef12e202541d5857f03ce00dc02f8deb000a117c25b804b051f2d7415c869d077a0ecc1599183177a0a3c375445f8572182402f869d08620ef41d583b30afe012c1598cb52306443c6a6404b81ee025c83280890046047c7c640059b66117c3158deb009212dc3188609012a37e4002843f1fb6012a002c4b7084e18c4304866f012a1dd44158fdb0d060014886445f806e012434e84ef12e20ecc39381e72092081413d8d731f9612dc62186a51779012e4159138809300446ec804908be19746e5804b192119763108d8d190212644248105052a374222fc0490022117c6e587170022197433480111b221884395872903ce18144868621002209043f08d768cbb02548098d9107660ee4323864b1baa209c6a8445fa33e012600880491b8d0a26119804d01c1012602491731be901263788d7f009237e431587e08093376443386f1009218c44168c8d08be19bc6cb86090e4a091c5b586c70b1a15fc29e890b0511117e3188609012a44d2024c049105a18c404a865d105620a47ed86b1120602fc38a845f18fe325c37b88ef18d1117e05f8fdb012a117c3b08d4d1ace1bdc66d88ef84f643b222fc8670d3a3f6c47780bf136625940f282331332117a4b2c965195123be04a83bd07660a1415b845f1a9a00ac8c288ee9367359c4d9828508bd02fe3948725017d26ce4b28ccc93330a14318866f0e1a18244cc86b7121620924ccccd112cb019485a4903812a31dc38a8d450466337a32ec8670c121972024c82d0c62219c3048011012a36a46bb8c8100921f8c04a827b1ac2422c6e9831b0dee3392024c02b0c6202546c8824721aa20ac4188fdb0eee23bc2599181197201248bf482d8022012c6e34295806e1a7404a83bd0766389c50e8d5119720adc14a89b3019a2aea025c09500951bc66ec8627069a1bc46d94807851a117a38ac5870b1a4912378cdd90c4e219c64680950d3a1c94393802b048a4374415882d10623f6c3dc877711de1bc407887148fbf0a14146918318e51c564ce899f0d021a9416846f185720ef41d980e301f6439c03982b30092460c65446278022371a237c4911b990cce3ef90e684fb346c6f8404b891e0cd2008c8070e561c9c23792710022189c25b804b042312446fe404b892211bc19980110c4e12dc025897104fa46041084627809625c422d80950c4d14de39583bd07661c9c35580df0ca20ab2199c3330de2137431a8095198e1bac6568651048a090c6338cb121de14dc6688ca1214a0152378c3330096116c518803d0e2a351412286f118e51c5601e83330096116c119822d18ee1bc602c80f70e291bae6628cad045a32a233ec059006e15fc07b90651f4a3842237c4db009600444b880950e561ca40f386c91c0e12dc33e8e010c4224f42378c288cfb004426d804b12e21b2470384b708b6025432d8627893630a2008c04b12e21cac39289031b6a1884375804b1b5a29dc313867b120636d431081e70e521cac32286050022081c1028a311a9a1bc4199804b12e20ef42bf87e11ae608ac63f80f71c223e944cc4627809619f46d6427d8e561c94313827d0d31240e0258dad0666136c26e8dbb196a28c46a68233045a31fc6b980fd25ad240635a8dba8dd71a446db4333812a2d5448083328cfb137465a44298fce1ac421481e52156415437586ef0ebe2dbc33e8b5e9203240c025809503ce18844b28dad0e561ca448086050c8a29de26d8dba92cb1884395872903ce241e486846e9207012c4b880950e561ca40f3890712ca188440384b712062d3a4b2c04b08b6025424d8b54920f012c4b886c91be1240e481846e907f040c41f480780963762364c72b0e4a36e234fc4db1c0d0cce025845b0935084626e8cc6817f18ac192831d19861b8a025c0950afe163405f8a77100e1b1c4b28db31b2e37ec29e804b048e08c41218c8d1ab235fc32a911521f637d42728cc08097365c6fd8c610c1618d438d8725225220ac41488311fb61ac43f387772312012c6758c8d0422356432a8b6b0c1618d4214872b0e4e1aac6fa8b6d0d3e0a2648386c916c5084602b90c30422415468683330a8e0a22403c0bf1531012e31a802b2162012c93184410a2e171425385a1100d2a666fd87051bf129de05f870d1bf5))) (q (q (ReplayFast.packedGroup 6 0xc46218842f14fe0c741888333886210bc1998e551cae11cc72c4333886210bc199847b09023d72199c431085e3d8c23b8f6c863b10c4217926e862310cc21a85dd0bbe165216ac6b3231d0a9e16d8380852b021c24e428f89e624f2144ccab1c7d09f601988ca843f3cfc2a78eb28423070c0f2c1bd140d05165438afb0376302a072c7450bca1a1206dc6b10fce2a8487040bf809e00a482540959cb6389411c8e428127024c07880eb1c25024e73880e51c8501b60dd81cd1411012e11c804a80af015c0368ebb036639ea036c4791d7d015e75e81b31cf9012e015823d1e4d00ae7a782351e7500460188442800b00446ec80051ada00ac36f8049000900ae0028d6d0c7600ac316821f0afe16342a09123234a46bc28380bb071e0e440a2402b800a00ac024c4cd235d00ae00290e9000a00ac2498deb000a00ac24a8493191e450c02486550c9a121c04a804b0cca20a435880571aa2374491e8d7680af35fc414804f0d6237d481b8d588097320463b8c9518e6015c4214049800a00ac24980be80570014316881e8023012403680052286004404986550056012c4448072805700ac002809322861934329806d012a036c364844516a9036e34f8dcc8127004401580490cb602fc002407380e635141188d6e8097357c1188d9c802300ac00880050c5a15fc2c68093009500ae002862d0022159c015872b085e1ca482880da81c317843ae40db9bea136c6e3402b800a43a431680110ace012432d9143077a0ecc06d82af0cb203840f2802a81c31b9437e80e083cb001402480db0c5a00442b3822d052a3542070c71b0e4a1c9c5b18b6d16d62cbc5b285a30b961a9420085171ba2318c3a184d723a5036e00290e90c5a00442b38049228635b404a85870e4e1634326855f1b8e35fc6ac8dfb00ae08b45b2885b16da1bbc6cb8385168101ce11682431a91012600880050092125c6f540498022012400291431ada011404a83b307724694874807301b6372c6c886470c9637541ae8d5106722fc206dc0db026a023c02c8537054d036e1d583b90dbe0caa039c005234a3fec008862d0b1a024c0704049800a10dc2458d8a802301b4002801101b601242378d8d102e22246fe4049802201b4237800521d2079c002862d2092356400291431ada036c0f3862d2092196c02483110b0e10bc2bf872b0b220efc35f81e5063a0044036862f012a013414780730eee20c47ea41e5802200148a1862d085e1cac2c883bf0b0e0ecc2bf83b903ce07941088c8118f6363482486bf0c9e3244639835d19320ce48b2421183ca0044002863b04be450c316842f012a1cac39483110422192c32b9051191e372c6bb8d911ba20b54806421183ca0c4400880050c76097c8a18211102e372c6bb8d911aa21914120804d0f423742108c1e506220044036865b191e1244002863b04be450c6e68d851abe193c02687a11c0d0796036827c80230014874845b09de00148a18d6d0c5a15fc2c680110c96128c8d281e5191e0c7402541e5812a2d52008c00522860a240f28d830c8a00420f2c00522860a240f2806d066619141084333852a001431680950e561ca40f3822b09b638044838b5483cb324432281e485130a2403684910d3d0c4603680f30922361214ac4db1ac50a2603680db051212446af4289800a35b432d8049009e450c326806d051e35fc04a80f30512439a147c0050c5a025401384911f1233b442d821f1b390a2604a912c81b701b42488c9280db00148a1862d03ce01b41448311052a0a3c06d8c80851f31dc64883bd076641243278c73192a0abc1168f9e81b7001431d8289012a10bc316914300da0c4414a8c910c120ccc04b8c770c5e1c94393845b087e31cc147822d222219343308285193220a43f4842918d602cc06d443f80da0a54002862d085e1cac394905103c90cce63b8c910e561ca4633910f18e6195c82882a719010a561448295066614da14ac29506660a9a14ac43f052a374221fc0050c76122c41c8ece852b001414a848b09be32e4199c05901ee418214ac0050c763fec0598ecf05290c46002863b00da450c6b68d8d0c8a0a3c24b85e3234a02cc04881350a050a9e26e87c4851f32040f2c4db192902fe8058d6c80db01b427780050c76097c8a180bf0512205c14784a303c90a3e322864b1bea0a9c14784db1aed0a3e02680f3051d0a9e26d8d50851f08ac3d04289a1d2001205fc06d09de161c2bf865b03ca178405f41e5800a18b404a858d1ff646948748b55191e3584070c21f21ad02fe32d806d09de00146b6862d0c76079c251904921d201245b384f309f22d74059899a8097087c2a0404980da0ef41df83b3191e0914188402b9aee004626d8d88800b0124277800500da189c6c6919b0022189c6c680050092025405f802b0c12012c6b98d4d009a0a24422828519fa36ea025c0490022025400286271b1a02fc025802b9b6a360c6ae802b0c2212dc0798333088102fe00886271b1a00140368049012a079c0708db51aba00ac30884b703ca013422087dd0fca1de41478073045e366c05f8e0308be380421f863d054d117e218872b0e521c9c3278fc70c0910fe66284df1c010a9e6da8611084e13bc03282a71c0219bc3af86b71c0a194c8c942a7854e33f2147c6271b1a001402484ef12e203a48c08cc481c3) (ReplayFast.packedGroup 6 0xc01387130e1a18246fd802d004a3232016c005047208b468e40258b1a161c2af829310521ac40128d510d1e20ec65c8d07020a00cc02c8189011500963f386b1057201546ac91251a1a03fc0c48e4e8007009c001909f191a1dc419a4001800235fa001c05d25bd0006013869f0c4a108c38680db0c6e089c19a800300023232001c2270c6e013423e8029090637ec6e38db322e637d40018761041e20ec66082851a1a0404030906c80071c943d186b11fee20a40fc8a1504be053c6f840018b0e16344ab810902e206240c582e505ce158c142825f00a61e8c3d28ff70efe07e40008025000600b450e8cf319a632740d9833f02a9014e0f0820f00a6442c68340db804e1c3438b83350b0e16346ac80f31b4a036c6e340f380ba255c084818922c603cc8a546258e261822070c7171bd5009e01380e11afd1826002860f0c1634f2149c2930cc618cc6b54589991a12146ec40e18b0e15fc392872701c1036e7ec80da81c3108c070456d9b0635ec23c8d76804f1cac39282b90dfe1964312802688db1c4c2a04027804e0cd201ec23904423572013c7170dfe009c01e869f00be01741228221077a0ae41d98059055a161c02d86590b1a0aa42b08b170d7e0a2c65c403d8e2e1bfc01e8026848b35746a884791aa900f601e82448553099c6f8424580720ae432c83b3077216348ba90d3011a045405f863d01ee48ac02b88d711be0aec46d40bf8afe1634889403d8d3e00e415c8659077a161c1d9858d22ea03cc6ac80bf055a00f423681ff8e1a158a079c5870b1a43bc06dc5630b1100f606d80f316e61b24133803c81e716442c3857f0b1a0a2c91b40db85721a146f191a3197902fe15c83bd076646f4157804f81ee41b2013c2b90dfe196438b80050ada009c38d804f1dd634cc3788c6e809f013c0ff8239163d013e6ee8dfd1922372c0798613046e11ec05f40278572196439587250c4a0ae400286850e2a03cc0138d351bfa1d9c6e6402780321c54079803f000a099c6998d2b090a091430487970c6a013c8df88291062136c01387770d92137466b8077194a025c1548d1d11fe036c1d08cf685531cac393865105521ad22b6c6ff0e2e001438d856d0e2a1bdc69982671bf91c560028c6f04ce324a37bc7170dfe1c6c2b682b90d0a12141228b548d0b1a146ef456d800a15b437b8eeb190a08e43078029101e3fdc415865f0c661c5237bc56d000a0ae432c86f10dee31ba2b6c71b000a1cac3938d331bba37f4648861301e608dc01481f90f3220dc3dc82d1050a15b425990c1229238022b6c019007e0ae432c83ab08aa114c2f98743198a019404b856d01891d0e142828b2306357238dc2b90cb21cac39286258c4a1a4a32cc3ab2176196237fc7170dfe37aa38ac70d1bcd11fe23f83348dff295c19a46f784722c92378c485171d19060148640851b2ca458d828d0d911bae110823718e51b360028d451a42089463b46c9800a34e41338e068d7f2c7c22e8b228ccb0064205825105da3eac4fd81a71aae008c6538d808c7b00640508fea8c57006405490948c4f282450d81bb13f901e600c80788bff003484845f189ee30a200fc01f148e073c505401f837a070c4ff40198032252c315801e8883200c3f7439d8b8e1c7c28b85990bb6206442c88050e7e1cf42a8839d106510fe42c8520885f094416c82b2803f24c400c894b0c4e10bc057801e885f226c00c842f129510ce20382d71f9510c68278431046a08e41108f10886319941118cce803f00644a5801f085f071c47d401f803e226a14ac38d1f41007e3ab801f0032252c21f8507088224f448a895124160a3e42987f10dc1007e218842f087e18f414a85ff0be210cc147842f003e41e47fa463d8032252c31e828f0032252c05888a08d670f74536428f8bfe17c434a828f0eae11047be428f80320a3c4a5469f800a34ba342c0051dd6099c6bd4659877a1962341ceeb2072390208dc5a30a2e046c736467d846e088411c8e368cdf3b2c76a822b1c45199677e82271e5519861c390188cbb38c490e44418882254232cc0050505190e1ee84248c7b18f445381d910e918f60e381c310d518ae0e488fa8c4f23ec0de88d480971fc440e402b809600aa308c6df0dfd17e60f882c71da90f961f2832a8bcb3b74769822b1c55159e1e592048a6f0f447d987208a53021c0cb45278b7e13cc615450390961c8227ac391010e4882270c5c11f6d12de80d85da8927153c75b445f894e13d43fb4019803210c4217893508be226c285849d010e22ec3ad8931038223ea22fc0e308bd11be2e8855e88bf1d6c498889b038a23ea220c93d0d02245221fc019126910d611c82211e35087e10f8f34885317442b0431d871a2e2a16ac2d520b50c461338642803311c42fc85f108620c7400c866d1edd0066218831d085e3d7400c831108e211fc96f8f6c863b11c42fc85f10cda0c72199c4e51cf90c7600c831108e210bc96f831d1ec611d47bd431d88f211cc7b2431188e217e42f88431085e0c443368fd2862310c4217831120521c4472d43118862436c4a284290bf210c419984ef1cc2395c6438c8b063a0c442ff8435087e157c2dd85d50d56397c4a589430a4e14a42709147204510fe217843120521c2c72d4429885e10c48148e5b086a14f42bc89450e16157a18ec42f1ca9)) (q (ReplayFast.packedGroup 6 0x244c90589388dff23dc0dd88d088bb117419a46f79dea3ba2378c36b06ea248236ac6d50376071443646d5918e06e444246d382be4322364c48b0abd1afe007801d017a453c06046bb881609440d183e707820bcc05180b500451ad627b89dc8d0b43f44d546738bae46d451c466389e62602195c2ed07060caa2bac4bb0aea14ba26dc4db15b918c625b852089b718c45fd84db03922faa318c4db17d618c44e381c515b9193615e902e8c63193426d863117d519360578b7f0b6219345fb81b1025e02c41f58bf517fa169c9058681094e214c3f884bf098213bc21b916e8c9b19343a78bfe8c9b19343aa8bfc8c9b2b742d880af16fe47bc5e3872110a61fc43268bf91096168c33180b117e919362e8864c8cc717340ce871f0a2e276226dc66309b6271c1ee839324362eb43ab8bfd0ea22ffc0588bf5015e2dfc001920a896b12d43e744db89b61d6c5fd466394562b743ad86628ce3000c390466383862fea26dc1c715b9117e0ce845e89af1c7c26b84db0efa217439e46518722064221fc43f0fa519362d185e109de14242858bf517e2129c3408635887212e2318cadd038228aa312c5150a81188e2e980de809f191433892730c8a19c4355861b0ce21a4402787510e9e02ec4c24085810a01fc0114619812e00ec00c460f80ca11a2299c6bb0a661b8a302c5d10a3245822c4c15702b618f22b6c0fb20e9134e01f84d308b218a439c43a18ce6026c258401980320e822aec0190da9138e00c8a4e89bf006455844cb8032239a1bec0191db10d8e00c86d286b7006443d434d803223621a4c01911910c9e00c895c8553006451642938032132a146c0190691091600c84e2842b006410a41f980323f8a09bc019026d078600c89ba829f006482840fd80321812011c0190045030e7f885f5096102fe0458e8309ba3dca045c4db09be39ea039c3852011015628b80538b4639b2012c03908a5004631986311c19000e21f884a8003000c012808b000200141d583b91a5e365c307823d00a6371c841882b1fee409467588230652015459a4003804a000c04580011b66427c0028d2f1b2e08f430787290e4a371c30c908305f601544158fdb1fee004439180c30a4a1b8c3118df10d0230c2029d09f00050096000808b0006365c01286c7000a182c697823d00aa427c6e3863522ae371c23c865b1b4a001469781f700a601ca012cd971bf2009484f914a80e72eec6bf402580320014697823d0c1e07a439587290c52208c3028ceb0c5e4562001c08b0002000c03985891ab2365c0128c8d090637e46d98629103d0096646800507720eac3638329004a11f46978dc7005201548c7814f0f2a157435890c31a1901ce045800116aa0096002802503c23492012c005047a08c468e400381160004001807303f22d541d983b901fa0d6c03985870b1a009438280bf01b7472c2b040bf877200e432c83b306b61cac39487250e4e0d8c38185eb0c9a115434984cd077a0ecc1578d9707720d6c002865b00e609142b6828d066e036c67b40258cb61c642c685870ac600e432c865b000a1cac1d587250772208c6948327017e442c6cb8025099a15b434282a9210d00963938b1b164e2c8c58c86ef004907e6000808b000603f403981f90e0a0a4c8a5834d14ad0a4e3938b5907660ee41ad8b3b0b0e16342b18d1916a507e600083b30772022c00180fd06b6001403983ab0afe1c942c683290a7a07e459d89af1b46359c19b8d1683f30004045865b2296017c14940fd87561c942bf805b0b0e0ecc39384250eba4b7c2f0400381160004001869f03f200141dc83ab201e0c9c0f08d971ab233ac81282ff0f2a1e6c35887c901fa0ce43828dfa81fb356431b8d9707660ee485590e11b8e01442ae8cc106ba03f41bf837d03ae26da0fcc69f07660ee41ad8d971ab2343419b90c30f463fdc8128ceb1046040c19a8add229606cc02f90611981000e34f808b000207e40f0865b0afe16346cb8d5900aa18dc38c855d1b8e18646d98039000606142a08ceb12c240946f88ff7105628520fcc001011607e402f865b052743d438c41f98002036c04541e1847a089c6a440db9b2e08f402a8d591b8e34340bc8810811700046f587110116036a02ac0551b2d03fe50e8e6a81b737ac06d80ff0e1600043888bbb077200141d583290d3e053e1dc83b306ba365c6ac814f1bf505565ef8b770d022f5a07fc0ff1919053e1118b3081ff37ac00080051a5e03fc11d8d9681ff1c4400283b907560ca46cb8df906022ce2079c00501e631ec11a8c6e81e7001411b82411a49036e6f58001000a0eac1dc80db01c31c4419440db800237ac06d80e11afe105c6cb40e18d3e35fc1d983ab084a365c11a8b3281b71c44045c0051b2e34bc02ac3011bf1013e30d8692804f192c6324025800a350417f8cf28007016c047400181c2000c0008025005a1c4c3868609004e1dc46fd8d5922e618cc6fa87a9100d009e0018001005a2d52012c0030002009c0278024803f007c5118a64809f45cc1a682b9077a0ecc157802d192a1f7c59740258002000c15c8027004a01543898609191a452c895802d0072013c6a8865f10521ac43478cb9020a133483a404fa25600b415c8d590cbe20a43588fb9224a0a1402c804e80a70014697826700a5015632c914a80a7449c8a540258002) (ReplayFast.packedGroup 6 0x8a411a8e1e8f47003c0f58017003a1c9c207837c8ec324243b087a312411ee610d8f288f470dcc457471588023e5220ec71512590a8620e82a08f3b16c4846471584361d7c01046af8f3a224c43881bd10d9180e0f481e7086722342198f21044a3992219c23f044e38e220ec7b911e20a8478081c11169086e484843304361072219c10308651076219860312120b6c48b86010bf61abc0f48423084210743f38fbb12a61a943d14603925a1fbc3aa892d086618042fd85f3001e07ac00b8603003a1c5439387df120a1bfc05782df081e1f9238ac715107f251c3efc7df12591c56496895307ee23dc38a81c1116d1c5649686ff035224244a68433057247bc48e83750e2920ee38d91ef0dfd20e61b784188fdf18042fd85f30c0623dc0e489048f733c0445142a191c63c04493421b83d2079c1508717043509ae1ea920b0d0209aa3b0c36f06f622b23a1c59d23d21c82219c8970e86225c3dc894708661d823f2c37d0e351e8e3f78da10446358a35fc3e3025a1afa337c1e903ce19bc3f287a2906f18ec020854286ab432c82c435186aa0d441e048338e961a5a2bbc5a7094e15da3e8c6810fa120b61f58c9a82d70034004816a902b00dc88f46bb834a0782217c40b05b248ac12882ad0426205421781e1034a0f041ed86bb104f2a9c3138b48903b045c0d546278376298a036c627103a29140368a9e903b06dc0e08a60885f102c16c8251055a43c421748179f8e053a015c02b1dd5205617981e09023021c0ca4363870a0d8a3f2c2b90fc91d7e2c0875e8be313cc2f840f381e6320a403c00522cd1b4e1c586d2875f173c6a34327875e0c9a264c4db14e90e8626483a0900b1a2440a47f7800a34723f7c0051a711fa60028c6e8f5300146904215881608521b1c40b06c51dfe1ea884e85530e1415446d5872237fa193c3bd064d0bd617a86c48d27316431d8610858b0ae44898581058910ce8f7871a858b0b1448982b90ebe1a4c19e86d50866245a349c2b907b60f843af871b0efd0b1648987e9058a02bc349458187d216043d442c58fd20b1449646d58daa1bfc47147a983d607b420f87a88fd30f6c15c8ce30cf601c43f38757067a1d7c4a688d1259a212c42c87e9058624223f4c52111391f9e0f581ed0e4e10241e042c5858a225a3d4c7251b7910ce0f484330f521c9c6d3477986de248a19ec6010be60cf234ac2eb1bed107e20f890889ab13543f4441f87461de430085f3083e1f9c2dc80af01621a5438987388fd34b0c46347e78eae1d543bf441f8eae1de40f481e708621c443aa841f0efd1f960f481e7046f19bc11082371c5d107e2dc80af083d1e563ca80208fbf072447b47798ef2225a185c36905d60c2a3cec79d1a151de63aa87790f73071c47b47a9880e0b5c3ca479d83a6071c45e46f18de2246c1b789188f33148c8e447978f2e238c43881dd11e11e5e3cb81c9038e22123cbc927038a224a349c6ff1259164e1c58d748b033eb46714239844208e479144d5916e0734468441f8c0217cc1f5873901621a521a7c2eb1b3d05ce2ce8c5c807b17043a0402180420e8c01e81ed03ce0e3c19481e90e221e7209dc6a501a2485201ec757129a23dc489891d004210244a98021080a248c0ce8021080e245c175871d07de372442e8520804300f40108717005a242201ec02107561092016c1e903ce00b46c18d21044e3512016c1e903ce00b401e8d32817b1e6448940218eae02f420f8913017a0d3c349867b0be6003c0f581ed003a0f042c785810346164c3cb80c5020a13541c7813b0e26008404390d708ad00860f381a30276005c010838902ca22dc3d4826719aa05cc67a47a999ba05cc67d413b801e00840c5813a817b0d3c21283dd1212079c0f484310c0217ec2f9800f0c060074336875b017a021c3ef4799929a1a0449c47758f5238821a7c1e903d607b40f3877507820d3c4844775883e0f741ec81e903da079c48484310e361c2c1ae8775118a24440de88da8eeb07a40f3891d124607c41b5866e8d2701c47dd8799083e242430085f303d2079c3498e288bcb17943ba8f07044a391a3ccc0711f761e641ee83d9083e1ee23efc7df12091f8e766822d1dd91f7e45b81cf11a11f1677c822d1da51ee60f481ed03ce1ee443f88770f8a10c41b588830fbb1c2c1ae47b98f721f1648486010be607a40f386931dca3c4c1108f2c8f7307a40f3879d0c0217ec2f986930e224a74007802102763a940f3817f11560bfc1818efa8f5308bc76447a58cde1e8e71e82251df91e8674e8ea706023a3a3cec43112111e660388fbb07ba003c00e80e301791e5e007801d034602f23cac1eb03da0f6c6718fad07811dfe526925711991de630085fb0be6180c4824775846e088471d47718ee239340bf8e168ee3060c0be8e9a8ecf1d9c0bb817d1d0d1d9e70b81731c351d8645b8897037e23da1cdc18302ee3ada19ec33d19c509be42988570f621dbc137839b08311d1607186d50e8a238a38dc75b0e3624b40e288f68ebf18042f980bb07ce1a44671474583a222f23a1c8f70372234238dc71b0eb624b238dc755129a1c6c47b47238bf617cc0f481e708623b5477e866d044a021c71e471b8e3624741ba89088e3706ec1fa88970e361c561e584190faa213446880af0e291c6e48488d1058e02bc48947158162))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111424e436585e60d920fac0b5002d07ce0f981f5000d1a8e345868700390d1e1a3885e8bdf17bc88246918b5a177428286028ccb19943ad866f93da30640e28b048ccb31344f681c716090c761c9901884f33f14390404b85ae0c72003c007009509d613a8279078117a60968190822b045400b404b809617a231fc04b1049001e0258006857f0afc125877e8c7b16b428291fa89cf1a8c39e863f09cd13ae27587f90a4118ae05280168c331a9427991de8be708048dc88368ad311242c5444187260642025c04b088206f447c44df8dfa1bcc00e44bb8d161ce225cc15b08590c2e7d8830a885b029405b801688570da429b4427825a147c0f6815d00f6063a1f2c24b0e29012e46983e5088212e426f84bb009621a40e388a480971704025859d0b821c7c216842b033a07240e387cf110e206430c85db223a16dc279888e80971674213842b10e60774472866711da15a44709151009623aa25dc4bb0b3a10ac21685c10e3e06743e788190bb602c4279893a89bf070c0ec8873097702c426f44b989721d5c4a744b9929e12ec1f2844111a617cc49784b903ba076c05888688973170438f8427085a10ac315863d0b36176c40c881b0f9e1fb425c867b105a0b3c6d7462b89e618f22f9ca3711a512ee31583e50882234c47c866f025e045c2e0871f084e10b4215819d038e12ec44880b10be6199449b466f8b821c7c213842d085628dc499911d11fa165c2db819d127e19963e787eb018d18ae1f2844111a607740e485c10e3e109c47e8873146e4824058811711da134c6d784ba89bf167426f43e592aa18ac1f28949039223e231ec1db116518ae3a8892e809713fc0254619825a04bc4488569110118060ab815b03d9137e05784270856237426f88ea8be716642cd89368ad3168c2f944bb884e10b421585990ad1012e2ed804b0975134e1f585b909a50d6e1c2835a88830f944a444358976110429743e587ca10d22c4c0bd002e113c29f43e58c020f942c480b11275180e00085948c0322640e288f887cb1d3c1f2458188ce11a42f5800908a90f963aa83e511f2070445c43e58b0225542c48fe5129e0f94213860111d2237427887d08c03169c38f83e5084e10b4215819d0b9e1f3440588550fe2482c25d84f1121d17ee00491788be7109c21687210bcb1b2c81d45898b1223e22c0c9550e3e250447c85cf0b0216260dd88d28b03109c2d0842d085606743e787ff0a5e045c29685b10f4e28dc48f86cb129d15a6406852e8abb16c41f3821b1f19137e905868110a61fc426043e591f21d543ad83e5038224ba26ac5b10bc10f963ad83e5125d10d63ad892e883f16b47f3441d810e063a1f2c5cd037607144a7871d033a10b421588b91132234c28580870b6247bc2f0891f0b060f942d1922487cb25041f285410e26065a1f2c941025e234a1bec3371e2d0d8e06780cd15810d7621a87e2818309dc060435b85da0f9219fcad51382071c5f4433d80ca4042180c11f03d90b160b5917485530aa472682251dc10aa6111822f1c490a8617591f0851b0eb47de424581ee327a007c00f0d75086e0078618810b003c0424215801e16220fcc00f0cc907b6007862a83d7003c31e4019801e00620f4c00f0ab9079e00784de83c3003c1b14137801e0d6a07ec00f055103ce007828c81c3003c10a40bd801e07e2016c00f026d008e00781e08043003c122401d801e03f200bc023001f005c0078021070a1c6a00bc0210fce20fa007c02101c21f9c007871701e602f4208874f0541003e10d8909004203843f38717005a0e5400781eb002e00741be84d4817b038400780171212079c0f4821b058a32cc04482b11a3e00843f380e10436107c26a89090c0217cc05780b10d2202f407b860281e703cc6d3802101c21f9c1ca87a309a903ce00b80e11212003c10d80210fce1c5c01683950c0217ec0f5801d0d5a1d3c3a3837d113d008618080e11212086c0f4800f002e07b419e835d058a1ee43b080210f2a1d5c1ed87e501e50cf610d81e91212079c218871101c2411c38d82a1043607a448481e708621c44823871b0746038401087570ebe0cf42b44301843607a448481e70e1610c2162c21b058a1fbc12f802081c3242410d81e903da079c19f843106020e8c3ee8909083a1de4070441d883a0384421821b12120cfc391441d81c2210c10d833f083a3ca418083a301c2104c10d81e91212079c19f843103da1aba20ec30101c20f8435f430181c220ec18084130f2d0c060708843043607a448481e7067e10c40f687230e220dd4194891c81c3086c30085f3083a1bc4070802119c602cc2c0869081c3038420e821b03d224240f3833f086217ec2f9891b0e224a74484821b03d2079c33785e506021fbc3ba40e18de2086c0f4890903ce0cfc21881ed01c11bc61d1821b07561e5449646af8fba1bc220ec41d0dfe1abc44246ff8e8a1abe3ad86ae867f0e4419f46bf8d7e1bfa19fc7e7067e1fbe421892c8fcf242410d884f0e2e00b219fc7170fde246c38988451212086c0f481e719661f9c0c4885b060a1c341c58ec91d563b7c19f892090b7242410d81e903ce3b7478382271e81213e10d841b0f292116484821b03d2079c0c5871719651fbe38d87ee9087242416382c48fcf242410d81e903ce3a2474882271d2d1f9619e80888fbf) (ReplayFast.packedGroup 6 0x632480ce491201231e4638ff09203031405e8b2c85e70bcc09191f891ff0ddc59b48f791ee1d5c60e48fd871642e247bcb0b11ee30fc46ac0b111a923ee12c8fcc91f3405c38c48f79616104c25981c111ad23c61b887d891df0fac2dc9213040523b625385c491c70e0c46f48d7987e307446b8b0a91b30dd490748d791ae0fdc46c84bf11c6314c2d383cb1b822e740dd8a9116ce0b1c907836706de0dd45fd88df17b9236646c8c1c91d7027c011877900f6065246cc8d7097e23641fb88eb11a51f661fb87d891d72d9c5ce82c7078e28dc186811717ba375c475837517f60bac18387bd209923ae51b811f03da01ec473c38b11cd23a617583691bed239e300819491af235c60e48e5825e18040c848d791b2235a471c0af11a923861ba853691bb169c90748d791ae37045ce8c53078e169c58583f511ba2fec5b382c706de483a46ec4bf11ae1a5c6e08b9d16160e2c0dd8b671522237c46e8bdc91bf0bb46a148dd85f607c41ba8ee511b747148ad819691b302bc46948d78e96315246ac1bb1521234e54881bb161504860908131002d152e06683fa89db152c27648138a763e3c1fd44bf897e1d6c51f41fd83fa005a3c7c6811026482a15ec24b057a1c562e787148a9b328c90544bf8a9a12fa2e2c5c51721153646a80af0f1e285a25fca3911a61cb434b8a3f1466289450b878f0b62285c1fa819d0d020f2c2d3871d2416212c429878910b21fc425385cd0f9e153427784be8a9b17348fd908d148628f432e854d0ab1204e409885291ab41bc4b348d394821d5451f48d18b9e092c38ac6a50e291e3e51981bb140d15062d585408aef1e3c2bb4257874e095c46048c99192119a092c7a7024a07b2466cddb0fa9232e7f883311ce5232630788c78c9e427c15848b38a76052c45948c58296052456a48bd8576336245dc84b12de214245ccab3058e2a9a45bcc2b162122d612b88928db30b2c5d2435b8db20d6a459c6ef13b522be40c88590a422f0a456c3dd12fd22ae1c4901891431704450488787ba221a450c59b09e618c207ec0fd077e2282453c1db1472070c0ed8afa83cb0f1c1e289a283b707940ed8a1683cb07240ed8a330eae071c0ed896703b607940578a25148219cc2e18c2a83b7076c0e181d9130d229655986811621224e205905283b7076c0e188929147034c06a80169127224c57648a1870a07e2449c8930eae02bc0e1889f9566149c588428f8d020a3a38ac0d10e29227641680169137289c0e18ac09133224c50381bd142d225e0e18a589127070c0e7c1cf14b1224627d8334911f1a0462b488d8eae2a22444c3db110f0b744bf488590f22ad2441c6a516252206588920b156521ae1eb886a90ff28949058a408dbb148458946b589f21b72162c189058915de38e8576864313e435a431386420c4a2f4c38d0bd120ee1fa883a848b016412245338c5214ca26bc5cb09ad09be1e3826e8bb308f42ec41f987c207e21f9c3f307ee0fd4562443d87e60fd4560425589e6302a003c43d0876001a129c25304aa12c243dcbed24162dea43ac87510ef07240ed8a168c9b0f1c32648759466070c57646dd89e62732257c2f10dba007212dc4af04b5085e2c9821690e73fec85d828281d339c40748e4290e305ec75e486d8af2428a01ac039006a14fa406c05b00be47ca1aec35d1dae3c0c1138f3c8d87390c794822f1e0508a64069001048208a2360cf291e7a08c478143c187821b0c3608562908b126c43684a285530aa4422823b045e3b32154c2a91e1d21b601c90688e674b34399886b87a229c2434c5eb2281219e2c786c290b7094465d92dc909f16742cd8a3a845308a47194845855238d20bacea11cb205d475e48439c6a08a472641638426058c86446c38b1a1b0c1e040cf819a033c55c483f893600e425146478ca6191c251483d8a32157c034909c90770fdc1f88ae0906f167c2cc8a7a905b069467746d78072010c0c744bb8086050a1f4c3e90dae12ea412d09f1e311aee41286bb131d20961ba836f136d20367258f0d04563c9a405cffb0c3e25b23fcc5eb08b11fbe33584588fd705740ac81f48dfb13fc60546f38dfa1bca3f3ceff213e1b4a3f2c9cf13aa1c844dc468d8d1a1dca3f1c57b22f51a365f18a008d131a34344801c8627001418947dd8cd219ac00e46f38de61c14351468b9ada45f429e46878e42304a28ed09f237a3f2a26fc82d0d161a1c26f851d00391a8e351882c8a3b147436247d181461de60ae877883eb028c0fa456182ba158402f818e8f7316642cd8af48f471b2c57a4747837a25ca35fc7a3037a1d1c35f89728f47261c3a3c6bf2125133e28c85b3099d1afe35f875f0d7e1d1a378c1c715d91afe378831d0d7e1e8c0e489d28f47261c35fc6f1063a1afa3cbc01714be1c343a2479580be15923bfc4fb20451de60ac80168e731d1c3af46f18e721bc43afc9870386259a378c0b50de21d7a3bac4f313c918661ff80d10c311d7e39186670e7227a439c89b50e461ce43a887570ebd1d860ac811f03211d7e4fa89bd0ce319c44fb47478bae41ca39cc1c701762bec39187510e711d1600b808523e91ce60e38ac109d62c4a391c6bf0dfe1c6e0e489868dff1afc4e946f1825a147c051801702ba194235fc1c703ba2bb21a7c36d069d1aee1b489908d5f00d441e46ad8a0a)) (q (ReplayFast.packedGroup 6 0x1c7c26d879318922e641fc8c3884e32e941258c570e3a09c4621492f92420bec49781db1263151c2f4492f924204b48a881c7121a1a1434b8fa50af215ec1c783d9080e2e2c35485e91a760ae40cb8651076a425c1aa82b70d3a27dc90e885d0f5a21344d5826d03de0cb436387111e12244c4ce492187b20bec1c78921039e486c0f14921837a1a4c54582fb0e8e473406081db037a24848d682b9152a2344493c1bd14cd24860de891d899206f43c98a94921b1d5c486889b061a229a486c75712191e4e0a9879291e7291c3338aae91bf206440d8859109a237c9058ad715ee14ec57f48df95be2c5429d8b0691bb220457d44e380f6138c69f46a9825a0f8c0d182ed0816078419545e9872245446a5904311be05bc2f446a787062372257c53b15b90bc61c882f10df223cc35486a7026e12bc698871892373e747848a46922b00fc5f148b5a196087432584a28cab432c32a821c91530bb465b8323024122860308d268647069c45a431786460c5a43fcc0d0a762f9243ad0cb18ca195632a8564909f3e2c355462b842618aa339c47b1edd15de7318e1b0a9e395a074c0e701d222a20f0cd1303c1133e1658b2488133af42a78f6c87a7420415882ad1f923f1c3278326839f076c48e81bd039e281c43a8757039e1ce420484cf016216f442783d2899f1d5c40c881b10b22134267853b10fe222451544cf8ea2290a204c0b114710f4e33985da842315dc2d941cf8386073c45381c301620ba20edc1db122a21ec58281bd038e27b410880af151d084658281bd03860ffc0ce83d9147a0e343ab8b9b189e2a3c38e9151025a0fe461e41db922a21ec10884b303b60e341e981bd081224b43a8892088130f4c0e381bd07fe067425981db071a0f6435f875112e60c3409689f713ea26ac38f83f9849609c21e9c4b303b60e341ec84cf07a60b74212840911410f4e3ab84b303b60e34267892d07b21d4452c8ab307a60fe4200859315c10f4e0cd859b04960f4c4408b1110aa1c743b6881d04e1133e0e986bf0966076c18684ce84e3482c1ea868104e122864508b12899f261c559882116210a664c388211565084648a887b123608440e381bd0ea20a64543838d125a278a14cc1bd071a45444978757099e283414c82dd124e0cd43188a94853345440de8a6722a206f454a852110c21ecc06886a5053124be8a88747838e1d1a496c51f025a027405481ed0ef201ec0c64211923624b445380b1042124b60e181c712cd246e48a887b123a24b457d91510eae29643a888830b7e133c48d8b1116260f5c200803d10ba218c3c187f3125e0cd458084f7204524be1c6881d0a5124b657d915103a729640e98986924f14a428380870216248e10d81948c63170427b8630923b229c17480b1039d0ba62eb82e8839f073c50b42e9a0e6261a138c84b10a61f2c3d882e913be09c248dc59f0b32294a486c1c91219245648a8c1903922c1248ac915123a072448d4921950e186454a491b914e246c213891f83ba261a48ec9150392245444d891b83aa296248acaed122a229c48b84271219245e0e389d2922b2bb444d890d837a2a0244dc0b11135240e090832c91373e4c8a88fae90f72e9c060c89b10f603040578ac1037a29aa060cac1037a29ac43d8ac10b8603041c89151025a14a419a8b7316562ef243dcac1038e26d2060cbc30eae0e44060887b120607240de81c7177229a44d880af22a2109c46e8b71175e2ecc2a68ba89207240c43d40c1818224340e481bd038e29a44d880af22a22dc42938bae921b0304481cab903ba07544bc8a49015e454455585271579030606081c90e962eda46ec2ed07c604b4300c601120509d67d2857f025a068c1c683d9080a0bb43598275228921ee06081c9037a2edc1868a6881832ae456181d510f502666ab8099018121ee1868a488e0702c4502439d8a761bbc42f8769073915465bb8bd724162f7a26bccaf16910e762cf819b0a2e0e7426b85508c8f191c38148099032206c42c884d0a7621ec5f2429988020a6415d8a628be3045c29485f08f271bbc29d88090f25235e01d908884133a6417f83031db608247a145b387fe4792132c2eb079a1f5413287bd1b6116262d985888ef7085417981ea84cb1c743e987d50f96213413242638806173c0ce871d0e82197442e82630ef50456040818b022909ae13588d705b60b7415c8b9d178231544688b0a861f1c84365811d061d235e3a8826b84d6307246ac1571b291cd61e8873484d709ac46a8b0a84670d542b14225844a38ac77c82331da509ae5b3826b11ae0b745ce48d797ba235c46e826b121a0ae447b891705b237045cf8b9317422e1c1e88914922f0b7c46b8c1d039a02bc548426b921a245c5ee82db11ee0ae40f88c53187e09ac1258bc09233108c772491791ee1d7248ac5a720ad0036006800902dd08961128227047e38ea112cf23044a399a489c913122a08f41118f20922b3bdc1188ed092273d6477282271e2524363a8890c922324444898231048e38e2489cf21045e3992486c90d11ad24467ac8e5104663c4a487cf251cb123fe021845491bb237447f8b4682cf01a40b3490d983a0704585490b810601f400b48dd86f20dec5e7437787960ddc46e425384a61652484c15b02ae008a239c4730669241e0338194920b0b7453649039a7e) (ReplayFast.packedGroup 6 0x304259815517be15441ea88530f62481c59c443581820c2c0e48435096a06f454581bd0b8606742cd8a931856134c28b8a8e89a7482c425871d227e067a25aca5916221e1c5804435882a2b3a185c30b0162072421a8c3d0182127c0588c39000e1d442e18007016212d41c38c4100aa17c43a144b58162136c3c98c42893f02c45eb4435861602c457d430b8392001c060830b086a127c85781bd15160e4c25a8529010e045c0ca805502ae2a140568142896b170c27b8334893f001c3a881bd09922a545458793151d10d618580c1082b06f4538430b81822b3c52c8b11160a2c0408e805483931d5c003c1c9000e2e220e4c30b0d4e1a5c0e480070182422c1fc8bd1210a2d221cccae707322b8a185c30b000e1bfa185c415146e045c9149209018223bc0e480070d4e0274180807b086a067424f88fd0ef21d2c0ca836706160cd427d8399179a305c5f38b45079a0bac38f840303e23bac18381070ada1eec42c87cb007a1564125869d0dca2ec456d82b0893f127c20a8a37060201ec00388e717d5127e21a84152412001c24f874b1849127e60c8793182510d60038aec883b0f340f8875e83931a9c60580078392001c55943eb87160652003c1c9123e072400340c786d22b72003c0c7000e227a0cfc5e52415001e0e48415146e0c0403d8007013a482406386a70182067a1ccc59b09f610e4147881b0bb615cc2b88434851f1fb44008574833f48a43bc8a37022e134c1f585b90e960654185838b10760d9c1e3819f066a0e645528ad9058e1ebc6c7828e873313ec2eb84390a1a3d8a185ca37023e48a43cb419f878e2b4c5658a9b0b820b1c20c87d30fae21643f984e10efe1c52063c19f0d4e10540608007039217a40638309825e1dcc01f809d0d1a1de420e40c795fa2b2457a80c710a21efc55186cb078e0b1c0f8837506120e6429b419f83921a9c2f486a701822b2420a8007146e045c180807b02ba067a147c30b0341067e1e3819506ce0e2c5518ad7058e07c417588cd0341001e0e481dd033e001c3a5849f13120a3c4bb449f882a127c0608007033e12d43a581a902e62c4444084c90d020da445c826e896b1d2c2938ad0893f072458280070e961a9c34b819f0b7a1ee406088b716222c044408acf0e3a1b2c3408517109621444018ded096906861f8907a833f1a9c57d400783ba001c38d417387162392063d20b02e61e8c5644007839210543538007241202a404e8b1111ba212c42c81c915f62c4c582878f09c214ec56086e5084e2b72003c1c90d4e001c46e88550fe6031a003c1c90d4e105400380c78f72127c57d40079602206c3f688190fea216451b8301008e1ee45848afb162623d458284a709e6031c38f84e10dc2171427386e70cfe067c0d0800683e736c437481f289ef13dc3a1475f86d636c238ac6e514be0cd235ac4cd0a7d1aa61d18d928d4f1aa4353891715da1aa635381c9123d1a9e05884148cc72b4c58188e1155118c6086814285e7055c17945f984960aec38a44e386ea17e224fc5bf1405113e0608ace884f0e2c67c840b11aa005a20ac415076b07241da4415950206f41da420984123cb21a2c2eb06d20d121fcc681184504ce099844f0a850ba63188a82839f0f140e742718d4a26d20f1c11700a5073e1b487d8838726f4060c0c10b3209c445381cf0d7202c40f181d90386260a0f1ca11038e258a0e7c2710bae281417d81cf07b20ba40f142718182165c7d285990b3e09c434980c10b2e3e945068757106d09c60e4869314a5030613880c11f26030445380c104e202c424f4255a3aa2a1a060c0c104aa02a404e812d07c60e44271922084ab095413883b594b2075457642bf801a39247cc80c4818309c412a82fb07f20c348a885e9084e0bc406081db0b7a0afc40d83b50bb50afe3d6884d12ee077457782bf155d0bc68a88d4b208604b41c886a905e210522f4cae503ba2602213c3f9061a09c42eb875c876b198c0ee86b4868f0d1c29d439d90b20e3629d84da853322fc21182a884e30bec13881cf07b20a64174c38f24350a66138825505d109c6138872d04aa0bec14c91cd03b6151c2de838d22a21a9c3a884f515660cd446f911b0bb50e3614c91cd04e20f6412a8751071a0e741ea8a5916260ed442e8783109a246c363881d06550ed629080c0873b0954559438d85321a4c3a882fb239a076c2de825514b22c4c580839d15b90a66138825507f245441c680c105322bea1c6c3f90ea245440968fa50af215ec138872d071a0f6412a84070d5217a469d81970ca20ed484b8355056e1a7458984db11ba17041fe916887f309540e9427184aa1d5c5884255884e0fe4138889b03921d7c60585c304aa30aa3afc27103922e22213c271121a072461143f9839206f454082718ea224340e481c304e20fe444d8427144228bc2938a34884f0fe435c8271113624340e4875f12421a9c21388091706301460a8be70a9a303a404c3f9121a09c43af8921084e1a9c44d81c90b8624bc499893510121e4c2ed84f317c924d62938c0692672dec3c98b84925f2fb43c98c1a9243226c0e481c713aa273429389a68ebf226c0e48c27171a149c60643f9839206f45408271838e0bec1ec838f04e2073c90d875e84e32434490838f0d720f640ce82fb025a454449791cd0d4e03040ed83ff04e2))) (q (q (ReplayFast.packedGroup 6 0x74e0d48898838f00f40d481d2800f001c0e38897140d071e00381c683b30dac34a41c7868e1ce2003c007007a074a003c00701760c8c0ec8309038e0f3c0e380071fca2c042ce803d000e1afc33285bd0bb6206442c844f038e09a4567827509a62c4a184c3090646076400380bb007a278c00380bb04d200f43ba8fe50d7e19942de859d13d2261c28b819d0f260e64210430983b2001c7f284b7064600f435f86650b7a16742ed881910b20c2420e838c896f00f400386bf0cca113c4f443998e3a1c8436588ba86471bc401e89d283b3138419183991526076452085c1000e3f9405d8c3b184612dc27c88af0bb50e663ab84e106462a040ec8a33146e045c91481c701c617040038fe5023e02ec35f80a30dfa1994782826915ca0e642ed881910b22a341c581c289c313844b9803d11311386270834713e913863ab834713a50c8e1348c570eae0c8a269c53b099112de18e8006896b0da40e44309807a0c22191c26918490c264fb82698ea2175c134803d0e060c22134c7510e4507f61f08383064609a41769145196e07f2227c5bd0e8510fe1658ab2887727a41658b98886b2a2c4768a868843136c20ec275137908460ce8210882b26a40f88996879f13fc57d43b59d563aa41168eae875b0704611415782ae44621a3c0b106110c8621f8052861300f445341d5858e23620dec191032a01ec05e403d83aa1d4401e81bd06122c4a187c78307ae06aa184c00703aa0b741ed8309007a167c3a885bf072610941f784e1061612dc3a0430b91062b02079c67901e507560ea81bd0079075657681d50079034e205825105b20bcc06982ad0426008a069c0d501a6021c05e82f31146112c2c58543094a057c90687070fc50c2627980b315f50ba63528bb4856b129c27441f9870607e2029c3c505823e8a01ec007015e001c15a805309920f6c16e87510726486c52c8425075a00f453882eb152a298c1b58df7151e014c26483db0726486c5358a63041a29c41b582171e1d00f601e86d5123a2a2a15ac007015e0ed454042a18dde0d1a134c3831151077e1e7830e83b7171c45941c98b460a820d0c1d32065048e1e281a0818302c4184405587ba486a029c3db120900f617d81da800f014c00381bd1565001e0298007007a199c533405380a606f402981c7007a001c02a866712e5015602a826903920f54003803d0cce03043ab808707260654294812303be22340a38053056a4754905865d10961a743c48859075e14840648a6b080e0b6c7f784e0856b001c01e8667150d09a601e80070cce2a520efc507088a127403481ea81830304003803d0cce074a0e4c007007a199c3ab8a928183001c3a880c1037a014a060c007007a199c531803d018217cc0608007007a199c0e48a7103be1c2c1c981f11dc21c441b58ef309920c0c2028e8d04d20e94210835f1dae06141208e2484d3199c549859d152a13841748a6a83bf001c01e866700a603045388a95072607c42fc8a6b05b6426a029c007007a199c02981d2838702147cb801680a7014c02ac751000d014e2278aa7000e014c56080c10726236c0f880df11063bc2029c44f154e001c0e482db16262c44060839311b607c42e08ed71dc20904121836b1c4a3bb456e808701021c2c0ef842701422bea01ec053007a01540e389aa80ab00f40298055000e1d441ee83930162486c5ca8ba50c322dca02ac03d124e014e559803d807a071c0298b00807b014c01e89e880a709a418581c900a600f415a81c7000e0e4c2e1819d0182070c02a89ed0ec20c8434b8685211642144cd40558b32145c02a8743022e134c20e42b584d2072401e81c713e909a6003830b007a113c21a872110a61ec442887bf0d96261c3a88b1304d20e5c5604269879a0e4c1ee84070c862a9c15c81f119c22bec2db8f8d022e0ad41344321816e02943a24053807a0c2c0e480070ea216640608335082a0c840e38501086a1b2c390874310a215c42e0880300a614b408b8439223a16dc57f443583922c42190c0c1000e1d4420a906313ea0c843a1441da26e278a20acacf038e26f2185c03d03a71d1c0e942f985f20d22125c923032d077e4488c2a80c7018c45a403d807a001c1c981c903be02c427381a90182422c2c982170616067420a83cd083a1c7421a8b2f16c62d041ff824b20621c8221ac1f11dc20dac264441d96d607c4770836b09b5105634b81551ea63bbc78e822316710c2e5678aa703e23b841b58adc83bf00f40ef88fd0da63bfc043909e83bf0c2c0ef81c9082a06f45314415837a2a4c54584c90d961c847e7841c8617077c0e4803d000e10542c9830a882b0e4c203921b074a4a6c185ca59154e0f340f88b1116022b741b5830e83bf030420a844e833f0e4c0ca403d800e1d4401e85c3096a10d40e4830b09661a5c2cd80070182139c0cf86811856077c845908516c5077e90588530f621a040ce83cd09a6145c5df920716c9067e00381c9086a139c01e85c3096a0f341858c57189e31245e1879309b62dac0f8819f0efe30c404388e6833f206c3d688bc807b12d421a81c90616001c3a881a90b36038c20981711612139c588920b10962c4c58288f516022b0442c851703be100439f803d033e1e4437386ed0d4210ec31f44b58616072421a800709ce12d443d44e787ba13861c9921a896b) (ReplayFast.packedGroup 6 0x18400182510256342445083ef0d3a082217fc2130b8e1d0442f87c30fb6136a147c9c911d22622109c157099212d4625420981fe3f943aa874f184a171c3a0885d109a024c3f241e3839e136a0d6c1ad18ae070e0e28662835b272c35d89f9039227aa0abc9f9038a2c52095c00301fe1d5414785c702560e2c0978197006606440a381b10786078c2d88fe504ae102c0d482e71a9e1a740ab83f70e8221943b781ad038a2a5c86c8aa6835b0b9c34b868521ee08220abcc2313a60cfc90e88630f1a03341d7412b8716000c09580bb016e055c17381ad143a092a0d6c38b070e0f3a0abc0ff02560e2c0528156829f2174426872113d104ae07f87550e9e16c4001814f035a095c173812b1c2a41d2095c38b08160e1c15682b31f923f1c84c86e30e320d640c88195025602320d6c14f0a1e0a3c2e380ff0eaa0e2c001840b0a8e0944010821302b633e40ca86e50e161fec42d805905720adc34e873d10ba2194426876f035a0f141fb841906ea0cd402b8aa6835b1a1c57780571805053e07f85b100060e2c0e182570eaa0a3c2e3840b0e9e151c0d190431a96418484582e71a9e0ab41e9869d1f9219dc7e3814f0a461b8c39585950bba06b417f83f70e82217442681c511b90bfe17f8c2307a20d0432e85a318250d065728879155d0bfe61190a70e42212c42c921d15d906b6001840b05ce0ab434b85c70a8e068c34289d307ee1d0442e884d05fe06b41a983510dee105439089f485ff065c3d08e6b060a0bfc7ad41c3804202d4051801503850a3e07f83410716000c14780a502ae0b9c1e7815b1bc20e1a1e7c0b7085a023408f8196870f102c1098847196d055e05b841f0386160c08f8156851f03fc1a087550e9e27dc62b828f038a30921a3d08b05ce315c1478347038a0c8a1a3c9d7135a138c4cf43418716000c3a78547004202ec05a80a3002a056c67c81c3032a287438587fb0a1e30941a081c516250d064c5805713c1033e41d8ae1156a0b2c067433f91e621e45724323971a21e4606428f9316221457f40ff800e2f7400380ff000600f42038667051e422c1a383930ea2190c19f83410b6e447408b832309b60dac0e48c468647001c1e88b3f16c20c8c5b44341800e0ae439686971b820d040f88ce712320dac5f94341800e2cfc5b4854d16b50cfe00383d116fa2e5c5d083238d96168c108428f80060c7401e40ff800600f42a38661070e422c1a3828f04e207c419185b7016e029488e8427023e1c2c31581c312da144407f4323800e1cb4397869721090a3e0038661173909961fd8d87068104e60038b9c819f0f4420c85670ade0992065c84b0f12152a01ec0070646071a001c00323de00f45d380030eb60cfc00191ef007a0f3c06780bb019604e42758ac88273071409d8bc4819f0f3c19f8139000647bc01e80cf038a0e5c55640cfa3de2dd441080cf1795032e1c583cf067e10042e38139000616c48f7803d07ce008405d80b51fca028c7c6801502b6070c08b8763032a31f402e83610dca032c5648acb158e169c21c84fd0e7e0a3c42e40cb819607145e68bcb08422f221e7c00323de00f44de433f80061d3c8f7803d17c104e6001875b0272000c8f7803d067d0d6e0e28ace867f1d5456881c517a504e600191ef007a1d544df4003883a000c09c8751035212dc0e980071616132406588128657001c629421199461cc209cc03d0006138425b83e322a206c409c821104eb07141844211800e0cfc5758c091822054c2e48517042104e618683ce800700f400184e1013309d44714003800e00f427083e3025a04e4195835b0d8e0f3c04c800322a210340e2845f95f213ac587440d800e00f4270813907c604b419586c706b60f3c04c80031f4a165c8a88aeb1842117c6044003800e27444f989e70796168c001873081330f8c096838b05da45140d1840d22a202621e7c007161a0f3c26944e1800e2f72269c007183e0c345e743cf838a27c2138c00716cd01d62388074807b09c401e83cf09a60c247f28fd715821d3c7f2898716262acc0e7882115ba078c57d44d384e22b0401e83cf04e2134c029c053154d134e3ea884d0e422c02184c007161509c601e81c5136a134c1e7803d06123f9420982e3131a04bc0e2874f0e5a151c27081e313ee0af413841e3825e078a270c2fb0d2e1a14821897b1a9639d40d98eb502de0e2c0cb80330411078e1c581e289a700f40e289b509a627a433883ce89a7001c3a789ee897314dc58141e385e612e40c8403d83c61d6c5da81e30eb62bb40f1875b09a6032c0f183cf0e5a1d3c270898d05c630945c480cf0d2e00f460544e19fca02ec6128c131816168c22f44d383c611063ad89d283c7001c58580071782001c0f186671839078e1e784b7038e09a41ff80cb0b92145c390884b0f1206d40a381e3088112de00389ee884310e473c43cf83ba0f3c210844f838a2c42210c3cf13e910760038bc0879f1d541a343998e9e2c4a1a3c00703ba0c8e5858309800e07144f74271827626920eec1dd0eb6001c0ee875718a509a60038c46819f02ec4c682e30e76037406f82e91cee033c4be873b01be26c4138921883bb071c3aa8c22821f043c82e41d3800e31520e3c007183900f61fc897b1ce9001e01e8877000d00f600381dd007a1c6a003c1c703a6001a0e3c1c7000d)) (q (ReplayFast.packedGroup 6 0xbcc34d81bd0b06056c2c4419f84be2a1c34b91d51ea60dd4531400b833e002c86341ada21211a48858e6f031d002e0cf800b016606b2005c755001506b60dd8ab28017067c00580d383762c4a005c19f036206b42e3871f0792066c0dd8b1115662bec2d4800b15ba0da417586ef039e14ec1088d7110ba217c3638b010f7a1f0c2d58343154e088418384a7022e18943be400b954e0dd41c582d90016142c57988c91a45002e57d84a7154e0dd416c8b110b52171c38f819b0016212c42c85c50f9e3edc580854901a623247a5400b96221c840058b00836306b40dd805395821484432876f00a506b60dd8ace833f2a3c52c8755033e02cc533419f94e2067c5498a870b4e067454a8a6711d213241c581ad00170bcc0d8800b001202040f341b185b2228c1c38022835b1c7454584350a05067e5438a9314d62a5407fc5a70e3a17240ce84a70a42217443088630efa1dac3c680fe82af16a49058681094e214c42a87f10eda13048ec81aa829b019489940ff8b8e16cc35280d109d902d658081bb1515028e0a680030cca033c2e885b10e9e029402581e5137a02d4051841f0fce20ec4fb84db06d20bac4c389e90a6e07242d182b9131a098c08b869d0d523e3205ac0cf0b62000c332908d09de02d405289bd029a174428780ff13c627a425386cb141d054647e848f1dfd053605a80a513e9033e00380a513dd02d60528755096d029602580cf1712033c576819f0006199405181ad0ba2107c3f3874f019e055c0ce8bd1079a308c38e8c250806136c17580cd182624ac3658721109621443c488590f961efc1d78559243a09341278151029a0cec31c81f2814704bc5008519036234b405a83a5014a028c0c4921f0b121c243ca41ad819e071a0cfc04b033e033c6118c0b10f22e220cfc0cf02af1d540e340cf8096000c33282750ba216c43aa908d0e9e06a40ab841f0fce033c0e2843f038a20ec2278acf160210ac26440cf8a32033a0abc04b04ea1d540e28ab3162221e457d40ff8096000c33281a3140206c43b9844b0756407429940b7825e28043b98915016b02dc0c780a50ef1028e2da812f0a3200d43468761032205742164093899a46ca02bc90f00ae3dec2408f6480af1214722404b80421d6c010831d000619941c987610ea202d405d80930a26028c0fa87791be603fc0cf84b70e16017c02580570669024e1c98092829f047c0ac818e812702d43b080a30e8900860018665017602d401080030cca024c37c86f30eb9032e13c85588127000c3328093029e032c3ae412b816a0f9c7c687d10fc503fe3bc80170e8a15940ca846508d5032e07f87eb146e1594139811f03ea04ac065414f8006199404980ff04a202d41f385d5081e219c3e8856281ff02d438080a3084d024e001866501261bcc37c80b501761d74010c5b1211a008400980150f2e143a049c0dd0006199405a83e701461de42b287e31f1a03fc52f805f0006199405d850f05ca423404984b682570574032856481ff047c0fa40cb8b720fa400a846500d603fc14680cb09bd03fe2dc825107d21c941f381a31f923fb435182f9054a3592065c6d10e6e1ff400e404b800e117c55f40038006032c079804b126103ce07980cb23de03fc00182f10eb903ce07f80cb0722000c8f7812d034628647d280b50af215f42bf875d04a2103c1a689fb05261d2413f80f281ff0c34065c0ff0eb604ac065835b137904ae5e880cb81fe1d6c06540cf8b6204bc35a40cb825603fc3a785b10eaa06b405d80cb025e053c36387130322051c0678157068a136a0abc0ff0e9e04ac3aa81ad0176032c0d883c30b6204bc0a786c70e2606440cb805b085a146c1d581a30a7e13442dd80cf028e308c26d86ef0a76084442f856b0ed2154a067cc2502ae136c1b489f7038a033a0a7d0d70a86160c26685e0819703fc0d680bb0eaa04ac3a780cb03860d0405d814f051d070e10480fe8197032c41d815713ee136c36c8369038a12e2065cbef184e305c4eb8af101961c820d6c12b01fe16c400181ad0e26076412b82e7038604bc0d885430746352c01f90751a09070e07f81d90eaa04ac3a781c303c60cfc1a0814e83c703fc3a7812b0eaa07640f141c3984a315c41d89f703860b345b641d9835a0d9c07f8755025616c41f38fe51f1a045c10981d9067e053c26d81c503922c020a7c14f0719084e07f85b107ce3e3408b8fe5035a0d9c3aa812b0e9e315c26d81c9189506b607f87550256151c0d683230426076414782ff022e0d04342834706d2073c0e4843a868f1cd44e2428f851e0d0626d81c5087e073a191c12f05ff352c0c8904302dd084e07f81ad0eaa1d3c1a341e383c6308c1098fc50d0d084e29d8b8910fe21e44e041e3984e0c8c4eb41ad81fe1d54095874f0b62000c1f380211fca3e3408b81ad00ba016417f883b04260d0434e82b10572078a1a0c5c70e822174426833f0e42053c0e28b00867f113c14742138352084a17fc0ff1fca08263aa812b0e9e30940ecc1d90d0e0e7442541ad81fe3f942d883e71f1a045c01080030eaa04ac3a7819504120bfc15c81e3107606b217fc83b028e06a4450869d05fd082607f8021032a019c7f2875502561d3c0d48c25041209ec0ec83d1067e169c2648c130d96084219fc2a9168507665f68b4b03b22bba104c0ff0042) (ReplayFast.packedGroup 6 0xe3485e82c181a60f1420c87d5109a0b021c6ca9314d613247058a8a870f265457943598f3e465400a8009032a063c1c8814281ff2ed457683871831014e1ac813504d6014c09782d905ba03fc0d88bb518322bb43a7838b070f309409d8bea852b06c45a440ff86b2014c0c3813504d6174428c81fe80a7040c1ac813504d606540a3812f05b20b7407f84ef0a121d3c0a280d3052a0fcc1c3805316250e1e1ba85cf06b61a9493d437583762a521adc74110c606ec3c685b314d50a566128bb515da1a942e584a701a21e2c2d940ff86b204d4135874f0206065409782dd211e06c43aa8c2312120b6416e80b3052a2bb460c8c2501fe2ed21acc35b06b1094e1dd825286b716ac1ad435986b20d6e13581031ffd0d66081819706b2160c2364359820e1a6a195c74f05e7034c5768c2517d61a5460c42c181a61c8405a42bd8afa445a14acae5181a2ebc603813b17c909e63f1908c84db02bc16e833a83df07140dc8a8083b7076c0e081b7028a07bc5408c190d72304c136872d03b909b60e081bf0146071c0db8a81015e2e242d88c2307f2482c42987f104da13bc28584bd08723002136d08d038d07be0df80a3036e1d6c0cf80af0ea2074c1ec838f2436051410c85a7061e0be409c83d506b1076e0df80a3038206dc0a281ef07b209b40cf830f04321ae4134838f0ea2486c0e9841d03b609d4443827105f204e41ea920b10a61ec4903426d8eb607be2e4819d15021ae40578c131712145c2d081dd0e3a130a0a2c26d0183030418681c115f5030613c80c101a647bc0f7814481832bec136841304f207140a280a3015e2e540608c3d0b921d3c6218295188223a415e8bf5177a05cc205838b18721c8442588591f6e1b9446a8cf903d90a563aa8278818309e40608755188103061368413028a071405180af172a0fd414a8bf506d2030461c8537058e2d7214ac27904da07140518413028a16c4846850b0fcd09b660581ef8eb609e207ec3c9061203f4560902f0fa621643a786dc81fb0c241cc81cd142e09b41e483f708321f4c42c85a9241e19ec2b386c7039a285c1c881d10352104c81a872d06120b641a280fd138614242dd886d1f6e187c37a40fd81fa073450b83910b520f24184874f16260fdc20c87d50f0609b43f081ee84db0e4479440fd839a285c0e881a9082640d41e483090d8e3e74425885710b21dbc07e841907ee0e6207ecaa707220c2415c88b905822b0407e874f15ba09b4589853b160909b6055851f11d508ce8f780b106190866187832a8147261c10c903513a609b44b3823305f6012c05189aa84db12dc0e084408467034c25b8219046647bc81a42338432274c0e0896684331d6c25b41db8a2e076a0f0cab303c2299c10c81bb171108663ad813883c304e45cd85c9033a1d3c5d2871f03c2289400191ef01a61d6c5c4875511d22e8c26d81731732145c2d1872110961f3c25380b11729078609c81c10eb62e220e4c0f70495058e63289070439047e3ab841d05ae09b4138813903c241c421182db05ae0ae414982ff01a60cac6738279039209d40d082db000616dc332911d023e058c21641c986560dac0d086670b6e09a488e81170391078683882db05ae0a4c0f082f922a206820f7c81d065907868388293084607bc16d82d7043207840d091511f4a0a5400182f90d2e15ec2bc87110e0a1994119891284db09b420e41e1880e0f6417681e1065107be16b81ef211509b616d84b683df0b6c25b875705b60b5c15c81a103de04e419586b919ce09b48a8907284db0f5417c82f304da168c90b4359800e19721a9c5eb1a1d0d367f6884e868f2e944478c42868b229457d425584aa299a1a1c893001a132a1a0c2ed025a02bc1f18600867f06c41ca433b8612067c0dd81c6864f21a487f41df86d6077a08ac18902290c8e7bd8f6f08e63d9218ec3cb241d099624b803908ad034e56780d314e206ec1328bd0800f001c6cc426b800e09aa187c00711ed0c3600384be85ff001c6eb42f9800e3702179c007186d0bc60038c4c854b001c5664293800e28fa147c00714dd09e60038c3e84eb001c5fd41c3800e30ba069c1c301a628a20e1c00717ba07040e140d3800e2f74567875b01a50996003875b17b9070e3ad8bd081a7001c5ee874f17c21d545ef8265015e034c5bb8173018202c45e381c317b509960038bdd014a26f2069c00717ba1d545ef8bd90b4616c438e819d015e09942e88bdb01a6212c058855081a7034c24f4265800e2f745ef85a3138617845eb855102aa13bc28584a710a62f543f88634844f3a8c74982271d19098e7708f51044e3c3a12bc007097e093e0e681b715d90936540821383822962052c5b11f4a0292108c5d1083d082619382b283e71ca4395801c83cf074453141e5800e383a0f1c5a9061d076600386970eae1d5447b82e6839f16c43d3415382a61e243e082648363001c0ab88d2833f001c54841578e9e002e3aa800a81a723b45ec400b8016067c069800b033e431c0dd85c70e3e0f1c12f8b11159e055c0d88add1172073a0d8c0a103622a9c58081f106ea077a0abcb110b52066c12f8afb11ba1e1c253885516021f342d5851502ad070e2a68bd6833f2a540cf8a8e83630e2c0d8419f94b20fdc5388a9311d213241c5819f0142298c1ba81b1058e14dc54541b18a12)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1238292807b001c14980d3007a033c051403da0e6001e0038393007a001c1c9833b000e09c41c880d30726071c00f8275015e04e416380c11f4e048a003c09901e6107408f8119053a03440518055038e001c184840f04d61c9c0dd819f034604b41f1892d031a02740338342823f026406881030145046602a809901a2028c138833b00820c3c05882f90d2e38a4461891081e7015406880a30132010414282de81a3001c3a880d08133015404c80d183ca0c2204cc0a300aa0cec04c80d3061e01540e380af0d7202c4134814505f21a5c05484f50386114c21c8f33082e3d1a04cc055038e08641e5871d003e09d41f8800705d60da404c819f015e04e4060884b10a2215c3df876f0246193420e840f061206743e5824904c2054c36386cb05e22804134409983520cea02ac751000f001c17880550006068202ac2fd0432001c178801f04ea074c29d885d0f06213404c841d239a0154069886b033e16a47ce830903560c0c34a4099800e0bc40e9801f04ea04ec184400781320c3c003875c8183086490580b10181001e0e98007083a026418485cf003e09d41fe91cd023e101c02a921b20320e9c068884b0f1221643a0869d23a20abc0648df3075e051c32a40d18432067c2d480d3061e1ccc7ce872105f21b1c13480a102661de40de4099800e10740518309038a071c08f84070c860682003c00701a20c22003c007013204e415d82708133001c04c81d30a422174431878d0612074c1d7814704320644057811703c6067a04cc0a3058609c2003c1d3000e0c242e7809907ca068409c804b1f4a04b43b0857b0af215840fa409983a6173c142801f04ea48741f2886110c604e43d9878d00820a5c1d780df066e3cba003c285000d007e04c8293049e026483980a3043203cc06983d104d60a4c1af84050ea2007c32181d3083a067c08c85a90a4221743c181aa81e7026414980cf861206dc0ed80b1033d0266067819b03420264079826d0cdd066e1af834106120cec190838111121d4420e82b9027223440e940cf81a6033c135819b015e1acc0e3830907ea04e410c817304d2168c1e8830f01620be40ea827085fb0c3c3ae419b81a6033c10c83d10e3a067c0cd85a9067622243a8801f0272074c20e84010a4221743c1884d1b923e7417e81aa819f033c3a881d30342033c05186b30096047c1cb8138819f033c051435f86be0e2412741e5838a071a067c0cf03c90d7e1c5829284db04b40af8650822b01ec08a42578952095c1368e5681972a9c5b68b6301962daa1a4c2ad11f60ac2190c75b003d0b6e0f98348854f021c0e4810a803f0b6c45688ab054e0e2400f835f05260c840cf435f91b60bfc7704321836e0c2200fc2db080e0d9c21283c30c86086400f86e5054e1bec06981d30612156442e819f109a1e0c2d48f9d060606aa152c7f70f5208ac3f4428f83e2376a00fc38905b6102c32182a724360e941ed835f21160c843ad821511ae09c400f8293051e07c41bc8e8b0232067a147c2a5036e0a3a190c75b06410d6e0a28b250d022daa190d21b07be0f6c34b82f9054e422c17f8eee85d316c42ae88c085bb3ab4770817b1c490b6675d8f4b02f6395a160c0411f850ad68e08aa684db11e472d4257890a19ca127c1c7048f07041844041849e010205ac0b5048e2942127c2dd049b02bc07e4247839a2b92117c2e9184904767aa81791d85014e029811c844f15ec8b64225844e05fc131421784ae014c5404041808202cc18642139e2e3c7c2a78eb0841b3d5c2498f4a836b06ec50b411d849e2a0207ec24f0499031e0bc81831c3902d60e081b714f1014e18681cd0425010605782d905ba49f4020826d015e014c08182d905ba0ae405a80c7032e06540868e6f0045031e285875501a60d9c1c587170e26128c25291831ada031c21e838d05820c82063cc2318262d243658224816b040c1368391032a051c3a780af05ba031c05a839c818f2bb461283ff0b9a03440da86a518b502d61368755015e42fc16c843d020609b41c88195028e1d3c05780b50b9a06ec54a86a506b502d615c8103072206540578a5901fa0dbc4848adc80830b6408180530166051416e80b51826300421c80af15022ed45a48041042e23f45f5820d018e091c06940c7823a3a4c3b18f1480830b6408180530166051416e80b5182616846008439015e2a045da8b491832145c576824701a6047429787ff0f82031c0cb8195021a050c02087631dce395411d8f44818f0ffc1b3838b17d608346df40b5815e014c05a82b500a6031c081826d0166051415c81bb15e62a9c3aa822f16220d9c07e42b5818e040c02980b3028a02bc5418a63048f0e44117c4b3087246cc7a28e55045e091c11d8f151eca440477340c7815e014c05a82d90572040c029826d015e06c4063918308b617444e1814501a60e1c21e8399056a423402b85af08a61d8c36b819702be0d9c1c6853721790ad621e80d3078a13bc1d58367083214dc3e987f50642296453585cd01a20ad2190c1bb154e2b0458883210e9a2c4a1d5c197032a04340a1804112da0e763138aa687330b6415c810300a609b40578359018f06c42e889c3028a034c1c38399202a1d5447e838d0e9e1c5c05a81bb01be10e418580c71e910e660698387087a401422987630dae065c0af83670eaa) (ReplayFast.packedGroup 6 0x4240ca81b702ba0a940b1829f219603c414e83550bee17ac302864b0e3216342c783170dc50a960038109036e01043aa8697054a0924174830184aa38a2152c10900821a5c15282e9828e209a15fc007020e1e7210ec30d000e010409c81030e9e06540db82bf0466422c18080670206010410e80410d2e051c71482ae859b1a5c1ce8229064608f47a942af89b6034c5538b4916ca23a45b642a5922209560df8229868a06ec12a41e1832a06dc02b810d0975077684681e083af051c13441d58bda113425841cb828e03f20dfc147008206d65c483f9028905d61e483c714cd05ae07b81dc81eb3a940bf8f5281df0a9437586cc81cf001c3ad806f000e1d6c18680e70162281a073c1b5146501be83780a280c3390c1498f3080b30e8c862401980de071c00c80070a0a05ac1864019800e071c071801900b2022470a81c700c20062066c0cd01de10247c140cd9d0a39a42a78e7a80b3006402c81c700c3038c6b4806118da19bc0ba80cd066a0524734406181c601bc0e3801900c2039c02d82270851039e0e380e3193d01862318c9e8033038c07380190ba206fc07a82270e1a018483040f581ce03d40ee81a0837f071c0ba401981ea00620baca1f059a28ca00cc2b900de039c0e3801900c60e540df8169059a1a0c519831b02e906fe0e38a1f02d706fc19a401981ce071c03782b901ea018c1148a1f034222540b580190ee103c67f4865480df0cec1a0835f01e2071c1ca800703aa0cec1af80e7069e0c3403780e301ea075c0e591b31ca6025c15785b107c64234174866f118a3862157ca7b031a29e20eac00706760d7c0e3834103aa0e5407841d58676071c1a7830d00de0d0472686df05f616ac292835f069e038c7d481d5211a19ba0eac35f038e0d3c186806f06760db472c82af03ee097c0ea436d85723fe404a90cb21521c3c2bb41f79cc2389430b81f70f363fdc420882b0d9e179c35b865f1cc61c3c72d435f869e43aa078c0f101ea392a1a7c1e7038e0d2e05d90208683071c1a08a3306820d0c1a08b4886870dcc5f54341838e0b3450f82cd06e22d0219dc0e3038e024219acaed059a2a9a065c0cb01a50c8673e8e7b25423a02189ce791cf60a2c74040cd862603345764313859a0334553430f80061992164c09b061d09861898142838f001c3ad81c683cf079c16682c91711079e2678b48838f071c0f380a5814a001a0e3c1ef014a071a0f3c2cd03cd07be0f7826103a22962187c4c50961084610880068613107c00343078a16001a181d10b0c1e042a17fc31d0b46070458042f18ba216ac28c8f910a7e18a43898705036e1b2417842fd907a3fc217cc5d313850bd631d8491225d0bc622a8823006a06da0a9c40b02a50b963f7858a85bf0f5c1ea8a6685a31ac44148c5e80e7102c039415787260082042c1a7034a0212010c02105a2055c52c81c515010b3e1678a4485a300840ab81d104c1055e0ab80a2859f25ac0e28a60837306e40dd8992831300e40c4845285973dd47c084731ed506262d586da82af001c1c5809900420e440c4815703170d9c17941898312001c043810501b7174411380db04f1008600381890066045400180210cde084469b91fc822b062c2d88f8d074a041404e8227022900860038033004206240018d4b0cde02348fe848f0f39070e0e180a2847308e43e242c58552480a161c471088501de23880768577120c19a42af89fa0cd2154c4f106690a9e2408334854311f419a429788f60cd2149c47706690a2e23a8334850f121419a4253877a094a052c0e3014907a60ce81e884cb187c1324275815623aa138c0090ad109b68858fdd00ad09ae0e08c18834306847a6426985be01041724261950206e457642578eb619a4335850b0e161c440438717003e010416f82270e9e1aac00e82f50d8a22d407c828c849f142c04381950a52046425282cf11f10186030839e8493188449240e584ce184c14582d10f6e1ed441a86b101c9091e282800682cb04340b2870120f90876154835a80df01bc19a406b800e18b4022806b213e121c32b8fdf043341ac84641f58b5a001a0f2c00703c7195c03585d11fbd077610d877083870b340e141d583aa2c841658b4283ab0b241668b8083a7408481541c385862ed20dec8a3056106de0cb8771061904460888113035104ce6a981328353063c09941779d8605dc72f417b9c8605ec75941a190e2396202bc057094a0cd20cfc755061d06762d780068233128c08c419ba00a0cd20c6c4390669054e4fd81fc828f1d6c003413b8a3241fa09cc755000d004e2348013002a1e62099c767061904b657481b714f9008605791ef0041048e3ce8006823f423400340c18ba2089c1aa40558696019c10e80c100aa42a423086570233095c19a40f3844e001a068c5e1000d030602a834b01820d54067c5d1000d03061a580670312044c0b24055a102015404cc74f000d01568548099094601541a5820b028e0d9c6168bf1054230ca04cc34b031205a202ad0a9069611c41628256807b32cc143867d03660ed200fc50b054d001e02a841303ba00f404c8139079a007c13a830900aa001c149836d05d60bec1a7826920e606dc051819f01620f742da8f8d028a045c90588510f7e0bfc1834099800e02640038293061202bc0db819e813341cc0514055838e)) (q (ReplayFast.packedGroup 6 0x74c186413184a21474156412d801606f2025d1ef0095011e16c804703420a5c093c1791c99048679885811e69046e051800723de41ba009c0130bee119a08ac1e70145042679481831c85006600c80a2820f3df47b384731ee1040e85080068203142400340f9838a06d2078c3a323b5031e7268f4505263d2a060cf631cb20a4c7b6406180c23cd2021c5df0c050036582800d0eb609aa006c74f015e08cc51e8b9b01a61d54627800d02e602c43338bf9028a30641b48681241609bc16382ae801b28f43aa8c4f188a168c11980d30d9602bc5cd83cd0e9e3144005875b18320fdc39888530fe200342858087003e042c47383670e261c5c5b2908b00c608e42b3400d8b4602c40a28681031a0b12005c043001a002c06081c116090306006814700863062056c12d0382073452a407385d2308a021c0070ba201cc08384d480832d240e08aa6801b0034020804303b6002a023cebb1d7a0a5c70d4043816201ca020c00b001a04e40e0814900e6011c0568041000e151c00581030086142c760910908ba3dc2021c1711d8239740c1817d1ea63a9438b8127008502b605881be808301040588696808f034c0a3800b001a04e41d680470236002a039c1cb0015011e0a38c12801b011c0068a590e5a02b40058041057201cc058834501820fdc06983770289030604c8b12815b051c5768139001a02b406082ed1622296409c8041000e02c435c81cf07c60d145808117020e040c28b85a31b9e214440185310a5e1b1c21b83291186015a060c0ad0272151c0058171008205a40608a5b15be02c41b8814b068a1a5c75c40c18a8e002c0b881690272010400382b914b216c405886b9068a1a5c58081070206168c8fd883b018e0c72056c00b05720d9c1c28047079602b435c8099149623c452e40ad8272002c020800705722964058874f068a20ec17f404782722c42021c167023100360058147039a2bb2005c0e7000e002c284804105f20af40068233008e040c02180f90142075c17a8391027206540cb8215022e0484034806702321c444949047056e1a740608403243a217443287830ede02b402082b9099204040788a628203051c54040f182ea20e2060c14706ea3092056c14700820bbc0dd81ab0b52308a023c0410d25010e003850905f216b48468147008202b4050804300e605d41348b051ffe045c52c8b13008e1e043858859084e12ba039c14715d9010e003850900820af42d6908d154e046484082f5072225b2006c00b0162003404380070a1216b48468043088a001c00680870b5a14248468271028e06c417c8073042a030438b8631032d03060d88147010e0464034816f021a062c2944073832a0d9c1c582f2808712742c584a500d21c5c0ca400d801a040c38b8195042a001c28485ad211a02c40d8814705f22d245f580d306d60bca006c103000e16b4284908d016206c417c81470232427c884860f032a0d9c134811505e5002e0a38007061a003403980c1001603c42858109020209a447e81b1008604c40ad909f0229056e0cd90cf057d04c60038755037d04563fd910322123efa021c00908d2066c021838b036d03c600580c1028e0e2c134840b000e010407c81031c92078408c8195036e02f434d855b03c6233a005c0c1000e051c02091c3001609a4205810307161c2c3aa88fd053606540db88d507da1a5c0d8803b028606fc34d8def0b0e0d4414e8b488017030400381470082142c08481010e1609a4205874f11fa0e2c0059099032a0a6c15b929f0eaa0fb40df80011bde0d42060c10311cd01ce081830d001a0e0c0038233032a06dc7cd815f02b601cc0609081208a0484098804102320764325825b03d203c41728248818306dc02080070a1644240ec813901e20922039c383000e06540af8f9b028e030428590032212066c385807304d103061c1814701820464134840b0e164022060c383032a056c0db813102be3e6c02080c10b16095422c40c18082095a023c1ab03761694580400d820e0c3400380c1053e045411985b106ce051c02082b901c6423411385e10ba6422c00687550e2e1c4c38682690d2e015c08c8b79050a114c22c81e30c0e17ac7ef804700d2063c08b820f09b606fc1a2835b02aa0d1c1f8869502da10641758b9b051e1f52107cf8908660a943198c5f105220c43588777041e01dc71c42a5886639947908ef70c823b1a14fc0c1000e0c3414f83010e9e001c285908d0b5e165c113808706ce051c02082b90d2e03c41528717094a18ec2198b4910760c745b54301800e1d5414f80c1061a1c5c003830105e317441788519030e07fa180c1470042010434b830101e2093a180c1470042010434b845308a200242f58ff101e20afa174c68116390afe7c28f7105423972152c5d121960d54214429f81820c340038367028e0e4419f832a84af3924234400d801a1b5c38b805684ab17ac7248fde849f39747b382bb1f0909263b1821d9cba3d9c1498f7081e3010412a40c1800e0c340a3804104d2087404c87550d2e0afc078850b010e2044294824f211a0af40ae80c10492165c12b82590cf21a7414e835b073a0a7a14ec0410d2e0c02078c2bf000e1744078908f044e040c14e870b06b2157a14fc1470082308c54f8b4d05be197214ec1b70ec6015a078c2bf000e1d542e8814704d2) (ReplayFast.packedGroup 6 0x46c02c90ad002239bc05781a30012114c0ca80650fce02dc1e08675013d02de20d80990821027e127800b213e00f609c835b007a0d12043c0cf01b601ec043814f03d9021e02c80cf0fce3fc42fa808702b2155c04f802303a6240416481a70085027e0ac805900d200ac7f885eb01d611441278023013d021e04380590056046c0458ff10ca600ec040409f828e04e4039408782ba046c0458e6e8027022c015805902360654043839108ce17d42fb84690012005400588c9028642b40d1814d015e0044009825d03a2051c087408b8056016408d8195001604bc09a823b119206c40a3809901fd021e02c802b0016042c02b8065012e02f48d94081835a050c06781110ac501ee0ec91b300ad016609c80590056066c7fd807b036e06543b188ff10461e147cd85eb057e02041ad880b20ce058a040c02b032a06dc086800b01e209d448482c10362058c26b407b80b200ac0cd811900f605b40a38081007e056a040c00b2366074c32c8ffb103e00fc04f862903aa020408d85350a72094c1d488728103002c33d809f06ce061c4848779065e06c404c82f280f7051c0158697057e0164039c22903690166015819b015e076c8d980b7025e05cc90490bb001a065c15f8367068a055426d80990d2a0d1a015c07b010e036c2c180cf08d2075c01580b100b208fc8d9812f0311016603d802b010e02c40eb80db019e11a42c181570102051c890825511160632015c08702ae00ac0e481d700f6036c067846901160ccc7b6402b83ae036c06781d10b0a00ac0a38087020604e4388805902923dfa02cc157039201ec04384690166028411c8e6b00b2240c0d840598016308c16f8a8115da2e246128c190b52197422e82671e6d00ae0ab81c903ae01ec04380db019e11a40e885850102002c12b8147027207847e3802b1a0201640838fd10f8e39ac2188073045607ac22b81290529041e00581570392036c0f0807b0056340402c81d7010e033c23480b304a221cc11f402b81b607447e381e103ae055c0e48587010e02040058107016610bc0fc82070055041e06d81d11f8e075c09c814702ae072403d8087019e11a42c280811fa21f1c73580730ef6115c115407380161154166810700e600ae0a4802a84af3e1c7bf92a11ee5077e22e8f6c83af05b406dc10501b505160698a811826077c5f5407380e62d0a06dc157039203440ce800b03d2021c0eb808100f6433484f846b118e036c2f585f5013e1f1c34c835d06b60ad40a282a91cfd036e234877901b5075e08281e902ae021c0eb91b304aa051c0c642559e963d342398f44831b002c8d98249082e05247b18c13031a0512124cf351e7211cc798423f847e3d8c7ae92a11ec908fe11f8f6d05163dea11fc47308fe3dba025ceeb08e63ba2003c04b000d010e021800683bb0774003400d801a001a11dc2f1000d08e617a8006846f10a400341898312001a119d131000d036e06d8006845744bc00342278a82001a00fc01f000d086613c8006842b1354003420f8432001a0fdc2bd000d07a64e1800683c718f400341e18c46001a0edd1ef000d0766847800683af1a6c00341d38b56001a0e8c5d3000d073e3ac8006838f1d4c00341bf8bbe001a0b6c5dd000d05362d8800682930aa40a2411b8322055c0c740f99e620aec72140eb833e21a2070c14d021501de00385ad0c8a0d3203ac0070b561a2a026c46f000d00a63a680068023001c2c3857f0b220efc2c686910086142c0268011005222c403a87250e4e05b43ad87250d2e0b8c4c68d8501f2028a03ac007076616441df858d0b0e010c285872b077a1ca4393913b055a205c1594029805201360df80108053001c014857f0022161c1df85910b1a010c28586910e560ef439483b30e4e0ee44588d4b009a051c1738d0505663f1c070404d8e561ca41d982e1084a26343ee8d6f0f5208f46c14029800e1c942c3857f0b220efc2c686910086142c0088f8d007600141de81470052013403a804b05060c3483f90770d5e049a03ac57f0e4a22c434b835b1b3a331c6c2841701d6264a026c0070b0e0efc2c8858d00860044285811a805306fc17340118292073c0038587077e16442c6804302ae0e2c0b8872b0e520e4c3ee87130e1a0e440e8818703a6034c0088deb191a00a4246869e805300142c885870afe16348838ce5060a374a008c0070a161cac39381fb219632340b88deb0c12004462f882b10623fdc3bb8077038e1a7c014880f00ea097c02682e71a89074e6f58c8d047e1a7a0e8c0070b0e1c341df85910b1a010c394872b0fba0e4c0ab838b0a1600140ff866503a2074c6f586f7047e15da0e9c0070b0e0efc2c8858d00861ca439587dd000a432c4af41d1800e161c1df85910b1a010c28581b8839f001c2c383bf0b22163402187290e561f7428580070eb637ac6cb81b9047a1a7a0dcc2cf037225d40e88aec8293001c2c3875b0b220efc2c686910086142c0a441cd94e6001a0e2c05f2265033606680a2833712840cd41278736049a0dfc007028e02bc025806e837b1ab400341bb873639320d0c1bb1dae06843d241bb846e09043ef41ab8e2e0a240308843048208ac1498f0a8343088c11d8e2c8317002c0854175807e256a0b7cffd18bd049e0938e1a82db037c34b83450616381a0b3c1851ab5052e0f780a28293))) (q (q (ReplayFast.packedGroup 6 0x82c064800b01d61ac44148f391ef608b431b916a8053032402140238002008c4128023005211fc02c909f1e3501660648023219a010e000818a8053008c84f8f148047000403f802b0052008c78a40298052000403f802b08e6008c78b4029800201fc0158f19004700cc88f40139cf239ec2398e7c8023000400580d1019e0c0a007d09f026100060b681bf001e0b242fa85ed020a000418380110cda066a008c2c90bea040433b800b020a0e8404d800101f60c1c061909f08ce01a415882730e16093c0098023061a1f9c0458010804704140bb814700b200a40784013860e0414005909f032a32bc07381470081003e082830700261c5c0079195032a049c073400f820a0404007804300261c5c0a3819f0132044400083070016018410e80710d3a008c1178417018d008e0828101001601641868195114207b4011807280e30c1c082800102063dcc0428f6880b3040401dc24d0119004e00980e70086003c000810502020c1c005824f033600ec8849103119205dc0a380f1042e00a408d403b860e0004082819b213e0404088824f01ce14642ab81a9007604f40a080af024e06a418f831b06b60a640464013801e00040828101060e066c00985190aae0654008c3910022021a009c001020a066c080830722120fac009404382020c1c00d400f860e002c02180710cf60c1c02181a30002041407d8101001601640cd800f1c9201e2007c00b07760c1c0a383a903460414080800f01560a0c0348217032a33240ff8075035901661838043077e0eec0d283a903460ec41db81a70002041407d810100161c5c38881b70a7a00ec0d7813d06b2031430e835700c2440442482ad0356016203cc0790102066c84f90f3118e48c402cd239165d00068ce8307020246cc005811300b2039c40f85ed0592045c0b6809500020a840be8dc50a723a7a04ac307103e18a408091b3233a002c089805901ce041401f815b0bd617b416480f902da14947fd8e61012a32346448e2504ce14e43b88e17060a07da08dc0af0119045e08283070202467400581132366207c2f682c900b2039c07d8e5b1bd23a047b78deb02fa3a8c29c84e503a23f1c7c34113903e17b416485eb21763fec8d98ff10b02033c28c804303460ea41dd82831c9103e679e84371c86074c1508d7d1afe048479a80cf0aaa0bf202cc101060e0162078c22f03820c2a056c45d0159024e00680ac810303e479e401b8036020409c886908d6045a040c13910d202040db87850036015c03f870b08ce465410c401b8036143a040c01b0e2e143c08c805701263b8a00dc1390cf6000408d81bf010204a408980f100361c5c02c85ff02b5006e09c85fd023619ec005807102da044c1d080430252006c0788523000206fc04081b70a6a04b2078c11b0cf6002c0388113000204e40df808101e23b8c096c3270335044e082811a803705b400d81130f56010a094c11b0252075c186812b82721a5c05781ca8253000409c811b037e02040b6867b001601c434b80af0bfa0e8402181110252148c0d4812b0a6a186c0cd412b835223fc0cd870b028e066c38b8195061a0e6c2bb80ac8253000409c811b037e020433d800b00e203c42b28ee30e16066a040c67b001601c434b80af10d211ac2338ff1074203c400480690aaa04cc0ca818f0722020208dc139001621a446581178236045c11f411b807e433a08bc139064d03ae7bd8f391cfa1a3c78c40db817e077a060d01508a2009422985eb0332046203fc0c100fe39542398e56816f002c3b2833d0215024e0ec858104d902361a281c1036902161498e5e800f051c00582e7000e052a03fc0c1052e0a9c7ae4049828e033c06d80eb014a028a01ac363014500be01a802f016d00d6024815700b637cc02f807f00ba1f9c01a80ff1edd00d632d83131e963aec78b811b036608c454e402f8066033c06d808d091e12640498f6f00923d740b88157030a3d2c06780db011a183474f802f006a3c5c31b8231010a0a447748c5f105620bc7ed87c9058614ac7ba917d05f60dfc19c87051eed0216306816e806b061406780db011a057c0ab8f4b1d3e18340428fe918ca21f431785eb006a3ba411e816f204900d60ab80491e96371c01a80cf01b61f1c103812b20320f840dc824302721c6479a83151fe5024e02480cf01b6023424c848f02ae064408b8325025a024c0948f4a8127033c06d8093011904b60968f5f0c2a3de2096c60d0c163d82094cf171ede18dc1188ebb05a2430a08bc0cf01b602342478499022e3dbc247804902ae05c40498f4b0aca3d7408d80310bb21c147ba411b86fa3aea08bc48f1dd1024e0a88874806b033c06d81d303b2146440680350466059c0464049819e036c02481d9101a458a024c039012618b4024820e8127033c06d810d1dd2033c06d810d02ae3d2c06780db021a045c74f8185046e03cc24a8092822f033c06d810d04ca3dbc11e803902ae045c8128a131fee493a087c63b014e46ba086c03900be122c046410792b20cdc19c8ec481ff1c2c2b240f1819e074c09d40eb83de033c06d80a2816f033c06d8123013f051c0a5407b812e042a01ec00b05cd00460048453019e036c0ae811b00b2019400a909f001639bc057807b002204b401e8833050100f601e824e80f700241004011819e036c03d801502ba) (ReplayFast.packedGroup 6 0x1e24b8012800b001c00282450562009c325840b0411001e30d886d048a001c02e82b10cd6040a003c03303d20222002c13700ed000e0048003000e091c002849b00421f72002c00703c6001400382470012000c31680790232011406f800e800b000c31d82770c5a1f8400e8d6d000e091c002801f028e00240a980291a0a32ec68482b3023204dc00c80228053000c31687e1000e091c004802900f20462014c40f0762000c0028d6d0c76054c0228007048e007c0a38009092e0064011880707221b0a011c0ff0cde191c10f401d800e1114001863b1ada01143168247000a007c004903f01ba07f412880790232018c0878fb511860074155800f8cd2003a00ec01f00460e440c9826110de31c49488c74800f000c00f8009005e0c6401b801f028e00a40cd81032202001c030801d1b560062017c003005e00de6b68047234900be0018009005200bc03c819b2202001c158402f8012040c03c819a8053007c0a38269038601e40304003803e01d4001401d803e051c08a40038052007400f81470012091c0178037000619bc3f3815d0a8a091c03881aa8007007c001809e806f1c2c00f856500e500be38b82470c3e19b43258007034100760048079023213340cd401b84c6006c11e82311d99006e77682231e350026004802f003600740a3803d061207941ae402f828e002400e801b007a00bc0f28308805f4334015c71703410076004801d00561924344803680570074059801b0012091c22d802b00be327c0ab802f210210c413f886d061100ae00e802b0011007603f801b001212240fa82470172029c22384c7003a42044af401d819e118423181f31139006e024863b0166002400e801b1ada0e3c04240498012124401bc24700b100860fa8020803b091c0fa86490912188400e802189223e2a00dc009048e006c05981fb0471006e0a38009048e116c00d805f091600dc708802f210207147ef85eb040a09ec01081c320c20ac200dc009048e015c03584470fc232ba004c1470011003e00e88050409002600880490036002484f8ecf00e232ba004c0491d9e006c0048087011601c40328081001e102c00c408b840617ec100408787220e1403482e700320202042c0bb072240b2032c01104d2070c04040498036427c024910b12bd0126008801b213e257c02480908037427c86686490cda188403888be801342dc008800921d201fc84f895e802b07d408f400980fe427c00480652342427c03f85eb0c5a0cc465982b1028e070a004c0090bda193c04c86aa801343cc00480152206033c84f807f01de115c00d8cff25663222032c96900ca3cf203fc05f021a122c01c801f011d01ee24e807e80ab268402a818080cb390c1438f388057091c02b4029803e008c04f402180ae126c0a3845b005e008484086c0803f051c00580010056004400f810b00f600a402b811904fa019400b8085007e0e441c5870d010e0cfc0ac8218810f0004015802900ae007c1c88d6d0022002c085811900ca0e2c45a819f04fa021401f81471846021c659867d0289021e0a38b48810b002c0008029005601ec085811900ca03cc00f80bd0e26089a03cc02b00eb0124039c30f013d011e02381d3072213643088f9b092a0342023c611026a0e44023401f8016007c008400d801a1992038c00b028e0b9c05d814a80d302ec816405983f608aa025c029061a012c86881470002067c38b8059029a047c0468f5302f2060c0288ec10d7a397202cc029061a051c029405182fe002c07a8e95082e06d2012c025009900a6014800b0e2e007a025c029028e002c38b801f061a02bc029403f80020534058811f007d011e00881970072284a021c86d01a100fe3fc90de8047048c187401b895612b400e8465002d004e04880118026004401c801b08aa000406081d30046442c06881d1007e00347e380f701b500fe000801b002200ac18680232216051c05680b505523db200dc4b30022008c8858029002600e4015800b01ee42ec01f8f711e6a3dbc88f8f17045a32fc00d403f807e00a400080110046442c07b8321016202cc00990bb015a104c02184dd1ef5010e01480010022008c88583210056002c07192a11e723df41698f19102a39ac13381df173500fe008802b01cd00c620583488053004401180290d7a004401580e70046051c38587170126004401580130072447c1b080230eca002c106821f0426105c0838bea8053004c00882650bc600a42c1871121ad00a6009801103d2178a012c5192081008e0088013019e008c0f48024804700040ec40118002002c008810a8037002c0718e7b1e6a3ba40728f168023004c000803f0036004408c912102ea03cc38b87110496435c073821b008d006e0e981f52365004e000800b004603cc009807f021602dc00880cf03ea1c2c38b8563043606da009c0f70002008c00d90cd0025008e000802300ad006e00d80290002008e11f805f005600cc047401b8052433400d802309ba3d72011c0010016092402190130036008c02884730096088401887110e161c5c1658f7705aa0952021c01b0192192432280be80370004021801b0c9219147b684e51efd006e021800100163ce47b180290056039c01190131dd601647b683111efa03cc385801b028e013405880ac80b3010c86680288087008c0008f630002)) (q (ReplayFast.packedGroup 5 0xb451b822700761c4c0288f528007051c00f80e700160004001810b012e001406b809901e205da002c007028e002c00080030216035404b8011003e03cc073800d00121c5c38683850232015c13e8d6d002e00140b090e512be0102002c005001d003600f80e706ce060c0bc800d1c35001e0a38003003e002c00380e70e2e042400a8417003a2d2200ac01f01ce000c004c00d0375001e0a38001003e039c00380cf042a03f2003c01f01ce051c00580010006042c06a801102d2046402b827d0ece03f400580010216025c016803e8007051c00f80e7000e00240368053000602cc0cf85ee801302bc058819f0d2d001e00f80e70022001c00081fb092e08ac029814d042a047c0e887170e221c2c04e890b05ee1f7433c83a704b2073407886bd0239001e004801f01ce051c003801100fa4204005804101fa0534057812521160d72004c01f002208441868001019e08540e540078022007c0008015019e084408f81d901e6126c10a830d108a067411b804d235e014c00480070dca3fa40e38225065a032a00ac147003e039c008807d01fa053405781252116000407b8e6b008207740f880d28027000400581c501c1003e2058364801b0004005816b0215002600080f30e1a0132003c011010601f400f800120fa033c10a81650049001684081e50ac5000e00680050012001c12381470006003c1a5807b007a18ec45f400f8012051c0038005048e046403d800d0e2e1f740078013100a037c1518a3101d1004e01e81e70c763f82006c007000a0024123807b0892046405187dd0e5612ac00980150e2e003200ac1f5019e03fc41680670142005a006c013000a0024003824700f6028c059863b0006039c00581bd002a1dc408c870b20be0834388800d027e354c823918b1169005600d905f002a05ea00dc055048208d47124015846a0b72009c0050012001c123807b0232028c059863b001600aa007c1e3000f051c001801100dd001600a800300260024007800518f200d40f180df017e39f2002c0050016000c06c8003000a003c00d80070042002c0fa90e3008500860018007000a002c00782d7080e07ec115803319e2186c076804f22aa0f7414682db039e0d4a00dc009000a0084001800b001e024424d883f22aa111c3f0801a80430014211803d00060014005842300d100761bd8342802b051c001801501cd0016001800501ce00660a38015816203f2002c147000a00e40048003001e02448aa808922a6111c158805b026e0054337801d0032087a00ec2b10cde033400cc031186900160048003000a003c24d80030025001600780070009003e00082470121) (ReplayFast.packedGroup 2 0x600040a380050002001a002c0050295001e0a3806e800b051c05240038146000600f80e7000200640954001828e006400180010396053408f8013000a012c08c4005800600040e58011042a07447e380a90032053408f8013000a1164025849a800b004403e8001039603cc04e8019015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28754 : (runProg 6 (evenMask 217) (s28754,get4 s28754 0) p28754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h70 h79 h80 h84 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s28754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4910,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z3999,Z178,Z178⟩,⟨(R u70 Z1140 70),(R (R Z5144 u56 56) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨Z2754,(R (R Z7152 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z389,(R Z4276 u84 84),Z389,Z389⟩,⟨Z1322,(R (R (R Z5294 u56 56) u79 79) u120 120),Z1322,Z1322⟩,⟨Z2048,Z6254,Z2048,Z2048⟩,⟨(R u124 Z3035 124),Z7570,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z579,(R Z4775 u79 79),Z579,Z579⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R (R Z7800 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4955,Z990,Z990⟩,⟨(R u128 Z1647 128),Z5746,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2552 113),Z6794,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z277 70),Z4052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1180,(R (R Z5198 u79 79) u84 84),Z1180,Z1180⟩,⟨(R Z1868 u108 108),Z6108,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2802,(R (R Z7265 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z488,Z4470,Z488,Z488⟩,⟨Z1350,(R Z5318 u84 84),Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z6356,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7618,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4799,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),Z5502,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z6520,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R (R Z5052 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1735,(R (R Z5812 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6821,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 Z296 70),(R Z4126 u84 84),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1206,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1206,Z1206⟩,⟨(R Z1949 u6 6),(R (R Z6144 u44 44) u108 108),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u113 Z2934 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,(R (R Z4659 u56 56) u120 120),Z509,Z509⟩,⟨Z1381,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6396,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3235 u64 64),Z7675,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4838,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1499 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z6570,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,(R Z5077 u84 84),Z1096,Z1096⟩,⟨Z1799,(R (R Z5926 u44 44) u108 108),Z1799,Z1799⟩,⟨(R Z2651 u56 56),(R (R Z6866 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4203 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5257 u79 79),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z1989 39),Z6194,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2990,(R (R Z7515 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z554,Z4741,Z554,Z554⟩,⟨Z1410,(R Z5398 u84 84),Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6434,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,Z7738,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z802 16),Z4867,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1531 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6614,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4921 u79 79) u84 84),Z934,Z934⟩,⟨(R u93 Z1583 93),Z5720,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4008,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1153,Z5163,Z1153,Z1153⟩,⟨Z1847,(R (R Z6002 u44 44) u108 108),Z1847,Z1847⟩,⟨Z2770,Z7203,Z2770,Z2770⟩⟩,⟨⟨Z398,(R (R (R Z4298 u56 56) u84 84) u120 120),Z398,Z398⟩,⟨Z1329,(R Z5302 u79 79),Z1329,Z1329⟩,⟨Z2071,Z6262,Z2071,Z2071⟩,⟨(R u124 Z3082 124),Z7578,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z599,(R Z4782 u79 79),Z599,Z599⟩,⟨(R u124 Z1446 124),(R (R Z5460 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6480,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R (R Z7825 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R (R Z4987 u56 56) u120 120),Z994,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5757 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4058 u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1193,(R (R Z5207 u79 79) u84 84),Z1193,Z1193⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6120,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2831,Z7307,Z2831,Z2831⟩⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨Z1355,(R Z5328 u84 84),Z1355,Z1355⟩,⟨Z2153,Z6366,Z2153,Z2153⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7636 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,Z4806,Z671,Z671⟩,⟨(R u93 Z1487 93),Z5521,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6536,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5059 u79 79),Z1042,Z1042⟩,⟨Z1751,(R (R Z5848 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2604 113),Z6829,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z4148,Z300,Z300⟩,⟨Z1213,(R Z5238 u79 79),Z1213,Z1213⟩,⟨(R u70 Z1960 70),Z6154,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2952,Z7489,Z2952,Z2952⟩⟩,⟨⟨Z519,(R (R Z4695 u56 56) u120 120),Z519,Z519⟩,⟨Z1385,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1385,Z1385⟩,⟨Z2203,Z6408,Z2203,Z2203⟩,⟨Z3263,Z7693,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),Z4847,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1503 29),Z5598,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6578,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u6 6),Z5104,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1813 u103 103),Z5964,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2662 124),(R (R Z7061 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,(R Z4215 u79 79),Z360,Z360⟩,⟨Z1254,(R Z5262 u79 79),Z1254,Z1254⟩,⟨(R u39 Z1999 39),(R (R Z6206 u44 44) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3012,(R (R Z7532 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z561 u79 79),(R Z4751 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1414,(R Z5411 u84 84),Z1414,Z1414⟩,⟨Z2241,Z6442,Z2241,Z2241⟩,⟨Z3333,(R (R Z7750 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4885 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z5658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z4930 u79 79),Z960,Z960⟩,⟨(R Z1604 u79 79),Z5733,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2528 49),Z6736,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4023,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1160,(R (R Z5183 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨(R Z2781 u120 120),Z7215,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1335,Z1335⟩,⟨(R (R Z2081 u103 103) u120 120),Z6272,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7582,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4787 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5471,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z6500,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,Z5007,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5784 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6808,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z288 70),Z4080,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1197,(R Z5217 u79 79),Z1197,Z1197⟩,⟨(R Z1920 u103 103),Z6128,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7325 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4540 u56 56) u120 120),Z499,Z499⟩,⟨Z1359,(R Z5340 u84 84),Z1359,Z1359⟩,⟨(R Z2159 u44 44),Z6378,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3181 u64 64),(R (R Z7645 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4815,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z5064 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,(R (R Z5859 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6834,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4174 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1224 u56 56),(R Z5245 u79 79),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u70 Z1968 70),Z6164,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u124 Z2973 124),Z7496,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z529,(R (R Z4716 u56 56) u120 120),Z529,Z529⟩,⟨Z1400,(R Z5375 u84 84),Z1400,Z1400⟩,⟨(R Z2210 u44 44),Z6416,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7712 u44 44) u108 108),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u16 Z791 16),Z4854,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1507 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6588,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3613⟩⟩,⟨⟨⟨Z162,(R Z3982 u79 79),Z162,Z162⟩,⟨(R Z1120 u6 6),(R (R Z5123 u56 56) u120 120),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4234 u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),(R Z5267 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2031 39),Z6226,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3026 124),(R (R Z7548 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨Z1419,Z5420,Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z6454,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,(R (R Z7777 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z894,Z4896,Z894,Z894⟩,⟨(R u29 Z1554 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R Z4938 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5739 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),Z6771,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4035 u56 56) u120 120),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1172,(R (R Z5194 u79 79) u84 84),Z1172,Z1172⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨Z2785,Z7233,Z2785,Z2785⟩⟩,⟨⟨Z471,Z4422,Z471,Z471⟩,⟨Z1344,(R Z5314 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z6288,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7605 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z618,(R Z4793 u84 84),Z618,Z618⟩,⟨(R u29 Z1473 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R (R Z5025 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1723,(R (R Z5798 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6813,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u70 Z292 70),(R (R Z4107 u56 56) u120 120),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1201,(R Z5224 u79 79),Z1201,Z1201⟩,⟨Z1945,Z6136,Z1945,Z1945⟩,⟨(R u113 Z2921 113),Z7348,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,(R (R Z4606 u56 56) u120 120),Z504,Z504⟩,⟨Z1369,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨Z2180,Z6388,Z2180,Z2180⟩,⟨Z3209,(R (R Z7660 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z779 16),Z4827,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1495 93),Z5541,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5069 u56 56) u79 79) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5883,Z1763,Z1763⟩,⟨Z2626,(R (R Z6856 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4192 u79 79) u84 84),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1230,(R Z5251 u79 79),Z1230,Z1230⟩,⟨(R u39 Z1982 39),Z6182,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u124 Z2985 124),Z7506,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z542,Z4733,Z542,Z542⟩,⟨Z1406,(R Z5381 u84 84),Z1406,Z1406⟩,⟨Z2232,(R (R Z6424 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u128 Z3306 128),Z7718,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u16 Z795 16),Z4859,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1527 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u16 Z2450 16),(R (R Z6604 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3619⟩⟩,⟨⟨⟨Z167,(R Z3988 u84 84),Z167,Z167⟩,⟨Z1132,Z5139,Z1132,Z1132⟩,⟨Z1824,Z5986,Z1824,Z1824⟩,⟨Z2731,(R (R Z7130 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u70 Z382 70),(R (R (R Z4239 u56 56) u79 79) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1304,(R Z5280 u79 79),Z1304,Z1304⟩,⟨(R u39 Z2039 39),Z6242,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3031 124),Z7554,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4770 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z6462,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩,⟨⟨Z906,Z4903,Z906,Z906⟩,⟨(R u29 Z1564 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z4911,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1569 29),Z5715,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z4002,Z180,Z180⟩,⟨Z1143,(R (R Z5153 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1834,Z5998,Z1834,Z1834⟩,⟨(R Z2755 u56 56),(R (R Z7154 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4280 u84 84),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1323,(R Z5297 u79 79),Z1323,Z1323⟩,⟨(R Z2056 u56 56),Z6256,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3051,(R (R Z7571 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z582 16),(R Z4777 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1442,Z5457,Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R (R Z7801 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z4961,Z991,Z991⟩,⟨(R u128 Z1650 128),(R (R Z5748 u56 56) u120 120),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4054 u79 79),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1181,(R (R Z5199 u79 79) u84 84),Z1181,Z1181⟩,⟨(R Z1869 u108 108),Z6114,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u39 Z2804 39),(R (R Z7272 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z489,(R (R Z4498 u56 56) u120 120),Z489,Z489⟩,⟨Z1352,(R Z5321 u84 84),Z1352,Z1352⟩,⟨Z2133,Z6358,Z2133,Z2133⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7620,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6524,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R (R Z5053 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1736,(R (R Z5813 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z297 70),(R Z4128 u84 84),(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1207,(R Z5233 u79 79),Z1207,Z1207⟩,⟨(R Z1950 u6 6),Z6146,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2939 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z510,(R (R Z4660 u56 56) u120 120),Z510,Z510⟩,⟨Z1382,(R Z5364 u84 84),Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6402,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3237,Z7679,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z784 16),Z4839,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1500,(R (R Z5582 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6572,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1099,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1099,Z1099⟩,⟨Z1800,Z5938,Z1800,Z1800⟩,⟨(R Z2652 u60 60),(R (R Z6867 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z353,(R Z4210 u79 79),Z353,Z353⟩,⟨(R Z1251 u120 120),(R Z5258 u79 79),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1994 39),Z6198,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2997,Z7516,Z2997,Z2997⟩⟩,⟨⟨Z558,Z4744,Z558,Z558⟩,⟨Z1411,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,(R (R Z7741 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5653,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6616,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z4922 u79 79),Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z4010,Z189,Z189⟩,⟨Z1154,(R (R Z5174 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1848,(R (R Z6003 u44 44) u108 108),Z1848,Z1848⟩,⟨Z2778,Z7204,Z2778,Z2778⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4299 u56 56) u84 84) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,(R (R (R Z5303 u56 56) u79 79) u120 120),Z1330,Z1330⟩,⟨Z2074,(R (R Z6266 u44 44) u108 108),Z2074,Z2074⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7579,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z605,(R Z4783 u79 79),Z605,Z605⟩,⟨(R u124 Z1449 124),Z5462,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6484,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R (R Z4998 u56 56) u120 120),Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5770 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z285 70),Z4070,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1194,(R Z5208 u79 79),Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z6122,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7308,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z496,(R (R Z4537 u56 56) u120 120),Z496,Z496⟩,⟨Z1356,(R Z5329 u84 84),Z1356,Z1356⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7637,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4809 u56 56) u120 120),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1488 93),Z5526,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6538,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5061 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R (R Z5849 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z6831,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4168,Z308,Z308⟩,⟨Z1215,(R Z5240 u79 79),Z1215,Z1215⟩,⟨Z1962,Z6156,Z1962,Z1962⟩,⟨Z2965,Z7490,Z2965,Z2965⟩⟩,⟨⟨Z522,(R (R Z4696 u56 56) u120 120),Z522,Z522⟩,⟨Z1394,(R Z5371 u84 84),Z1394,Z1394⟩,⟨Z2204,Z6410,Z2204,Z2204⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7698 u44 44) u108 108),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u16 Z788 16),Z4848,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1504 29),Z5599,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6580,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,(R (R Z5111 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1814 u103 103),Z5968,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2668 124),(R (R Z7088 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4219 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1255 29),(R Z5263 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2001 39),(R (R Z6208 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3015,(R (R Z7539 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z562,(R Z4752 u84 84),Z562,Z562⟩,⟨Z1415,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,(R (R Z7751 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4888,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z4931 u79 79),Z979,Z979⟩,⟨Z1606,(R (R Z5734 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4030,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1165,(R (R Z5188 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R Z2782 u120 120),(R (R Z7220 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4354 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R (R Z5309 u56 56) u79 79) u120 120),Z1341,Z1341⟩,⟨(R Z2082 u120 120),Z6278,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7583,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4788 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1458 124),Z5476,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),Z6502,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3800,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,(R (R Z5008 u56 56) u120 120),Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5785 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6810,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u70 Z289 70),Z4087,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1198,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1198,Z1198⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7336 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z500,Z4547,Z500,Z500⟩,⟨Z1360,(R Z5341 u84 84),Z1360,Z1360⟩,⟨Z2170,Z6380,Z2170,Z2170⟩,⟨(R Z3182 u64 64),Z7647,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4816,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1492 93),Z5536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5066 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R (R Z5864 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z6840,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,(R (R Z4175 u56 56) u120 120),Z329,Z329⟩,⟨(R Z1226 u56 56),(R Z5246 u79 79),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u70 Z1969 70),Z6172,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u124 Z2976 124),Z7498,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,(R (R Z4718 u56 56) u120 120),Z531,Z531⟩,⟨Z1401,(R Z5376 u84 84),Z1401,Z1401⟩,⟨(R Z2212 u44 44),Z6418,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3300 128),(R (R Z7713 u44 44) u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4855 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1508 29),Z5606,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6592,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3614⟩⟩,⟨⟨⟨Z164,(R Z3983 u79 79),Z164,Z164⟩,⟨(R Z1121 u6 6),Z5128,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1819,Z5980,Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,(R Z4236 u79 79),Z372,Z372⟩,⟨(R u93 Z1292 93),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),Z6228,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3028 124),(R (R Z7549 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4764 u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1421,(R (R Z5427 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u45 Z2303 45),Z6456,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R (R Z7778 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z900,Z4897,Z900,Z900⟩,⟨(R u29 Z1555 29),Z5675,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),(R Z4941 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u128 Z1639 128),Z5741,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2549 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4036 u56 56) u120 120),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1173,(R (R Z5195 u79 79) u84 84),Z1173,Z1173⟩,⟨(R Z1865 u108 108),Z6102,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2786 u120 120),(R (R Z7241 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1347,(R Z5315 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3105,(R (R Z7612 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z5027,Z1003,Z1003⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z6815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u70 Z293 70),(R (R Z4108 u56 56) u120 120),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1202,(R Z5225 u79 79),Z1202,Z1202⟩,⟨(R Z1946 u6 6),Z6138,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2927 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z506,(R (R Z4607 u56 56) u120 120),Z506,Z506⟩,⟨Z1370,(R Z5353 u84 84),Z1370,Z1370⟩,⟨Z2182,Z6390,Z2182,Z2182⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z780 16),Z4828,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1496 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R Z5071 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,Z5899,Z1765,Z1765⟩,⟨Z2628,(R (R Z6863 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u103 103),(R Z4194 u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1235,(R Z5252 u79 79),Z1235,Z1235⟩,⟨(R u39 Z1983 39),Z6184,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2986 124),Z7507,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,(R Z4734 u79 79),Z546,Z546⟩,⟨Z1407,(R Z5385 u84 84),Z1407,Z1407⟩,⟨Z2233,Z6426,Z2233,Z2233⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7724,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 Z796 16),Z4861,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1528 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6606,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨Z172,Z3994,Z172,Z172⟩,⟨(R u70 Z1133 70),Z5141,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨Z2734,(R (R Z7138 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4240 u56 56) u79 79) u120 120),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1307,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1307,Z1307⟩,⟨Z2041,Z6246,Z2041,Z2041⟩,⟨(R u124 Z3032 124),Z7558,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z573,(R Z4772 u79 79),Z573,Z573⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6464,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3368,(R (R Z7797 u44 44) u108 108),Z3368,Z3368⟩⟩,⟨⟨Z907,(R Z4904 u79 79),Z907,Z907⟩,⟨(R u29 Z1565 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u84 84),Z4916,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),Z5718,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z4006,Z182,Z182⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨Z1837,Z6000,Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R (R Z7156 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4296 u84 84),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1327,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1327,Z1327⟩,⟨Z2067,Z6258,Z2067,Z2067⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7572,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z593,(R Z4779 u79 79),Z593,Z593⟩,⟨(R u124 Z1443 124),Z5458,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R (R Z7818 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨Z992,(R (R Z4962 u56 56) u120 120),Z992,Z992⟩,⟨(R Z1653 u80 80),(R (R Z5749 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z282 70),(R Z4055 u79 79),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1183,(R (R Z5201 u79 79) u84 84),Z1183,Z1183⟩,⟨(R Z1870 u108 108),Z6116,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2807 39),(R (R Z7273 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z491,Z4532,Z491,Z491⟩,⟨Z1353,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1353,Z1353⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7633,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4801,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6528,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R Z5057 u79 79) u84 84),Z1008,Z1008⟩,⟨Z1749,(R (R Z5839 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z298 70),Z4130,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1209,(R Z5234 u79 79),Z1209,Z1209⟩,⟨(R u70 Z1954 70),Z6148,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2942,(R (R Z7381 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z511,(R (R Z4680 u56 56) u120 120),Z511,Z511⟩,⟨Z1383,(R Z5366 u84 84),Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6404,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 Z3242 128),(R (R Z7690 u44 44) u108 108),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u16 Z785 16),Z4842,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6574 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z5097,Z1102,Z1102⟩,⟨Z1811,Z5939,Z1811,Z1811⟩,⟨(R (R Z2653 u56 56) u60 60),Z6869,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4211 u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5259 u79 79),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z1996 39),Z6200,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,Z7517,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u79 79),Z4746,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1412,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6438,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,(R (R Z7748 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5654,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6620,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z4926 u79 79),Z941,Z941⟩,⟨(R u93 Z1592 93),Z5724,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4012,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1155,Z5176,Z1155,Z1155⟩,⟨Z1850,(R (R Z6004 u44 44) u108 108),Z1850,Z1850⟩,⟨Z2779,(R (R Z7208 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1332,(R Z5305 u79 79),Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6268 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7580,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4785 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5463,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,Z5002,Z996,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5775 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6806,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z286 70),Z4074,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1195,(R Z5209 u79 79),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z6124,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u120 120),(R (R Z7313 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z497,(R (R Z4538 u56 56) u120 120),Z497,Z497⟩,⟨Z1357,(R Z5330 u84 84),Z1357,Z1357⟩,⟨(R Z2157 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z7638,Z3158,Z3158⟩⟩,⟨⟨(R u70 Z714 70),Z4812,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u93 Z1489 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6540,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),(R Z5062 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1755,(R (R Z5853 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4170,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1218,(R Z5242 u79 79),Z1218,Z1218⟩,⟨(R u70 Z1963 70),Z6160,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2967 u60 60),(R (R Z7494 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z524,(R (R Z4714 u56 56) u120 120),Z524,Z524⟩,⟨Z1395,(R Z5372 u84 84),Z1395,Z1395⟩,⟨Z2205,Z6412,Z2205,Z2205⟩,⟨(R u128 Z3293 128),(R (R Z7705 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u16 Z789 16),Z4850,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6584,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,⟨(R Z1118 u6 6),Z5117,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R (R Z2677 u84 84) u120 120),Z7095,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4227 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),(R (R (R Z5264 u56 56) u79 79) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2003 39),Z6216,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3016,(R (R Z7546 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R Z563 u79 79),Z4757,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1416,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z6450,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,(R (R Z7769 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4890 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,Z5661,Z1552,Z1552⟩,⟨(R u113 Z2507 113),(R (R Z6633 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z4932 u79 79),Z980,Z980⟩,⟨(R u16 Z1620 16),Z5736,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2530 49),Z6742,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z218 u6 6),Z4032,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1167,(R (R Z5189 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨(R Z2783 u120 120),(R (R Z7231 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4356 u56 56) u120 120),Z455,Z455⟩,⟨Z1342,(R Z5312 u79 79),Z1342,Z1342⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R u124 Z3093 124),(R (R Z7590 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4789 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1460 u84 84),(R (R Z5477 u56 56) u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z5010,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5788,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 Z290 70),Z4102,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1199,(R Z5221 u79 79),Z1199,Z1199⟩,⟨Z1925,Z6132,Z1925,Z1925⟩,⟨(R Z2839 u103 103),Z7338,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z501,(R (R Z4576 u56 56) u120 120),Z501,Z501⟩,⟨Z1364,(R Z5342 u84 84),Z1364,Z1364⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,⟨Z3183,(R (R Z7653 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z750,(R (R Z4822 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1493 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6548,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z5067 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R (R Z5865 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,(R (R Z4176 u56 56) u120 120),Z332,Z332⟩,⟨(R Z1227 u56 56),(R Z5247 u79 79),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1971,Z6178,Z1971,Z1971⟩,⟨Z2979,Z7501,Z2979,Z2979⟩⟩,⟨⟨Z533,(R (R Z4719 u56 56) u120 120),Z533,Z533⟩,⟨Z1403,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1403,Z1403⟩,⟨Z2229,Z6420,Z2229,Z2229⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7714 u44 44) u108 108),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u16 Z793 16),Z4857,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1509 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6596,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3615⟩⟩,⟨⟨⟨Z165,(R Z3984 u79 79),Z165,Z165⟩,⟨Z1122,(R (R Z5134 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z7113,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R Z4237 u56 56) u79 79) u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1293 93),(R Z5278 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2034 39),Z6238,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3029 124),(R (R Z7550 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z567,(R (R Z4768 u79 79) u84 84),Z567,Z567⟩,⟨Z1424,Z5432,Z1424,Z1424⟩,⟨(R u45 Z2306 45),Z6458,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3353,(R (R Z7779 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z901,(R (R Z4899 u56 56) u120 120),Z901,Z901⟩,⟨(R u29 Z1556 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),(R Z4942 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u128 Z1641 128),(R (R Z5743 u56 56) u120 120),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2550 113),Z6774,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z275 70),Z4046,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1175,(R (R Z5196 u79 79) u84 84),Z1175,Z1175⟩,⟨(R Z1866 u108 108),Z6104,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,Z7243,Z2787,Z2787⟩⟩,⟨⟨Z478,(R (R Z4454 u56 56) u120 120),Z478,Z478⟩,⟨Z1348,(R Z5316 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7613 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4797 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R (R Z5043 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1730,(R (R Z5803 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z6818,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4122 u79 79),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1203,(R Z5226 u79 79),Z1203,Z1203⟩,⟨(R Z1947 u6 6),Z6140,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨(R u113 Z2928 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z507,(R (R Z4608 u56 56) u120 120),Z507,Z507⟩,⟨Z1374,(R Z5357 u84 84),Z1374,Z1374⟩,⟨(R Z2183 u108 108),Z6392,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z7667 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4834 u56 56) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1497 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6558,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R Z5072 u79 79),Z1091,Z1091⟩,⟨(R u39 Z1770 39),Z5907,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6864 u44 44) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4195 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1241,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1241,Z1241⟩,⟨(R u39 Z1984 39),Z6186,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2987 124),Z7509,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,(R Z4735 u84 84),Z547,Z547⟩,⟨Z1408,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1408,Z1408⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7734 u44 44) u108 108),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4864 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1529 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u128 Z2469 128),Z6608,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3632⟩⟩,⟨⟨⟨Z174,Z3996,Z174,Z174⟩,⟨Z1134,Z5142,Z1134,Z1134⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨Z2742,(R (R Z7145 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z385,(R Z4247 u79 79),Z385,Z385⟩,⟨Z1317,(R Z5283 u79 79),Z1317,Z1317⟩,⟨Z2043,Z6248,Z2043,Z2043⟩,⟨(R u124 Z3033 124),Z7567,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4773 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1435 u60 60),Z5449,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3370,(R (R Z7798 u44 44) u108 108),Z3370,Z3370⟩⟩,⟨⟨Z926,(R Z4905 u84 84),Z926,Z926⟩,⟨(R u29 Z1566 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z4917 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),Z5719,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6676,Z2522,Z2522⟩⟩,⟨⟨Z185,Z4007,Z185,Z185⟩,⟨Z1149,(R (R Z5161 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1845,(R (R Z6001 u44 44) u108 108),Z1845,Z1845⟩,⟨Z2769,(R (R Z7181 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u70 Z395 70),(R (R (R Z4297 u56 56) u84 84) u120 120),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1328,(R Z5301 u79 79),Z1328,Z1328⟩,⟨Z2069,Z6260,Z2069,Z2069⟩,⟨(R u124 Z3080 124),Z7575,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z594,(R (R (R Z4780 u56 56) u79 79) u120 120),Z594,Z594⟩,⟨Z1445,Z5459,Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6478,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R (R Z7819 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R (R Z4975 u56 56) u120 120),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5752,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z283 70),(R Z4056 u79 79),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1184,(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6118,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2828,Z7284,Z2828,Z2828⟩⟩,⟨⟨Z492,Z4534,Z492,Z492⟩,⟨Z1354,(R Z5326 u84 84),Z1354,Z1354⟩,⟨Z2144,Z6362,Z2144,Z2144⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7635,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4802,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6534,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1009,(R Z5058 u79 79),Z1009,Z1009⟩,⟨Z1750,(R (R Z5843 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2603 113),Z6826,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z299 70),Z4146,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1212,(R Z5237 u79 79),Z1212,Z1212⟩,⟨(R u70 Z1957 70),Z6152,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2946,Z7383,Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4694 u56 56) u120 120),Z512,Z512⟩,⟨Z1384,(R Z5368 u84 84),Z1384,Z1384⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u128 Z3246 128),Z7692,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4845 u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1502 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3958 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z5098 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5960,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6871,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z359,(R Z4212 u79 79),Z359,Z359⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5261 u79 79),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z1998 39),Z6202,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3011,(R (R Z7524 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4747 u56 56) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1413,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3328,(R (R Z7749 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4884,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,(R Z4927 u79 79),Z959,Z959⟩,⟨(R u93 Z1594 93),Z5732,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6735,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4015,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1158,(R (R Z5179 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨Z2780,Z7210,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4331,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R Z5306 u79 79),Z1333,Z1333⟩,⟨(R (R Z2079 u103 103) u120 120),Z6270,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3087 124),(R (R Z7581 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4786 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R (R Z5469 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),Z6498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z5003,Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5779 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6807,Z2575,Z2575⟩⟩,⟨⟨(R u70 Z287 70),Z4078,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1196,(R Z5211 u79 79),Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z6126,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7314,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z498,(R (R Z4539 u56 56) u120 120),Z498,Z498⟩,⟨Z1358,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R Z2158 u44 44),(R (R Z6376 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3180 u64 64),Z7639,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u70 Z715 70),Z4814,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z6541 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R Z5063 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1756,(R (R Z5858 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4172,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1222,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1222,Z1222⟩,⟨(R u70 Z1966 70),Z6162,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2970 u60 60),Z7495,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z528,(R (R Z4715 u56 56) u120 120),Z528,Z528⟩,⟨Z1396,(R Z5373 u84 84),Z1396,Z1396⟩,⟨Z2209,Z6414,Z2209,Z2209⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7706,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u16 Z790 16),Z4852,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1506 29),Z5603,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z6586,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3595⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,⟨(R Z1119 u6 6),Z5122,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1817 u103 103),Z5976,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7101,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,(R Z4232 u79 79),Z363,Z363⟩,⟨(R u93 Z1286 93),(R Z5266 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨Z3018,(R (R Z7547 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u79 79),Z4758,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1418,(R Z5417 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2301 45),Z6452,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,(R (R Z7776 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z883,(R (R Z4894 u56 56) u120 120),Z883,Z883⟩,⟨Z1553,Z5662,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4933 u56 56) u79 79) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1623 16),Z5737,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2531 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4034 u56 56) u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1171,(R (R Z5193 u79 79) u84 84),Z1171,Z1171⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R Z2784 u120 120),Z7232,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4406 u56 56) u120 120),Z459,Z459⟩,⟨Z1343,(R Z5313 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7598 u44 44) u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4792 u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5489,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R Z6508 u44 44) u108 108),Z2329,Z2329⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z5017 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4106 u56 56) u120 120),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1200,(R Z5223 u79 79),Z1200,Z1200⟩,⟨Z1936,Z6134,Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,Z4595,Z503,Z503⟩,⟨Z1368,(R Z5347 u84 84),Z1368,Z1368⟩,⟨Z2179,Z6386,Z2179,Z2179⟩,⟨(R u128 Z3195 128),Z7656,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4826,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1494 93),Z5540,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z5068 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R (R Z5871 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4190 u79 79) u84 84),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1229,(R Z5249 u79 79),Z1229,Z1229⟩,⟨(R u39 Z1978 39),Z6180,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2983 124),(R (R Z7505 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z541,(R (R Z4720 u56 56) u120 120),Z541,Z541⟩,⟨Z1404,(R Z5380 u84 84),Z1404,Z1404⟩,⟨Z2230,(R (R Z6422 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7716 u44 44) u108 108),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z794 16),Z4858,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1510 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R (R Z6602 u44 44) u108 108),Z2435,Z2435⟩,Z3618⟩⟩,⟨⟨⟨Z166,(R Z3986 u84 84),Z166,Z166⟩,⟨(R u70 Z1127 70),Z5138,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z7114,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4238 u56 56) u79 79) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u93 Z1299 93),(R Z5279 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2035 39),Z6240,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3030 124),Z7552,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4769 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1425,(R (R Z5439 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6460,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3357,(R (R Z7780 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z905,(R (R Z4900 u56 56) u120 120),Z905,Z905⟩,⟨(R u29 Z1557 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R (R Z4948 u56 56) u84 84) u120 120),Z988,Z988⟩,⟨(R u128 Z1645 128),Z5745,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4050,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1179,(R (R Z5197 u79 79) u84 84),Z1179,Z1179⟩,⟨Z1867,Z6106,Z1867,Z1867⟩,⟨(R u39 Z2801 39),(R (R Z7258 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z486,(R (R Z4455 u56 56) u120 120),Z486,Z486⟩,⟨Z1349,(R Z5317 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6354,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7616 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4798 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5501,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3843,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1005,(R (R Z5047 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1733,(R (R Z5807 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6819,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4124 u79 79),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1204,(R Z5230 u79 79),Z1204,Z1204⟩,⟨(R Z1948 u6 6),(R (R Z6142 u44 44) u108 108),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2933 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,Z4615,Z508,Z508⟩,⟨Z1380,(R Z5358 u84 84),Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z6394,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z7671 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z782 16),Z4836,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1498 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6562,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5074 u84 84),Z1095,Z1095⟩,⟨Z1789,Z5915,Z1789,Z1789⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6865 u44 44) u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4198 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5256 u79 79),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z1987 39),Z6188,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2988 124),Z7510,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,Z4740,Z548,Z548⟩,⟨Z1409,(R Z5389 u84 84),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6432,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z798 16),Z4866,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1530 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u128 Z2475 128),Z6612,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3633⟩⟩,⟨⟨⟨Z176,Z3998,Z176,Z176⟩,⟨(R u70 Z1137 70),Z5143,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨Z2744,Z7147,Z2744,Z2744⟩⟩,⟨⟨Z386,(R Z4274 u84 84),Z386,Z386⟩,⟨Z1321,(R Z5284 u79 79),Z1321,Z1321⟩,⟨Z2045,Z6250,Z2045,Z2045⟩,⟨(R u124 Z3034 124),Z7568,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4774 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1437 u60 60),(R (R Z5450 u56 56) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R (R Z7799 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z927,Z4906,Z927,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28754 ok28754)
