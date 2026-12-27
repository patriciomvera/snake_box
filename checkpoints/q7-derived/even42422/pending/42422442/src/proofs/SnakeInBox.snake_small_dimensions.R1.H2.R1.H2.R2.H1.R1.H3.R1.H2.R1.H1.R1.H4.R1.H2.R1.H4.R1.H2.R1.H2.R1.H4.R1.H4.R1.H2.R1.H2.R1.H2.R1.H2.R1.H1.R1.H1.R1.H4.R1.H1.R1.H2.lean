import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 9297969753449839362088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 1130538759554515012) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 130857453863016) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 9297870661063897497616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 112161863598126) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 6789149491433807593480) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1153052358839484472) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 9297969744653746339864) (lf 25840603750411) (lf 25840603750411)) (node (lf 105564794585232) (lf 117661435084876) (lf 105564794585232) (lf 105564794585232)) (node (lf 8707854107422429315212) (lf 8560226075896518934540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716105818216)) (node (node (lf 810731505810817156) (lf 138548935098396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1130512368188047382) (lf 1515577) (lf 1515577)) (node (lf 15034138824) (lf 7305649325995941199894) (lf 15034138824) (lf 15034138824)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370633253) (lf 9298059825442386935848) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 532543) (lf 1130537662458789992) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 9297942718657935556624) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 9076680864566774104072) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 1153052359644790852) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 138548666662936) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 747682759421771784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999913480043151502) (lf 9002749776382260445198) (lf 999913480043151502) (lf 999913480043151502)) (lf 9445872513899808129212)) (node (node (lf 100615985504407) (lf 94568603549726) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953443865) (lf 16845946950) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794660253702) (lf 98967589650476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441187619047702584) (lf 1152999579059339272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 8781695104366632828964) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932939) (lf 112159850332176) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992653) (lf 9298023804341949300790) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 1153049057083326472) (lf 128107132035209) (lf 128107132035209)) (node (lf 16309182643) (lf 8707908152260916215888) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 92369446043676) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 16845471756) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 8560027921910960783380) (lf 15101206729) (lf 15101206729)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 9298023791147809767454) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 747687708499165220) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 130853024677926) (lf 16980386013) (lf 16980386013)) (lf 3473723))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 117659287601196) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 101164197019656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 1153049059096592422) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 6641584554839210524696) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 112163071557696) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 108861046964236) (lf 130306155323595) (lf 130306155323595)) (lf 974935)) (node (node (lf 1220629) (lf 9297969746852769595420) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1130493676355878932) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 9003056024455457079316) (lf 14430134471) (lf 14430134471)) (lf 3244303)) (node (node (lf 101715094446217) (lf 7895981175048344272936) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 140754334040102) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 129755526299716) (lf 1826975) (lf 1826975)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 7896026211044618059816) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1130533262130511942) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 130857722298476) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 92368640737296) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637749925) (lf 123156980039726) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575462789254) (lf 9002758780282980319240) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 9297978751853001097240) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 14027415695) (lf 91268994875406) (lf 14027415695) (lf 14027415695)) (lf 2056435)) (node (node (lf 30238247673875) (lf 6641584558137745408030) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558569) (lf 1130537656955863062) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159665246360) (lf 1153011674626949142) (lf 123159665246360) (lf 123159665246360)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1130534364192292972) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 7305739405685070168100) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 98965710602256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399367) (lf 8707754990291166740488) (lf 14027399367) (lf 14027399367)) (node (lf 1135037413527748780) (lf 8707800060372300988486) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745353871) (lf 6346391615862070296604) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740181) (lf 1130511267736879112) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 8559964871516177481748) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 210014103650366)) (node (node (lf 118209782161559) (lf 7084360459103108497438) (lf 118209782161559) (lf 118209782161559)) (node (lf 94298575369917379513745432) (lf 16846225512) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728667) (lf 114360215797796) (lf 1728667) (lf 1728667)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 100067101294636) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575609) (lf 8559955857719852957704) (lf 12953575609) (lf 12953575609)) (node (lf 6912794663) (lf 7674674288259443916838) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 1179664) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 7896125297933001785398) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 1153055654153191432) (lf 1679563) (lf 1679563)) (node (lf 7852679221) (lf 9003074071839315427408) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697043081) (lf 94568469331996) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 1130512367516958732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724066449) (lf 9002839851673342902292) (lf 114912724066449) (lf 114912724066449)) (lf 3350935)) (node (node (lf 31337759301653) (lf 7896125284738862252062) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 1044925283906158628) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 107764488110136) (lf 16980353181) (lf 16980353181)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 7084252365015470014480) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 138550008840236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649892996) (lf 127552476479496) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608430249) (lf 1153029269094957112) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293049477) (lf 92369177608216) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468561) (lf 9298077853035035983936) (lf 11745468561) (lf 11745468561)) (node (lf 130305886871693) (lf 134149814779916) (lf 130305886871693) (lf 130305886871693)) (lf 135805995245751)) (node (node (lf 29139004465157) (lf 7896026204447548293148) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 1044920335634071572) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 101165136543766) (lf 14967038103) (lf 14967038103)) (lf 3522833)) (node (node (lf 828746454143238280) (lf 7379481348182792060968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1044936279022436408) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 114362497499206) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 7379562412976084877352) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 140754334302278) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 135255903092846) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432581) (lf 7379472327789397770256) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637881001) (lf 138550143057966) (lf 15637881001) (lf 15637881001)) (node (lf 40136939708425) (lf 8560117987306438590472) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 8560226106682844512324) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 1835104) (lf 16308953267) (lf 16308953267)) (node (lf 14966988943) (lf 127552879132686) (lf 14966988943) (lf 14966988943)) (lf 1711436585662906428)) (node (node (lf 47832447049751) (lf 92369580261406) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 16845668388) (lf 3825655849) (lf 3825655849)) (node (lf 778315) (lf 7674728322658879438870) (lf 778315) (lf 778315)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 810742502202318980) (lf 138549740404776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953575599) (lf 140754334679156) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 1153022670682914852) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 117659824472116) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 8560226073697495678984) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 1153035867104346182) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 86871887822876) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 1130531058946473992) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 108861583835156) (lf 53331750395921) (lf 53331750395921)) (lf 17249042624)) (node (node (lf 100615985488007) (lf 7084369466302363254814) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719529) (lf 16846274670) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 134151425392676) (lf 1810525) (lf 1810525)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531660455) (lf 7527136367765052981292) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1153027620231151800) (lf 6124994647185017716744) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1153029267886997542) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 6715317487938654404632) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452199) (lf 1490998) (lf 11745452199) (lf 11745452199)) (node (lf 1663115) (lf 8559955859918876213260) (lf 1663115) (lf 1663115)) (node (lf 139104664576181) (lf 1153051262549065832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 7527055294175667142684) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1130537656284774412) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 8560172037099036901396) (lf 16309215443) (lf 16309215443)) (lf 3547567)) (node (node (lf 1261038683667218440) (lf 1294366) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564861) (lf 1130504672680280102) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 129754720993336) (lf 778327) (lf 778327)) (lf 3522881))) (node (node (node (lf 40133852209159) (lf 9297861653864642740240) (lf 40133852209159) (lf 40133852209159)) (node (lf 11342766245) (lf 7084369475098456277038) (lf 11342766245) (lf 11342766245)) (node (lf 1468229559387750471) (lf 135249057988616) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1049465172316979368) (lf 8560226100085774745656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 94568200896536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953428137) (lf 138551351017536) (lf 12953428137) (lf 12953428137)) (node (lf 130306155323533) (lf 7231862344203410636812) (lf 130306155323533) (lf 130306155323533)) (lf 135805928128694)) (node (node (lf 99516071190675) (lf 9298023790048298139676) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 1130538756333289492) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 127553416003606) (lf 135804116164807) (lf 135804116164807)) (lf 3162391)) (node (node (lf 1302683) (lf 9297942731852075089960) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 1130538758749208632) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 135253218738246) (lf 17248821471) (lf 17248821471)) (lf 3244369)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 7527172394363048755240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 1130538760359821392) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 17181884534) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 7084333429808762830864) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 9297978767246163886132) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 7674728314962298044424) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 1153035866970128452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671497359) (lf 112160387203096) (lf 10671497359) (lf 10671497359)) (node (lf 31339638464533) (lf 10402988040) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681615) (lf 6789140487533087719438) (lf 16040681615) (lf 16040681615)) (lf 141304224653501)) (node (node (lf 87421443301523) (lf 6641602572536254922782) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 16845832248) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 8707800033984021921814) (lf 2056413) (lf 2056413)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049348) (lf 7084360466799689891884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819226783) (lf 7305541231908302716936) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 1153029267752779812) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 7527136373262611120182) (lf 15906218155) (lf 15906218155)) (node (lf 13490495625) (lf 1153035862943596552) (lf 13490495625) (lf 13490495625)) (node (lf 16577896691) (lf 1153049061244076102) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023080250851340) (lf 6420223628153316507676) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 1130538755527983112) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513254010118275088) (lf 130851816718356) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 141304157438144)) (node (node (lf 6715326495144419672198) (lf 9297978755151535980574) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 16510050422) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 107763280150566) (lf 8389369933) (lf 8389369933)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 6715299469142098378768) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 9298023798844391161900) (lf 1384489) (lf 1384489)) (node (lf 11953940561512800755716) (lf 9076473698983914684424) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781959) (lf 9002947947960004640806) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 85772107743256) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745419407) (lf 138550679928886) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 90169349013516) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554908754100) (lf 1153055660864077932) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1130531059349127182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8560226080294565445652) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 10268893333) (lf 6641602578033813061672) (lf 10268893333) (lf 10268893333)) (node (lf 2056381) (lf 1130531060959739942) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 17181376568) (lf 1843423) (lf 1843423)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 7084261372214724771856) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524455) (lf 7527136368864564609070) (lf 12416524455) (lf 12416524455)) (node (lf 1468229559387742214) (lf 8560027915313891016712) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449976939) (lf 8707908139066776682552) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 6715425574329711493144) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864786797510852752) (lf 112163608428616) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 8707854109071898132676) (lf 8707691942095406694412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913385)) (node (node (lf 99516071190661) (lf 112160655638556) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 1130494776001740822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255881) (lf 135249997512726) (lf 15101255881) (lf 15101255881)) (lf 3424537)) (node (node (lf 10478020865789331144716) (lf 7527082322370501181480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 1130517868833275972) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 134154378182736) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 990895282651873428) (lf 7084369471799921393704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 140754334285892) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 134155988795496) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 6715371526736136437776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 8265060175009817395246) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909063) (lf 7305658325498614562824) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1153055657374416952) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 7084369463003828371480) (lf 25840603750407) (lf 25840603750407)) (node (lf 105564660367504) (lf 1671244) (lf 105564660367504) (lf 105564660367504)) (node (lf 8707854109071898083468) (lf 82472901722126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716105818168)) (node (node (lf 810733704834072708) (lf 117658213859356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 936833944711200790) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159665246360) (lf 8560027923010472411158) (lf 123159665246360) (lf 123159665246360)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923201055662084) (lf 112161460944936) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228309039) (lf 1130538761970434152) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 9002758795676143108132) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 7379508356586416799760) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 9298023803242437673012) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 1153029265873731592) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598572) (lf 1153055658179723332) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 117657945423896) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1130494775062216712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074081079438) (lf 1153011674090078222) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9335178535360133824700)) (node (node (lf 118208171548823) (lf 95668115193886) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543145) (lf 13959913552) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 101166076067876) (lf 1826971) (lf 1826971)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764806) (lf 9297969755648862617644) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 175926223028284) (lf 81372987424776) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 9003056033251550101540) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 9298077826646756917264) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 7527172402059630149686) (lf 15906218125) (lf 15906218125)) (node (lf 15638012041) (lf 9003074032256896827400) (lf 15638012041) (lf 15638012041)) (node (lf 9224480056519836713138) (lf 9003056057440805912656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 9297915703657241051164) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 1130494775330652172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027399313) (lf 8560036929110215540756) (lf 14027399313) (lf 14027399313)) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 109961766567966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 833265998702641304) (lf 1130494776941264932) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101304989) (lf 134151559610406) (lf 15101304989) (lf 15101304989)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 5829873768000938803216) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 1409068) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 107761266884616) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274537) (lf 7674728341350577111096) (lf 7047274537) (lf 7047274537))) (node (node (lf 95118293082253) (lf 6715371531134182948888) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 7896125303430559924288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 114358605185036) (lf 114912724082829) (lf 114912724082829)) (lf 974903)) (node (node (lf 15944596496403) (lf 7084369465202851627036) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505339063) (lf 1130494775867523092) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650899) (lf 1153049057888632852) (lf 16577650899) (lf 16577650899)) (lf 3408145)) (node (node (lf 10268876937) (lf 94569274638376) (lf 10268876937) (lf 10268876937)) (node (lf 1466539) (lf 1130511270958104632) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 134153572876356) (lf 1843297) (lf 1843297)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 8264961092519480180776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 1130534361642156102) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 134156257230956) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 6420241635954756255760) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 1425454) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 1153012773199069192) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 8707755023276515573828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 7527136356769936703512) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 14966988999) (lf 101164599672846) (lf 14966988999) (lf 14966988999)) (lf 2056427)) (node (node (lf 30238650343447) (lf 6715371534432717832222) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 1107970730551590934) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034024088) (lf 7305658333195195957270) (lf 15034024088) (lf 15034024088)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 1376296) (lf 125905692598437) (lf 125905692598437)) (node (lf 516143) (lf 1130537662727225452) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 7084369458605781860368) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 112162266251316) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 9002902895471056437256) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 6715326497336932417564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025331) (lf 1130512367248523272) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 90169885884436) (lf 1712209) (lf 1712209)) (lf 1720439936224313406)) (node (node (lf 100615985488019) (lf 98966650126366) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 15838961772) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 127554355527716) (lf 2056395) (lf 2056395)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 7896026213243641315372) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559295) (lf 9002677715489687502856) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 8560118003799113007142) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 138548129792016) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 112162400469046) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1153056753664835592) (lf 15772262603) (lf 15772262603)) (node (lf 68727329415221) (lf 1153055658985029712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14026940557) (lf 9297933718055750565916) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 936833944040112140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 9076626827968315326484) (lf 123709085556881) (lf 123709085556881)) (lf 3449251)) (node (node (lf 31337759301641) (lf 112160789856286) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 1130531060825522212) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 108863999754296) (lf 6510338135) (lf 6510338135)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 7526974222785304559632) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 7084360467899201519662) (lf 57727112224777) (lf 57727112224777)) (node (lf 125357748953220) (lf 129751499767816) (lf 125357748953220) (lf 125357748953220)) (node (lf 128108474212521) (lf 7674737348549831868472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093893) (lf 8264898033328603856920) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444521) (lf 117660629778496) (lf 12953444521) (lf 12953444521)) (node (lf 121510062301381) (lf 135249326424076) (lf 121510062301381) (lf 121510062301381)) (lf 135805189939383)) (node (node (lf 83417800140907063963435012) (lf 7527136358968959959068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 1130531059751780372) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 107762206408726) (lf 16577650887) (lf 16577650887)) (lf 3178773)) (node (node (lf 237595) (lf 7527055300772736909352) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 1130531062167699512) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 127556637229126) (lf 193520556818512) (lf 193520556818512)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 7527136365566029725736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 1130531063778312272) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 17181818990) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 94567664025616) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749897) (lf 7084369478396991160372) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874311) (lf 8707691939896383438856) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824868412175078228012) (lf 8707800059272789360708) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 96216999387271) (lf 9298023787849274884120) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 2064508) (lf 16308920467) (lf 16308920467)) (node (lf 16040730767) (lf 135249460641806) (lf 16040730767) (lf 16040730767)) (lf 1711436585126035516)) (node (node (lf 84022336846697872777953286) (lf 8264898036627138740254) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 11141341222) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1153029266813255702) (lf 1827037) (lf 1827037)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073957) (lf 7084333445201925619756) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575583) (lf 140754334695542) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 7305793448880598712356) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 9298122882434240004148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027399365) (lf 8707800026287440527368) (lf 14027399365) (lf 14027399365)) (node (lf 131407344877742) (lf 8707908146763358076998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898505) (lf 86871887822876) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 1130533257969762312) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750363153) (lf 114359142055956) (lf 53331750363153) (lf 53331750363153)) (lf 141304157438144)) (node (node (lf 118208171532423) (lf 7527091324072197799966) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 16375832692) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 135250937036836) (lf 6510321741) (lf 6510321741)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583082487942) (lf 105564659515436) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 7674737338654227218470) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 7084252369413516525592) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452175) (lf 138550679928886) (lf 11745452175) (lf 11745452175)) (node (lf 1679437) (lf 82472767504396) (lf 1679437) (lf 1679437)) (node (lf 139104664461493) (lf 9076897090125446414440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 95667980976156) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 1130538755796418572) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 7674737328758622568468) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 1261038683667202056) (lf 138549069316126) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548467) (lf 1130511269750145062) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 130854232637496) (lf 6376054815) (lf 6376054815)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 6198817656675055681552) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 100067235512366) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762355195910) (lf 17180983304) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1049465172316979368) (lf 9002947957855609290808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7526974222789667537028) (lf 6715398552731947221016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611218065) (lf 117660629778496) (lf 11611218065) (lf 11611218065)) (node (lf 130306960629957) (lf 7305649320498383061004) (lf 130306960629957) (lf 130306960629957)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 109961632350236) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 140754333892628) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 129752439291926) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 1269907) (lf 6715425583125804515368) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 140754334187576) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 17181491270) (lf 15101305041) (lf 15101305041)) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 109962437656616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 140751448268880) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 6789149506826970382372) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 7527055287578597376016) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745468587) (lf 7379562419573154644020) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 8560172030501967134728) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 1153049061109858372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239183) (lf 112160387203096) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864357) (lf 16845438984) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 7231862345302922264590) (lf 14966907023) (lf 14966907023)) (lf 9445872513900345131228)) (node (node (lf 100615582834835) (lf 6715389548831227346974) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638497305) (lf 13154607172) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 1153035863883120662) (lf 1810587) (lf 1810587)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 7379508371979579588652) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8559919828922833928200) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 8560181053094384680996) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 1153051260267364422) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023080250851336) (lf 6715371533333206204444) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025301) (lf 140747891343368) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 135249863294996) (lf 14027432137) (lf 14027432137)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 7527136360068471586846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 16846340214) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 108862791794726) (lf 6241755165) (lf 6241755165)) (lf 3277113))) (node (node (node (lf 10134560903) (lf 7084234350616960499728) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 109962706092076) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459221259681832964) (lf 1153003977105915912) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16577781927) (lf 9076734924254977064998) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 9297861658262689251352) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 91268860657676) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706416615604) (lf 1153056760912593012) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 7527082315773431414812) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1130533258372415502) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 9002947938064399990804) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 101715094462601) (lf 6715389554328785485864) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 1130533259983028262) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 108864805060676) (lf 15101321375) (lf 15101321375)) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 7526983229984559317008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 105564793733166) (lf 11342766217) (lf 11342766217)) (node (lf 14430052551) (lf 8707601867903835865096) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 9003056044246666379320) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582788) (lf 7084360455804573614104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105564794618024) (lf 1638472) (lf 105564794618024) (lf 105564794618024)) (node (lf 8117504253868195217548) (lf 9076626823570268815372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913337)) (node (node (lf 99516339626117) (lf 9298077833243826683932) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 828747553654112278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255833) (lf 17181098006) (lf 15101255833) (lf 15101255833)) (lf 3473689)) (node (node (lf 10478164998020038606868) (lf 98967321215016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 1130531062973005892) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 135253889826896) (lf 843877) (lf 843877)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 990895282651873420) (lf 7379517376979811090472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 1130517868967493702) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 135255500439656) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 7379454313390888255504) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12416524453) (lf 112161863598126) (lf 12416524453) (lf 12416524453)) (node (lf 14430036103) (lf 7674593206973476683784) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 1153056756886061112) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 8264961083723387158552) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 14027415751) (lf 1153003977508569102) (lf 14027415751) (lf 14027415751)) (lf 206716105719864)) (node (node (lf 810733705035423876) (lf 138548935098396) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813337) (lf 1044920335768289302) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034138776) (lf 8781388851895389683734) (lf 15034138776) (lf 15034138776)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599102173188) (lf 112161460944936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228309023) (lf 140753058881640) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1153012775078117412) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 7527082309176361648144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438154) (lf 109963242962996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 7674737322161552801800) (lf 128106595147973) (lf 128106595147973)) (node (lf 1067481769849749676) (lf 1153056757691367492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480967) (lf 138548666662936) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025196665124454420) (lf 828747552714588168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071978771065159822) (lf 1153022669206519822) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 210014640652382)) (node (node (lf 100615582834823) (lf 95668115193886) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 16846028880) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 107763145932836) (lf 1728715) (lf 1728715)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912193109417990) (lf 7084369473998944649260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 175926223028280) (lf 7305577260705321746440) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798663) (lf 9076843009546522525732) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 117657408552976) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1153051256106614792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007157) (lf 9076843033735778336848) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 7527046286976412385308) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1130504670935449612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 7674674278363839266836) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 828752501791981604) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353229) (lf 135251071254566) (lf 16980353229) (lf 16980353229)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 6346382602065745772560) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 138550008840236) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358017413317) (lf 108860778528776) (lf 125358017413317) (lf 125358017413317)) (node (lf 7047028777) (lf 9002893914660080746552) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479126669) (lf 7084306412609045069848) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468585) (lf 8265060184905422045248) (lf 11745468585) (lf 11745468585)) (node (lf 130305886871749) (lf 127552744914956) (lf 130305886871749) (lf 130305886871749)) (lf 7986667575)) (node (node (lf 29139004465171) (lf 7527091322972686172188) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 1130504671472320532) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 90170020102166) (lf 14430134423) (lf 14430134423)) (lf 3457297)) (node (node (lf 12416393365) (lf 9297933724652820332584) (lf 12416393365) (lf 12416393365)) (node (lf 1466523) (lf 1130512370469748792) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 135253084520516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 100066832859176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1130537660177088582) (lf 12685058221) (lf 12685058221)) (node (lf 133056612319460) (lf 135255768875116) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 110511187370119) (lf 6641602564839673528336) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 138550143057966) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 7305739390291907379208) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944845590604) (lf 9002902928456405270596) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96216999387275) (lf 105563317338136) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308936883) (lf 1753174) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 108861181181966) (lf 16040730823) (lf 16040730823)) (lf 2072701)) (node (node (lf 47830836387863) (lf 7084306415907579953182) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 1130538756467507222) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 1153012774138593302) (lf 778333) (lf 778333)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (node (lf 516127) (lf 1130537662861443182) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 8707691955289546227748) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 7379517363785671557136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 1474612) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012103) (lf 9076689871766028861448) (lf 15638012103) (lf 15638012103)) (node (lf 1648378493627318318) (lf 9002947965552190685254) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1187857) (lf 7084261378811794538524) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1130517864806744072) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 101165002326036) (lf 53331750395977) (lf 53331750395977)) (lf 141304224555201)) (node (node (lf 118208171532435) (lf 7896017198347805163550) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 16846258284) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 100067101294636) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559293) (lf 1153002877594271752) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 1153022670817132582) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 138548129792016) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142112669538808283150) (lf 9298077847537477845046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 78074720927756) (lf 13758980235) (lf 13758980235)) (node (lf 8389566517) (lf 1153056758496673872) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940553) (lf 6715398554930970476572) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424645268) (lf 1130531059214909452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 7305793440084505690132) (lf 123709085524113) (lf 123709085524113)) (lf 3482023)) (node (node (lf 31337759285257) (lf 9298077834343338311710) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 1130537657895387172) (lf 417835) (lf 417835)) (node (lf 794719) (lf 114361557975096) (lf 794719) (lf 794719)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 98967723868206) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358017388676) (lf 130851011411976) (lf 125358017388676) (lf 125358017388676)) (node (lf 128108541542600) (lf 8560181064089500958776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 92369177608216) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745435793) (lf 123158187999296) (lf 11745435793) (lf 11745435793)) (node (lf 130306155323589) (lf 17181016076) (lf 130306155323589) (lf 130306155323589)) (lf 135805928259798)) (node (node (lf 10182836929063844724740) (lf 105563585773596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 1130533258775068692) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430036119) (lf 108861718052886) (lf 14430036119) (lf 14430036119)) (lf 3195157)) (node (node (lf 253979) (lf 95668786282536) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 1130533261190987832) (lf 2056347) (lf 2056347)) (node (lf 193520556802128) (lf 129755660517446) (lf 193520556802128) (lf 193520556802128)) (lf 3178833)))) (node (node (node (node (lf 80273610948740) (lf 3178861) (lf 80273610948740) (lf 80273610948740)) (node (lf 999886538786652302) (lf 105564391079976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 1130533262801600592) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 135256305746036) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 94567664025616) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 100067638165556) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 1153022668803866632) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 9002947964452679057476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956871) (lf 109961363914776) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177462849682) (lf 1130481580922486792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16040681671) (lf 17181032462) (lf 16040681671) (lf 16040681671)) (lf 141304224719085)) (node (node (lf 84023517438318590189256710) (lf 92369580261406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542185) (lf 16845684774) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 7674737329858134196246) (lf 1810643) (lf 1810643)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284316102788) (lf 95669054717996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819292335) (lf 76974940848136) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 8560172045895129923620) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 9297978747454954586128) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 9002947931467330224136) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990771) (lf 9003056051943247773766) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 9297870667660967264284) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447573) (lf 1130534357481406472) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060552) (lf 127553281785876) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141304157438144)) (node (node (lf 118209782210711) (lf 100066161770526) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 16846323828) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 17181212708) (lf 8389402717) (lf 8389402717)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 5756068777307456864272) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981128999046) (lf 7896071249239915102252) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459221259950293061) (lf 7674521149379438624776) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16040911047) (lf 1153030367398641702) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 7526974227183351070744) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452267) (lf 8265105215404137693238) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 7674521151578461880332) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554908754148) (lf 1153055660595642472) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 140747891376140) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 8560181044298291658772) (lf 16309182611) (lf 16309182611)) (lf 3211529)) (node (node (lf 84122774184073) (lf 117658348077086) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1130512369261789222) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 134152767569976) (lf 778271) (lf 778271)) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 6346391609265000529936) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 7896026214343152943150) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468229558448218118) (lf 6125057697579801018376) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108541313192) (lf 9076734934150581715000) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7527046280383705464964) (lf 95667712540696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953428113) (lf 138551351017536) (lf 12953428113) (lf 12953428113)) (node (lf 121509793800333) (lf 8560027917512914272268) (lf 121509793800333) (lf 121509793800333)) (lf 135805122822326)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 10403102742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 130851950936086) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 1269899) (lf 7084360464600666636328) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1130512371275055172) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 127557308317776) (lf 17248821469) (lf 17248821469)) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 8265042157312772997160) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1130533264412213352) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 7231871364596804927524) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 95667175669776) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 8707745983091911983112) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 9003074065242245660740) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 117657945423896) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 738675560167014408) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 7305649321597894688782) (lf 16040648847) (lf 16040648847)) (lf 9445872513900345131196)) (node (node (lf 118207768879251) (lf 7527046288075924013086) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 16845930564) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 8707908120375079010326) (lf 1827027) (lf 1827027)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 7527082324569524437036) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 8707493781512778776584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 9076689887159191650340) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 7896071254737473241142) (lf 11611185293) (lf 11611185293)) (node (lf 15638077641) (lf 9003056017858387312648) (lf 15638077641) (lf 15638077641)) (node (lf 16443662515) (lf 9076897071433748742214) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250834952) (lf 92369446043676) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 103915996881045) (lf 140754333794312) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 17181081620) (lf 15101206733) (lf 15101206733)) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 105563719991326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 2097307) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369885) (lf 114360350015526) (lf 8389369885) (lf 8389369885)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 7526956208386795044880) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221259950268420) (lf 90169080578056) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15503777959) (lf 1153035864956862502) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452239) (lf 7896107289032050409536) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947084) (lf 101164465455116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 138554908639412)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 10403086356) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 1153035863748902932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293453)) (node (node (lf 10268893321) (lf 7084324435803647606824) (lf 10268893321) (lf 10268893321)) (node (lf 1564843) (lf 1130537658029604902) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 114362363281476) (lf 1827031) (lf 1827031)) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 86871082516496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749927) (lf 105564793733166) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 9002749773083725561864) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 1153049060304551992) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 7379508360984463310872) (lf 1171471) (lf 1171471)) (node (lf 95669055717520) (lf 117661166649416) (lf 95669055717520) (lf 95669055717520)) (node (lf 8707800064226900869260) (lf 1153022669072302092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986815033)) (node (node (lf 702645114753925252) (lf 117658213859356) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 1130504671606538262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430052505) (lf 6125057705276382412822) (lf 14430052505) (lf 14430052505)) (lf 3490073)) (node (node (lf 10478164998020038606860) (lf 7896017203845363302440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 1130533261996294212) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 17181573200) (lf 876645) (lf 876645)) (lf 3473761))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3195235) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8117414155484147122316) (lf 7527091329569755938856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 1130531063107223622) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 17181769832) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 92368640737296) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342749833) (lf 117659421818926) (lf 11342749833) (lf 11342749833)) (node (lf 15503777927) (lf 8560036922513145774088) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 7674737355146901635140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 100065759117336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 16040730827) (lf 90169483231246) (lf 16040730827) (lf 16040730827)) (lf 2072827)) (node (node (lf 1237015) (lf 6346436652957855711262) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1130531059885998102) (lf 3825655861) (lf 3825655861)) (node (lf 14362935448) (lf 9076536757075279380502) (lf 14362935448) (lf 14362935448)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608644) (lf 9298077839840896450600) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 516151) (lf 140754334580840) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 7231952429390097743908) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 98965710602256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 9298059832039456702516) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8560181037701221892104) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930401964) (lf 8560226107782356140102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745222791) (lf 6198817663272125448220) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 1130504670667014152) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065127054) (lf 7674521155976508391444) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 210014640521278)) (node (node (lf 118207768879239) (lf 6715425577628246376478) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825541145) (lf 15570526312) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 108862657576996) (lf 2056403) (lf 2056403)) (lf 3457321))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 100617059377319) (lf 7527091331768779194412) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 7674512142180183867400) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 1153049058962374692) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 123154966773776) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1153052355618258952) (lf 1663051) (lf 1663051)) (node (lf 8389566579) (lf 1153049061915164752) (lf 8389566579) (lf 8389566579))) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 882790748511567884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8560117993903508357140) (lf 123709085556937) (lf 123709085556937)) (lf 3326211)) (node (node (lf 13745439023113) (lf 112160789856286) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845361676440) (lf 1130504672546062372) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832738461) (lf 17181229094) (lf 14832738461) (lf 14832738461)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 6641530507245635469328) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 117659287601196) (lf 31338833158153) (lf 31338833158153)) (node (lf 112163609419908) (lf 114358336749576) (lf 112163609419908) (lf 112163609419908)) (node (lf 13282128667113555558440) (lf 9076680890955053170744) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 7379454317788934766616) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953444525) (lf 112163071557696) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 129751768203276) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575)) (node (node (lf 29139004497941) (lf 100066027552796) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 936833944576983060) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 91269531746326) (lf 14967038151) (lf 14967038151)) (lf 3490065)) (node (node (lf 12416393353) (lf 6641611585233067819048) (lf 12416393353) (lf 12416393353)) (node (lf 2056371) (lf 1130517868027969592) (lf 2056371) (lf 2056371)) (node (lf 193520556818524) (lf 17181474884) (lf 193520556818524) (lf 193520556818524)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 9297978760649094119464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 1130538759688732742) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 17181802604) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 6715389541134645952528) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524425) (lf 117659421818926) (lf 12416524425) (lf 12416524425)) (node (lf 57729259987013) (lf 7674674271766769500168) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590572) (lf 1153030369411907652) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956875) (lf 7896071238244798824472) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 114358739402766) (lf 14027382927) (lf 14027382927)) (lf 1711436585663037500)) (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 11007123492) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 7674674279463350894614) (lf 761939) (lf 761939)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 117659019165736) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 1130538762775740532) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 9076626836764408348708) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 7527091316375616405520) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1153030365385375752) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 9076734941847163109446) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 7526983236581629083676) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1044920334828765192) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535388905489) (lf 107762072190996) (lf 44535388905489) (lf 44535388905489)) (lf 17249042656)) (node (node (lf 118209782145171) (lf 98966650126366) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 15973179502) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 130852890460196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457327))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 819750800968704134) (lf 9297978762848117375020) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 17248559289) (lf 82472499068936) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 7674728331454972461094) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 6420169582758764707864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594852366) (lf 117659958689846) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1925323) (lf 6051198665889813790732) (lf 1925323) (lf 1925323)) (node (lf 7852564533) (lf 9003074085033454960744) (lf 7852564533) (lf 7852564533))) (node (node (lf 936828446616682632) (lf 7084333436405832597532) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 1130533258238197772) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 7674728321559367811092) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 123155906297886) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11584834534455200006170) (lf 828753601303609382) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 127555697705016) (lf 6510338079) (lf 6510338079)) (lf 3506497))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 98967723868206) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 134149546344456) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 1153030368606601272) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552966797) (lf 94568200896536) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953444497) (lf 1572928) (lf 12953444497) (lf 12953444497)) (node (lf 114912724033677) (lf 6125057699778824273932) (lf 114912724033677) (lf 114912724033677)) (lf 135805928259766)) (node (node (lf 86321931657363) (lf 105563585773596) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 1130537656821645332) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 114359276273686) (lf 16577650839) (lf 16577650839)) (lf 3277077)) (node (node (lf 1286299) (lf 95668786282536) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 1130537659237564472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 134153707094086) (lf 15101321425) (lf 15101321425)) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 105564391079976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091037) (lf 1130537660848177232) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 17181868148) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 9297933711458680799248) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 7305793433487435923464) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 9076734940747651481668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938927759) (lf 109961363914776) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 1130485978969063432) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 6125057700878335901710) (lf 13624729743) (lf 13624729743)) (lf 141304224719069)) (node (node (lf 84023517546404981246148614) (lf 9297915704756752678942) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 12349300792) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 1153030366324899862) (lf 1810635) (lf 1810635)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682362613892) (lf 95669054717996) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819292319) (lf 6789032397843495747592) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 9076680879959936892964) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 7527136352371890192400) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 7379562420672666271798) (lf 11611234445) (lf 11611234445)) (node (lf 15638012101) (lf 9076734907762302648328) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 9076843028238220197958) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 6346436651858344083484) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973625493) (lf 1130537656016338952) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 129752305074196) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17248813248)) (node (node (lf 118209782145159) (lf 7896026205547059920926) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 16509747227) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321693) (lf 101166210285606) (lf 6510321693) (lf 6510321693)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 6198790635077291409424) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 105564659515436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1459208065542299652) (lf 9002686722688942260232) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16040911015) (lf 8560226090190170095654) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 8707538819708075819020) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135041812513980596) (lf 1153056760107286632) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 7084360458003596869660) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 10403037198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055269986450) (lf 1153030366190682132) (lf 133055269986450) (lf 133055269986450)) (lf 3293449)) (node (node (lf 101715094462613) (lf 138549069316126) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 1044926383417786406) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 135252279214136) (lf 15101321431) (lf 15101321431)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 6641539514444890226704) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 7379562416274619760686) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504451858438) (lf 6789140484234552836104) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108407095464) (lf 1153035866164822072) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7527046286980976582794) (lf 95667712540696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953395345) (lf 112163608428616) (lf 12953395345) (lf 12953395345)) (node (lf 130305886822541) (lf 8560117989505461846028) (lf 130305886822541) (lf 130305886822541)) (lf 1112522164304265398)) (node (node (lf 99516339658901) (lf 112160655638556) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 16845553686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 134150485868566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 1286173) (lf 7379508369780556333096) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 936856485035114564) (lf 8389140541) (lf 8389140541)) (node (lf 17248821457) (lf 129756331606096) (lf 17248821457) (lf 17248821457)) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418941878276) (lf 109962437656616) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4362592287) (lf 1130534363923857512) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 7305658340891777351716) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 95667175669776) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 7896071253637961613364) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9002893888271801679880) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 1153051260133146692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 1245208) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 1130493675550572552) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 8560027918612425900046) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 9445872513900345000124)) (node (node (lf 87421443301511) (lf 94568603549726) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 13288824902) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1153049058022850582) (lf 1827019) (lf 1827019)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012546469894) (lf 98967589650476) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1441187619047702584) (lf 78074452492296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 8707908128071660404772) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 112159850332176) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (node (lf 14027399305) (lf 9076842994153359736840) (lf 14027399305) (lf 14027399305)) (node (lf 16577880275) (lf 1153055658313941062) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 7895963154052764991516) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 10403020812) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432081) (lf 7231862348601457147924) (lf 14027432081) (lf 14027432081)) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 105563719991326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992488) (lf 2097403) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 127554489745446) (lf 15101305037) (lf 15101305037)) (lf 3440955))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 9298077842039919706156) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 91268592222216) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 9003056034351061729318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 109964048269376) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 107761535320076) (lf 114912724082885) (lf 114912724082885)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 16845537300) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 8707908119275567382548) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162383)) (node (node (lf 12416393367) (lf 94569274638376) (lf 12416393367) (lf 12416393367)) (node (lf 1564827) (lf 1130538757541249062) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 127556503011396) (lf 14967038111) (lf 14967038111)) (lf 3162439))) (node (node (node (lf 79791760605864921497911300) (lf 86871082516496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 109962840309806) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 1153011673687425032) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 1153051259327840312) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 98966247473176) (lf 25840603766799) (lf 25840603766799)) (node (lf 105564794618000) (lf 138551887888456) (lf 105564794618000) (lf 105564794618000)) (node (lf 8707854109071898132620) (lf 7674737324360576057356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852597305)) (node (node (lf 810733705035423890) (lf 1277980) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653868811560468630) (lf 1130511268676403222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101141145) (lf 6789140491931134230550) (lf 15101141145) (lf 15101141145)) (lf 3375389)) (node (node (lf 846763051944411276) (lf 98967321215016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1130537660042870852) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 129757942218856) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c05450418cb20df602f848886f70dec1ed837ca07f00b409f8feea07b1894339503b837e06f40068119014940e63cf876190521d8281bc609206b15b42445033801a00240dc5031801206ea817c63d00a6090a816c15303920d441218823832e1e843bac8230ee940ae14a834d898602aa1a4c34d07a60d227a4c06b1e9140a62ec85f8954712d4313866c9473409c55184011471409e1fb83f107e6290a0e0c02d0146003c07a41bd838200440de5025a04a409c6d582671b9d409e135826d1b4540966348c6104d23172811ce171b6a0c7c69e5021988631bc18f8c5ca03f00dc118501d883e173c7c6501b874e0e8c47d46dd8992148236cc6dd0c0a1b62354c01301b23c2a353c6a90c061a9a80cc4bf0bf1405e2dc80c71f221a2c15988410f57209c3d550158d9a2bc2809c5270a3e02e4095501185320b3a807c6350471403633d86b2a01702c4078421987ae0f442ed8218a013047c00a500786c60d741f75005886e10e412b5003886a0dd2800c15503753ffe3008ffd8c061aca7fdc5a10a413be677c82ce90271f144094ff98c5a3cd27fbc73d10193fd601182af04453fce0aa81809fe302c40954fef816203d237ac7070e651bc637886090de93c6e0f88f1b0b5d3fb632d82569fd7164c2cb851e842f178410b4fe990a61f0e1e787d30f853f9e1ab884d0f7320c43dc4fe58c6211b27aac4391ea908160f782049fc70a7400a4fbd80963ef27f0c35304851f7e3a9873d8e7a1f7c23a4fdf826a37e27eec64908e93f6e02b84769fb30c241f74fd786960f1a7eac1dd1f113f4e01e817c9fa3195c3064fcf84863f363cd87529f9705742b285569f9317642904fc7914e1b344654fc580fe1e4e3c98fc3906e1d527e0c79b10193efe7d387ec9f7b11d403f8fbb8fbe20d43a94fb9893e124c5954b6f97de0c645b74fb789723ed6019846a8d831b041f74fb38c1a1c2435f85ae9f6318ac38a86a30e621b5430482e70d653ebe325866e9f5b1af436a4ab787260e9455b4fab800e1e4441a873a9f53107421f482f8cca285a3a5c74b105d3e9e41a87de9f4b166c2d684fa9f470d4c5024fa180b60292387c3fd0e1d3e7e03585209f331c247cc4f9d8c2a126422c4f9b899213ea7ccc6bb0b5d3e5e18c8617004e08927cac29b016e04aa07dc15502f903de07b800b01f53c1621b8f049f1b3e342f34f9383da10940c5820c9ee310747b847258dc21c927c8c4010d161c4a7c7c5e91f1b110c7c5c7ff10021f3a390c1f1042d06162ae87f30f1105fe2e28720815b05fc0068184815702b400480aa9f13016c0554741807a119a39fc0070e821cfa271c0b509c603d27c3c5e91f0b1ca47c1c8470ff11de641887789efb189c2324f6986ca0a0412a4d6d808e0124025804500863da46868d6d1b760b647bc8deb1efa196c6f886fd1b9609e47c0c365049d3df67bc8deb1efa095c6e583730dfa37c27bfc61704453da609a8047008a3da46b7850f1a053da609a8049008a010c7b48d0f1b7a0b6432e8f791ea63df46fa83731b9a1bf46fd4f69809201140218f690cba3d7a7bec27906ca09527bdc65104a93de6328827d04a50b7e05b82df02553dde18883ee9eeb193c2444f7386120dda7b8c3f708853dbe01e81809edb0a9c17f4f6b82aa06fa3ddc8230f753da62878d089ecf13ac2d74f65807e005240ec46d0a7611aa3b6c8370ed915ce41a881c8a17141428585730b5d3d8e31a803f08d11f6e3fb87da9ec320dc3c94f5f8ada12a424447998ad61bca3a4c7490f3102ee0fa80ba9ebb0b5c16883ee9433136c50c4f5b818a031c4a4478f8b7e132429e84fa8ea31e3c2f4875110053d6600981c28f0b3d643c24ee58b863b927acc8490ff13d5e289851d1bd13d562f081f1025208627a0c1ef1e813d4e32e82569ea316fc2a384fa8eb720a43ad4f3f83de3cfa3b7c8230edd205e41488169e9f1ae436a4f4d8e0e1c827a5c8370fad3d2632e82549e8f205c41487d89e8b1e043fd47a9907a1ea27a1c83b0ff51fd640087f48fe71d2c3f94f3983de3ce27a0c5c71e7f10241024f3d8b8a1402773c5c71dcd3ce62e48f389e771f5c41b880e9e73105c1024f378d9a0ff43884f358cf61a8a799c64d0cd919de30086ee8ceb19d430086769e631e0c4214f2f8ca61bba796c84710713cae425883b1e3f0fec78f4f2986fe3c9e1f182e29e4b03ac1024f238e0e105434f87229e43097c6d94f1f8b7a1b34388474d8e9a1d9409c4f1d8f921e0641e87808ecf3c3c21f474f8e9e1d9a78dc15d042d3c663e487b3907a1eca78bc3091e2b0a6c20683ee9e2707ac2de81fa9e230e64366843f0e1e3c3e41d87c89e1b103c0bb82029e170814100840f03013c2618383569e0f16f43884f0583e2068410b4f038c6211aa780c7910f3720d43cd4eff9dd2111277ec8531df710fc3e8c7510fa1201639e88050bfd3be6394884f0f5f209c3d747ad90921eb277bc15500293bd60f882189de708b414b483b907a20ea778c7c71ddf21243c24eed90a21e36400878c908f21244234eeb88863ba642388490f8d3b9e0f780ef1dcb104c1024ee3883a3b861fa81eb0886030c3e781fd0f071d3c3c147638272111e3c0883d0ec5080e0f78202888b111c1e484449dbf07ac2db83f503f517b60f685cf083e08322f5c5ed0b1a17aa76ec4cf0a3d) (ReplayFast.packedGroup 6 0x369424c8daa8e871d843a1514fa0ce11da39ec025223a18ec39e514d84f60174859514b8f821f62456c35104c6281404e88ac9b0f360c6bf86fd1b0d45262ed8214a28f013c6958cd91aca054c01080af0e7d450e89f9142a28b36846d1914506a235928a2d14504c636aa8a2d06d1b4d450e01990f708d6119c8a0c62d21d944fe019911f80be447a89ec05f1ee944ee3258522a273189c23551379012148a89ac4cd01753ca621a8f28a267178410a513186a20d4c6c3512f89ae116285ad0b508b144b63118670a257341c0988cd8a2533cec8914e359c6a38ec24c8e32a24f448c30a8029101e3d2c22d45898bb21622892c4d10a49448e30a8666a2431954244511f891218042355061a0c241da88ec4d71f3938d6249848d1c6941be8378fdca23718b423451199b561bf46d9511782aa41e288ac1dd0b0d44262ce85a50a41441e1e88376a1fb034400a50dd886e43362ed8ef4a18b170c10050b385b6429e32b8252a12f176436e476f8ede001a83cc1bb037e10dc838c5e11de9418e32e8488a077040439f50178ca641c27e7c27921b93ec6030903a9e4b09847e74f0b83de3c2a424c641219920f62009016906b19ec7d8483180c64422414c02d220d209e02c90fc9017079483148098c964312400c053214d1ffe31190788fef015c84b47f180ae42ca392c5d10e4907ee0f581fa841f07b410747d38b8e3c920fec1eb03f907e60f581f8841b07b4106420b83da082a3b4c7d30ed11f1640087fe8efb20043be47478f8a1d1a3acc7c50eb11f963fb87e48ebb1fdc3ae47eb904e1faa3d3c8270f4d1d9641387648f6b20c43da4745907a1d123f4c83d0fd11ede42487b68f8320a43f8473b906a1cea2ffc80b0bfd1efe40485fe879f1efc1e747bd8f820f3a3a2c7bd079d001e3a280068e871d0c003473b8e76001a3a3c747000d414e38a862b20a5444e30586a2a1230144848506583ca419281bc069206d40ae0f3902aa0ef015c83b4ff58c363fd27eec0571fb905fe383817e9f2f09a47cb4f5f80d23d7a16fc06305bd3b960f78ee482bf07cc0af46c38e121b0a0ffc1ef03fd08060f78200840f07bc10346878e161a1a38fc7070e3d1c76383871c8e371c1c38d421583e2085210dc1f10435084e0f882128e471c1c3914f0788063c1a2bac6590ae93da60338f68a133018c84c4f5380d63d4a791c5c51e45444602880571a2d443e2778468a21b0f8c1ee83769f1309ec0a18f88a217066400a510984f6050c0535107851e44160a380a2a207042c00a510180ba09ec16c8252a1ff165c29250fd851e050c05150fb828641aa87cc4af0ad6410287bc5930b2e148284ac62d21293c5e21a8f16a1eb0c5c0c050f380ba09fc84147a58f8a1e92878c28f089e0f1a869c26321a543be057810486b30d641f750ed899213fa875c6530dd93f067e08666a1d300cc25c9042a1cf19ec76e50e58c763fda7c3c5cd1f0d415682a8666a1c716942bb50e18cb6094286fc4c90a3d437612a825306b23d72354c5c70d51431e13c90c6a1b73c7421e50d99f3216bc0ae8556a1af05642d750d585960902869c63d2149423e33f908ea1a310441f750cf84f20d941e250cda1220b2c83747df8c761f7a7f6c12f00fd0dce03383731fd9432e31d84748bfb17f433350c982420052863c3651e91420e32d908290271d644098666a17f078485f503580d240d228dc51b0b5d15d60348575091140b6029902ca18b0a4c3384527852619d2291c5230b3e149a861c20903751d7e41a875e904320a441048238096071c0a98822a147077c851482386aa156c4119076a183078c85fc02f015141f6313907ca17b00e423550bb8ade161a842c64f210942e6303866e86bb0d3c1ae83ab048a0b2417c50b78d721bb241bc837212142d62fd8474a1670d4483b50b183c642be01780a4a0db015c8369076a15b075405450ab805e028a854c057010a41b683687a4a10f11d441bc1070ec21f8a3ebc7d7106e015c8434771906a1dc2853c5fb214b0d44121509580724252851c56f06d206f2194c33506520fba850c4c90a49427e33c869086bb0d741b182c0a13b15643784217842e3fc284dc153032d40d632784ad2069426616c8f78a12f0d54823907720c341843f2509589ee11a2849c4f509ce16ba842c627210942463208474a11f0b4c15c80b7816e0a92846c04b08e9422e35e83ee86e30db41b883ee900f20dc40385fea113193c25286270ce5421e3f08fdc9fc30124042c6471fc1020e33d86a48003020c0008084a10b1294336508386ce09527b5c01f08b5075e0eb8f6aa0a3414435050818f021e1a7e1cfc30fad41fe3238355048541f601e9074a0f7194483cc27d0cdd41de32482429ed319447b45075896e11aa7e7c1cb06a23f3c0415073869e156437950718c923cbc378860b0ab21acc23b82c920df1f948308240a0db1f143f38fdca0d7079c14780aaa0d3002478142c185820adc1f750679e961f82832c0090022418e19d8180a0c31fdc3d1473d8e7a1f5282fc6531e5e417630586b2a0b70b0c27b80f4a0b315a482bc5650b5d41567d3880ca0a71a8c828c60b0da9413e30e845a9f6b129c7da504d8d7218c4306504b8b1611ec2c250498c623eda002c047032e0014040502f86aa40ba823c6450ab611da822c0810eaf1fdc3ab504383ba)) (q (ReplayFast.packedGroup 6 0x155a7f6c019008a3fb28c8c56d0946418a8c7c285067208da8c6c0190c7204d48c5c81300fd462631a803f08d5461e26f84eb2305461628291838ace15842d74d178072345a8c0c1c70101346e31c8d1aa21f189c25a910ea2ff00f4781510f8072443a71dc2771c75146e28b851aa2fb0a2c314917b866e08da8bac31b22e945e6312866ca2ef188422c51758c3e0892897c621225d45c63209170a2e712d43385171803204d47de516f89961a1a8b6c30906f145ae32182408ce7189c25b8672a2d30d44502516780d63f3a7e6c643009204cc165807f1f9a09028b2c4bd0ce9458e3279161895a19ca8afc0af0596041a8aed15b1f9e180411b8235064e0ad47ae83ef06be093a8adc2bb066608c28a8c65d04a5451e15a83eea26301148488fbb00f944ae02e80a8a25307747d0511d86a2238a88ac4591e76199a888c02906320892852c053214944163198236a1eb0c2421a8378a1e7180411a50ef8c9e19ca869c0e709f9430e0ce815ea16b016c0ed80a8a14f0a34018805d1c75415631482349f6b189c7da50178fba1d241124ff7843e39165e587909c83192c3364e3b8ca218a471bc25504a608dc78b82349c6718d411b4e2f8c6a08d2714d14d0a45389e01984669c3f0af411a4e1d806208c26d6c5dd214136167b083870449360e02e827b014536067b082249acb17843904d21806612ec0534d1d82ee103c2e382029a2f13bc2334cf38056185c333880f1e963d8422c822309a60a9c81f4cf1805643d411245038c7a099412044fd89fa165c2814cef8052115a170c2e10cae095a667c2e1214d1fbe89488208fdb10dc1bc419382a607240c940038006341a29cc02509ae14e43f787ed1e963e9c85a468386120d0a293c65b04a504162ce85a50a49000e00185271b52041434184c300a2122c8798db30c8a11d43f08f4b04fe01746d584b903ce36944108d1d19b11a0e00185270986368c6d586fd0dfe36cc3418db090af168c2d685208fef419c848473d8c0e1a82341c65b216d17f6341845381660a921aec43320e10546325835c8007341c29384c30bfa149c001810508a636846d585270972122c6d48fdd0fce1e943f0864900a21cf40968131225636946b287f7005a347486980111b46202c0a8473d8a4e12e42458da91fba1f847a58da510421cf40a38cd88e7b149c2458da91fba1f847a580510fce1e9425c8da51042192439e8da310ae00bc051906502a32e3c5c88cd91b621be46d98db5089e054242bcda90fef3d2c8a38d2b00523e7426984d5199d1d1e26a8f9c8e7b098c836839310ad114e6d0805109163f743f387a503ce345c6d541058a4e12bc6d34101a29614e2001c5fd0a4e122c6d4805b03ba347489587f700a233c40018e210e7a33ba001c52708a601446d4805b1a3a44ac24586491fba1f843f187e71e961d843d2874702021854082800308b533c667884b91c3933c6028805b1a3a122c3248fdd0fc21f8c3f387610f4a1d1c25c8cf1020243ba3fbcd210fee077402d804f095e33cc71d47f7895e1fda69fcfdd1f7e14da667cdad058607021aec6230cdd05461e2835d078d04067a5804f041206ec0de900102a20d3c12281010e7e34fc6788029199d34fe41080211a7d3466227830099eb113c1814cf39a3233ca3a3c05b1a3a33d40578105041206ec80081511a8200843a34d7f8b821c6a6bec7811dbd0d6e1ad81be9a3f014c8694d19815e20840128d190fa9347601691049a331d7c39d810502a2430a68bcda321a635922fec2930bf91fde25c8e328bfb149c12c848b051e17f43fb8e211c5645442578e3a8fef17f414782590a4e122c3fb8d171a320d4483684af1a391fde2fe85270fee347c31d8d21895e387a68fc4b91c3a18540268259091612bc70f8d1ba0aa11d23fbc28f04b2122c25c8d1b095e38a43fb906d1c5e0d3c3784d1b8c7a013412c848b21a61e8c3cd87e5101a3f74257915c8bfb149c12c848b0bfa345c68f863d095e34748888ff71a352f2e7d38fdc8bfb0a3c12c852709162f2c6c18d7d1afe013c31e84af1b0241b42fe834f202e44c25e5c28f0a4e023c0508259091634848ad8d8517962f2471d8e211c5601447ee8849222a41b43f38e41069e0d4c3d281bf037a3914120815d0ca644726c2c2591c4e387c70e80510c76361423a4e2784b2445471b8e291c4e38f67ee8d859f4e361271bc04f04b2457c1218085069e38f47ee8fa7101a448c3788e369c7b1bc471e515f8f461e6c3f2880d1fba45768918e32a2b712e4293511d859243dc2f085af0d021aca6c2c80d2245348625785269a37199c89186131a3641246904821804a44723cfc18f08ed17f66c18d7d1b0a013c16582410f3e1e6c410880d0bfa1ab28a2c3d106fd1d0e3a181068a4f149c2c351198b3e17e288ac63d0c9238ea6c3c6011f6d22b632686728a4f44646c388ad222a149c0169145028e456602e827b014d45160f39144a2af102410151558866084a8a9c437042545461a8906ca233017c8208f7503ce44646d151438616057a6c3cda91b0e45448a98da8a23f193485b4d879b0e22b401684670dba17642c04d87915a00b488f48ad99b236a488a914303ce455489588ad1b4a135c87b8f9b15ed22b602f90411eea418c1bd8d871b4636ac4568da0a2ab45448a9cda7091a36928a8c05f1eea) (ReplayFast.packedGroup 6 0x40643758584812b4bfc016802f006200cc12c85ad0b46166c0a6809505ea13ec98386010d423f5c38a85f90b153f5e1eb83e51fad4c1e97f802f006209641eb83e5260e18ac7eb530787ae0f943508fd725320f1a97fd2ff25714c169808002a6070f5c2cd86a70d4a18ac38f52ff80be209c97f8856a6032e4c12f8ba6a5ff053412c92fd897e02aa921c2bf2485463e319918e914b18a414486709013202429447938f263e5a446c88d019a2292966c63125994bee780822288eb124423a52f9852245920a4c14925ef00b405352f5a16614927e2cfc504454bce2d685a303ea07c409582dd0a3d4bc62d681ef0b3607d407b80f1007213e2000c26d03960002972c2d900c642cc97252ef84ba01fa976c31f15514bae2ea820ea5d3196424452e78c22099433352e58b5a168c96d851ea5c712bc28f52e1826a2cfa96fc5bd08061c4a5c5c1910dce2e2a96ecef108814b6e0359150a31b127c30b826b23194b662ea92051dda3e4a8b8c49522e11dbe3b7816ca5af192481652d583e607d40198014a5a716b42d192d182a2147a967c6510cdd115e7a58456a3c717548f152cd89661192140c65105014236320908c85030a0433752cb8c461a94303866ca53700ec94d5087815e421a95fc62d257d4b1e31692c6a59312cc95f52c789da020a962c1f303de00ec0be52c38682060a7e8c67b1fa14b060f981ef02f94aee31692baa57f13b423252bd83e607c42b681baa57713b423452b983e607d400a52b786a627ca95ac1f307be0f940f881bb0386077c1bb52afa55e3fd2959c047038e01ea958c4db093a1162957c7970eae1ef2551c64b15454ab622c8fc300fd4aae2e7927aa13715641a78047038e426a954c65104a52fde2b583789697107c2204b479696136426a8b4696972d2c26d8bf6a54f18ec7de4e378cba01ac71b52a5867208ca951c0cd03f91a0638586810b5d4a862db91dca53f3ce401a9264a53b06b40d98014a5370d0493652998da21b4c30652978b9a485c7c185e6a52b10dc2ef81b50e414a4e30486010db54a4621b81a104254a3e2ef81a304294a362ef81a30e414a2e21b81b104254a262db9276a50f16dc93b92859e8a179a941c5b724ee3d142f452818bd604e43b4c769100549fe318917f08d649f60758206a4f7083c3c2c7850bcd49e64238eef085a492c10786ab01fa14a2871c5dd21c614a293bc3ff018607f2753c4330e6d3a467488cb109223a9a93ac115090a148a939d1830a4149c620b871ea453172491452658b924992937c53f1f3549b63198238a4d317249345245881e4912935c5c31e1949a60bb9264a4cf039479c5265882e080a931c43f24c33ba439347b781ca08023d8c7b70f6148fe2e0923ea4bf16d479b483d853220f292ec55302bd496e21882fca4b3121436e525788161cb46415255880a0ee4228525380c6093a928c0cd0565493e2e091eaa49b15d48318376a49710b42ea8728a49305e400a524789a202ea922c17703fd490e3178234a3df05848f752418e5a1c7c7a691ab8c5646ac352523f8e5a3d3291ed1830a514176304905c9fd31b8c1838fe90e4d1afe35f8556a477170439691eaa473101422852378b8647aa91ac067049d48ce3178232a4631024228522f8ca61aca916c6330c5e1c8a915c0e51e8148a620b8f4c9f2316e47c85227899213e2912c3cb0645488e2438522a443175c2fc520d89a2483290fc24b200547e62e891f8a43b1b843fac4210e4d15763fa855ca43708a41858342a433211c90bc5cd2395485620980e303fe05bc0ba91c70b2e021c00a8fe32427050c05d520f81be483a908c2290685483e0698014a41b043c05d520b86120d1a904c62d08d5481e3b38710a40b17548e552039e1e1c4a900c5c10e3d47fe2e18ee5040600d406b816f00291ed61fe87b4a3fb195c12851fb8b86080a41fc413107d20ce3e88832a3f31b84393483f8b86471a3dac3230f6a20fc38851f79e7217241618f4ca3eb05dc1a351f381c63ce28f8c4830c1947be3628346a3db038c0ff51eb8a8a40a28f4c84323cf1f142f251e58bb63c128f1c42d0e4e3bb410751e19f321b6a8efc8470e4d47760b381faa3b7212c8ecc83b1e6d475e8199042a3ab1a2c4c251d39e5a1c428e8c7030e9621328e7c5c322ad47363738726a397109c37187268feb1fd442851c98c6608ca3f5c8410fd613728e3c0e30409471631586d70c161a828e1c03b046147060c386df06f146fe3148232a37b170c79f4d8b8b860812641c42f07661142629c7650f1531466c58c5300ae01546284c539b16320c0298c529b17011c024804b1b1546ee31491b9806208d289ec4b1227946de0e691110f26000277bc0611ded46d63248240a3671b6c36a90d186124342170c06305c1140e30b801d0eaa1d4c7b0879b1efe089428183f905320b3a6b6c5df0e411ef60408d6d00010b3e31e80490a06090c1838423059e1ebc3de51b1825a3ef2667c063199d46be3148faea35b0c5c11251ab8c161b6a81dc0370469064e3a987710f361d541a88153047e40ec0c951a988960fba8d3c4ad0ce945f601d917c99e3188467851a58bbe3bd28d1c009046d1af635e83149c6f18d401f8e36a34300ec3198341046d467e27a919d8072119a8cdc4a308d5466631a803f08d9465e3e48440a32b007c040519382b2))) (q (q (ReplayFast.packedGroup 6 0x4ace30f92d088eb012c23a51f780364aca8fac40f23e9477620a91f6a2e70fec8ee47bd80321ef2897c62722e50d6e011912e82b7056c1ad505b8072416a951c3ff25454ce62ea9338a39b109c8e653338bb24cca98bc403262d4c562df9314a2ef00ac8bb512d84fa44b28dac05723694af603492bca54b18cc952504f8052413a8e3c413238d466e01e919aa2b70a148ad519180d24642823c055208d4d1621990cc9e230fdc78847d383de1f4a97ec5e126610cc619892fca4e318c497a4e2f807e38ba91fc40b247d46ee2e49270851b0a348dd506380d6418a807c03f201d4d0e38381ef082e1c8c34d86950b5e1544306534188664a32951c5bb25454cfe2dd84411e3a4a8a99ec5b707f6179c7a292a0a677081494f80f4a67310b439351ef880616f43c0883b03f647bc7835337848e400a8e6c5d123994cd62e884210dc249849935333899214f4292527f88ca171c93f530d8b764c32998c4390252086a2b8c6590ae21222997c5cd0bcd45068a084faa3ff104c8ff532d81c64912995c7f90bcd4ca62e585b70bcd4c9e1d28444a2a706d48a94185830a08323b7c0af00421dba992c5d3031a0832991c119029d4c862f0931f82323bd298ec5e726373e0c3935319834210dc1ba53178b7a07f298ac4c90a7a13fa984d3090a494c4e01e9208a623171c102417f8d3e05fa987c751041d4c3606281fca6133fc4032851ea60f16cc2f4530380620a1c92152ff899216bc275852489e7139427985aea5fb055c35e4cf19ec233c297ac03d08d94bb6015862108b54b962b586f0a0a318ac82852d38bee1cba8e2c0690aea4712968c31f04494b2631692c8a577015c68d52b580d247162b692b49f833f0412051b78a761b72888c0610385405e310802b202d42e60c58b74a0df015c837484980ae212280bd04f063e405a822c02b22ee134c828427784ee0b127cfcf9f039a41143cb506f8c9241ba7ebc621236d3e7e31091109ecb1e443b8819699eb18b401c84f708d92fa630a84588943128495d42c5806e0b125ebc44f0e612e3e5c7825d17252f3e01d9242978b00fc9214bc1812a2eaa597c06323892c965928bd717d12c9659292fd165d025604a82590b5a166c5e28bcf178218bc92182bf006e00fc27d8fd716424b9467a4b21a5fe2cbc5908263164933d62d68bc51782096492180090b464bd25e0cbcf178a025412c85ad0b462c749728cf5164a4bf45e08b2e99eb2f1412c8095179e2c7497285ad0b4633d45e08be899eb2f1412c8095179e2c7497285ad0b462f5c5e0d12d095a148258ecbc1163a2c8412d8b24979f2f1404a82590b5a168c5e78cf51eca188c9684cf584b216b41eb859b0c5e490c15f8037254a00fc27d8cf50e3e1a9a7b2c2590b5a168c5e492e525ea168c2d68f9f17912f3e12c8bc525a642e41618259179e00249218bc5012a3d945e450b984b22f3c0049243178a02542d190b925da2f2403580630db94bb612c8bc525a7188c8b192d2a17309645e7800924862f1404a81ef03ea03e47b28bc90c463f5a7b2c063029d2f3e5e2809504b207cc1eb859b03ea2f3c9819243057e00dc7b292a525da1a9c38f844f05f6046c0a74fd7a1723f5a981cbcf178a09642d685a326064b468b192d0a607096404a8bc921662f142d185ad25ca1492960c03d25812f3e04a86230c5e2f3a5e4cbc926062cba976c5ad0b36038427d5083823600d40a74bcfa5da2c625e2d3070a862f3c9848259178a18bc15f916504b22e9c132826d17262e5c84192a517721be45d94bc5a6124bb4984825917892f3e98482590012490c5e74bc5a5f22f12984c09516314c1e04a8b1904b24c1c15f830326124c2e2278bbca61309648b29305972e09b45d352ffa5fe4c12983c259179f4bb497c84bd178b44b45e0cbc504ce09845e04bc5979e09745e252ed971e09ac5d34be997d209ac5e24bd784da4bb25e4d30717ae09745e4530784ca09ac5e0530597d209945e753039642097c58e53018c5a119297fc26d04c22f5a97ec26904da2c72976cb2f04ce2f22896c651225947160fa81f105b204aa843c1d501450b1631782c5046902568e2809517261ffe32887fe812b02545cb825904b6421a8e2c09504b22e5c5d38269210d02560f38094a10f421c5c7409584b2421c04a81f303e22dd402d81b906ca2e3c34c9300a10f00c49214699898619d204ac25925fe005c0198031005a00bc04a86030c0e421c15386990d2e2cfc5c78b9b0c4245445d184d7238a089c3cb87db22ee20842458671174d47165ae8317063e47145d95087a5fe00b40178031006609648a885ad0b3613ec35383d707ca2cfc5c78b9b16ba2e8c26b8bbd0e2a0d2c9768bb2812b4bfc12c80950b5a00cc2cd802d005e454427d803107ae0f948439302a2a3053497e5087889e1a9c1e3871506953f5e31186a48903188c8774095a5fe00240188259012a12047eb82e704a609640558b8f09864c027ebc0ab09160024016830105922cfc25784c3097e2e7c5d392f31746015431d8b570262421a240c09525fe00c40048fd704b202ac0fa81f105ce04ac98384ab096245442409304a60f07c40fa812b04b202ac25f88569faf180412c80ab25fe00b401983011fae1a8425f8fa49faf4bfc0178031030e09641eb85a307be166c1f283c7078a0d2c126871506fe) (ReplayFast.packedGroup 6 0x1a82a31c3cd060a518c1664357870a0d5aa62c38328f143fe2c990fea8eb1084a3a54c389560292a5dd4bb0e51530694686f0a97f004c07954bd87e252c29d7c3f5275d52ee201884b10a652e67838efaa96f00b407954b58c021acaa59c30f06f11e0e2de8782a9631084a5354038f8e1d3e42391f88d9f132416d94030e9e1492364c6c90d9e17faa57c64f0c1952b62f083d11de952ae35c92930ddd52a61238f28a94f0e642204f0788063c1aa52c30f266d3f9e21386e71fce4732a51c41f08853c4e31482368f071e0c78f4f078f0220ec789831d1e0d52863c081fa9c6700fc719478390861e0c8b9549f801a00440515433a866373aa4ec037006a0d0a56ac6e315a95156a2a87c6a93714a423d854ea93300240be549788225164391549588224a64a49c34700760d12a48c00f001203d2a47c6f11d0952362e284c926aa11ac79e53a9845a4ea2a45c5d5085a0832a44c02d22b14bae21692eaa90f1ac40188342a90b1014a41c43127c150e6a1c82e2a9030b8c7a49402a8ff098c645547d85120d22a3dc2a101b244d2a3cc41b087951de3148625069151d677e8728a8e70a8492346b18686518411a46a38c5e1a8a357c6af0d621832a38c6070d4551be0d881ab00294d9e384936698bf31a462f825f18b9452e8a58534a4fb171c207927ca8db1ae433b86d4a8d70eec17c54698aa616ba9dec5e12779519e1f98442a8cb1774a01546384760dd23a7c53b20c51aa620781ef0b8e34743e986a90e9e4d228f8c5250a46133c8f8503ba8c240ec1a151c18baa10b47778847238151861a18633068d517e36f8576a77f17849df545d881e05ec1a4803703fd516e26880f4a6a30c249a85459868a18bc9ba4c53a3ea0f6c92a413798a604daa2bc8510f1a4c92a2ac8472671514e11d8376a75b05e49d654518842110aa27c0610371513602c80a2a89700e480554499fe20024805544789aa45daa22c4331de9510e96d8522a88319643774c878bc23c12640c78310a1111e061844698eb320463a8269190d4fae9f58c611b6e09946e7543f8a9e37f20c2c5d3030950f639b8f4ca8771724932833b0e4550e67a48528a86f067c8995435a4e23722a19c25f1b6d50c64239204a43f069490f542f88661142482c391074e2412a16c6570d6550ae1ed8450a8530afc1a25427801e093a9d0c6df030e4e82a12c59f2847035c05d542188064c32a0fd0092265507637091e2a837100c789541988fa148aa0bcdc706a6376256ac6e115a950562478ca4a8270c241ba54118bc2503e39080611de95036206817b01d207faa05c0a3280e00bc0ff540983e2085c1095407805a028aa02c5930b2e14a2a01c4c90a51500623d93ff8bba147a9fec02d01494fee07f8c3ea78f4f1c6455305a60a2c629fcc84b23994fce02c93f301454fde32686eea7eb016405393f3801604aa9f8d03300b6028a9f7c5570b5d111e98b8447026d4e7e2e9842d239a06449cf53eda7da099c1308da0a7db317c12d8c5ca7d74fac131826118d14fae6df826d18bd4fa621591f8a7cf01cc1d38c60a7cb0cb41f753e386160fba9f0c72f08a14f5e11e93d6a7b70c2498cc1a127b64c629efce4d1916099c71253b38bc21c849d98ef4a7bb09a46d053db86f2196c12980630425340e03180671a054f6602d81be8e571b7c39553d7872236da9eac02f06913bb6776924aa7a74d4c42253c9a3fa4f229e8c5d51f254f3e03390e2a79b002412753cb8b8e43b29e4cf5324a6148a9e3cc7f04be33029e2c30b02aa0d0a9e1c3f70e214f0602b84788deb1bd45df53bf87b60c2c9ded0091de94eee15e93b0a773177483153b78b5a1a1a9dac6530ded4d2e206934b06854ece0cc9008a763132428093552311488e35880152192488a9d7d38126194eb61168348a7570f7416353a982f20d0a9d3c3f526194e960ef8720a74711ec29153a1a6724e7e776820ca3834ce48e0820ca73b16542d28500a7370e8c22253999e624c5a9cbc5b11e194d962ea9364899b133409d510b833e442a9cac059014d1d363a6878aa0130494804538d8852083a864c1272191048e2de8403271a07ea08ec12302394e4e1178179069149f60bd927ca7230e3c9c7535781fe10a49ab538f847a36da9c6cf311e0d4e2e7a78344a7133fc40048feea70f019c12953858daa0d1a9c1c17302f600529c0cf1d08854dfe0d092fca6fb18cc36a537b9de2083a08ec11d00294de60b88014a6ef0c343615375868a0d1c01d82348efb1df43e75373861600523a7c173002913363a787ce8997132c26682a4a6e3166c2d692f109fd34266848d0704be34429b6c20326da08129b7c03720a94db601a80f4a6d7081410180351fdd4da678e84449b8736fc6e286f91b854d9e18683eea6cb03fc10753638c0a18043795361a6960d2a9afc8170f29451e2068327228d13c62e38dfd09e208129aec05d049d4d6e19383eea6b30e946ec53578ba6083a9aac53b21d94d4e3e88442a6a310dc1f74e1f806e387a9a7c7d1264d4d362de9276a6970f8c16347ed86121fb29a4c40f04054d1e2ee85248327014c0c952e7891a439229cc48d0a714576139915ca577124c95d52d18c7a4b9a957c023255d459e32e9166906f014441b4d1b8926346a3f7c4990fdd3c960248f248d53002c354527f8c6249fa8a0c4c92281)) (q (ReplayFast.packedGroup 6 0x11dc24595f3092e57d68c495daabe7122c1438b31091e46245944a758dc229d2af8cc0309222cf29fbc70927ed5776aee8bf12bdf1bfc61755dd8dfa5772af6cc192bd71bf45f355e98dfa2f8aaf3cbf30dfa30caaf2d5e5092612645fa55e5980a123c5fc55e38dde2f7a7d8c4af0ada07747d855e18e161c2431a860cabbf1bfc5ee55dd8df22fbaaedcc0717f6124459855d98c2a184c5ff514ba88e13548a555b1881656c213ac05d006209d405355d78be6460a460c8cd0d162302aeac40903fd1a4633c82af0d213f0631e8fc0aba7317c13582651b414f0e21085b52785574620f85cf1f1d573e1c69478ab9b176c2198720a15b016c01790acab970f941ef8374a7bf4f7c130825b18fd572602c80a4ab8f0a249b752ef803a4bbaae2c2bd1c5d4dbe15e936e9fb719247ed55c38c822012ae0cda31b6e097463055bf8056089aaa9d3811dbd498621085d124c2554aaded1e70fe91a4e33c8692ab77298c3458b0295ef2bdc45e852d11814bdeac292f6ab734e54294531b8b9a4c6aa4cc011293156d6ada8a1eab6f1014aba8450ab6b23b403a8888ab67062c2128e4aab631cb438f55af8b86081a9b0c40d04524d829e1c3f7265e4c743fd880310761f449e186fb088145be2208f8b0bd51a5634a916eaadf55bc2f555ad885a47e2a53c3f1294d56ae1fd81faab53018c95455a788564c72629c3b918a552961da94a4a913051ca4453ad87764eb2ad2c409285d4ace01392b28503189414052a187f64a82a39c12128e5568e00e8da8859f0994167450384ca140a9a1c5c9268549062e09240a08b18ac82252738bba49ca93cc5d524f13fa62138fe8a49b01a49264a71884e29c286dc3f521b53e162e68f850bcd56862b69586ab3f0d148bf83428e231004388559d802605f2acdc52509a203e2accc3ff03f926c68e689b0ab2f003c00480f8948b4a5c5225595a546291286dd0db03f9430e0b890c2ab27211c9f44f319e623e42ac8c71310861f14997558f883e4c92ac6c06720014e3607f938cab17178c2c555898b4216ac29254618b3a5182ac3c06909115616007800901e1560e32e860cab0329149cf8a54aaff127c442557daa2a119aabdc601091155e62088722a3cf479c428531ba63617a2abbc5cd0fe955d61ed83d1068955ce2e6842107e63e3aab8c5cd08423e3aab7cf8b088955b6009800d01e955ae26d8ce2aad305640be55678b921c8aab2c5a10b56147aab1d49d2015266e94b899aaac311f432f535183e24d42aafd189057a13f2aaec3f503f9556e3c087c92ab3108422055578b662b82aaac5b31501554e1fb9450a187154c861555187e65142aa7c5b3117d504e0d49412aa9b15549c2554b9ec611943a0863106914cee2e48f3901624ceaaa4c6250c520d12aa3c5cd0bd12bde298853315ed50ee208943aaa8b16d45785543845a00f41a4554188424f4aa9fc5b70b6625daa8ac03f2a2954f63718968aa7716cc94b533f87fe4cfaa9cc41125321c8a98ec5cd26394fbe9b386d4861b16dc436430b86160f9c18693eeaa6f10a47255535818a24a2a99c22d008103860708014aa6318bc8dc50c38616430a3c2c5cf0f0a082aa97c3f5203954b637f8dccaa57372c6308dd322e23372a94c5b50b6e16cc4bd55278b6a16cc4615433a866368aa92c00b001204aaa91c349068e103411a55218b6a16dc4c05379806a4de2a8fcb47175554769388344aa37368c1578dd0aa330f6c1e8834aaa0b0c2c1a5535baa0a0e8c1c6898a92970fd41f983f71295343e20e8f1c987f30fc6878ce3025e319a687c131026630d2666c05f0062029a61fcd0f199a04d461f4e4b8b9e1e141064e21818e030c4974e1b883e4dea63cc33326b531de2e585e691c7238c1c688e498eb31e470d8c7704be09ac63a4e1b98f209b41318c7498ef31dc1328e1a98f331e4710825b04ce31d2710ce4b04ba324263cce2b1c42098463c55178c621b52a8ac40d007200f49b055139bea373437f8df8aa2312243048556aa1f05c40bc90c8aa1b0c2c0b8815eaa170184031941295d316d42d98ae8aa13182430086d4a7a70fdc9e993c2a62303949885507a5ba083aa82c98d072226c2a81c643205954062da85b3160949ee2e7841f24f551862d285288d730d1c35c9384899b13342225385a8c24e12a7fc393115553f608c928ea9f700440048182a9f304649484f1da5463c74a334efd88423bf48fc54f7886e4c823d8c7b106453ff67d7864b1ff94c7e2f08433263d53d6183949aa9e70694125837aa9e3407c8e181fea9df0db47ae54e58c661b5a7cfc01f1f3d4446a729110a9db5394a2754eb81d253a60ba81fea9cf00c405154e58026004409554e382a213f2a70c25b1b51537e1c38e82a9a7171c0ba94d2a94b066ca5254dd9dfa4732a6dc1911fcd48e61db9238a9b310cc6b2536588564d92a6bc21d1b69496e92d8450a9ab0fc419154d381d60802a68c61f0445533ea4893fca86f4024a1b80149f6719647d954cd8d9a1b6470b549b85320fe43a25457885a515c8fc54538bba526c9a353a18016004c0c05337a4ca4a7c0c04f35886a091c21685d5266e4e841bb478b885e0ec422847879e6a19eca5a42cd8f0e1e2c3a287af060a514c16653bd8bc2171c3e984c91e364ef20bfc41502fd532e20a83eea99318c436d54c78c5e) (ReplayFast.packedGroup 6 0x143ddc3e107ce1e840f38be48f430e04131835106ea28321d4c5a7038a0c5c1f080590b42016c10d805d000a1c1c1f38809091e43ac1c083750f760ea41ec83e70f422dfa3ddc3d907ce2f4c3d0c1e321c90ea61a882631a3e283c4c587a10dfa10b43dd93390752214c1fb9352a1d70f641f381e703c62f8c872d049068d20264048ba8981f16842d585289013169c02c8245091616ac2d0862910112ffe325852897cf301c59acbfb091a304a2d3c005091600c405385a7002602a41ec83e72182079c59a920f207608c259ac0050062122c2d583eb014e484c2d3c0050062122c1f385a7002a410c860815e962f00142d58599178a571427f4245962e41841228b4317f52c5e122848b23122c563848825181e3002412c6fd0df22f8c5f88bfe848b1c2c38482450c1a121c384870b048a183432a86370b4216642d583ed1f663dac84e8499093a18542458b17165a2c8c59c8b350a1e2c54165804f0d462ccc33c86ad103e209440387a50d6e090459b826317e22c9a58bc00507d60f9c2d38031199a08d482190c102be00542ffd20f2419091684e8499093a122c0028633048a2cb460b803100be02a40f386ff17cd0916319862f0c2a143c872804300d201ac02f8b1716462ccc59b8b150c7a143459a8679059609146118b38848b1adc1aa85ff0f4a0912872c601091218cc8728b370ad61be459c50e5800a42a60a68ccca13b2ea4830c62906a52fde7a48bf720c51e6602381cb0f3140be5da86ff1731403e00f87469ed71c2c3849582800b09c40024c2f8ade2f7a616c7090e0e4df25efc7090cb61bb25eecbf117ba308c37c8bde98471c246074c218e12510260fc48f209d00161428004981f19642b586ec981b185424e8f6a8e7f12745fc418983121cfa5f8c7090e0e0ce4a724b518e121bb43778559069e2d42002c00505122ea25f7c48b2be92e36024812f22bd2d468308fda8def15bc37643538e161c24a5740059732001414386f716a22c8c1a98b28971300dc15e8b4582823fba1a9c28717122cac2b68b450e120d4a5c4c63d04b2123c71e4b8782aa07640df4b518dee2e6400282590e121c1c37e86ff26fa2d425bec70b0b560fb42d0859918023ecc5fa4b518e121c1caec8c2f18622f742b790eb00921bb46168659181a346c9698c168def18d45cc87090e0e1bdc37f86d517b91bde5be86f72bc218d45cc87090e0e2e1c32986d504b218d401f846d231212cc5a886ff182d2d4624b8bcb101a1bfc616917125a22d4427b8c2a970f1bdc5be8b99170e57bc31a87090e0e1b525c3c49704b242a25bec63517321c2438386d5050e1bfc59b4b53807e4b0a37bc635050e2e6438585ab07da16842cc86f716563ecc5a2c6fd16711bde37b8b450d4630225a2c6f7173218d438585ab07da16842cc8fb30d461bf470646f78dee09645cc95e10c6e00145ea80490dfa303c5a2880d0f36090c1a7856f0de12d165a192d08def128c8c44477803204d403f43538cb21bb2002c28704b21c241f083e706ea0a240028b2717a22fac5be863d06a62fc437b8b4517c6448c23b944117c911de31e8049101a20443cd8fa70eae41dc23b818f0f312d161438b2705122fac37b80490e1616ac1f685a10b3218d47d98be521ca0a1c593828917d61bdc12c87090e0e2d4c5f78b45045253925a9c63d0c26199a5a2d00f07b21c1c1f3929b0d711bde24e849717c62f9432c95e086a70a1c0028b2717a201245be828917d6096481787a30eae0d4c37b848b093a46245f146f78df22fbc94d8b65003646021a9c289000a2fac5e8825916fa40bc3ce8f4b050e2c9c15f82bd17da2d141a98be3168618445e88b7d205e1e6c406863d0ccd0d4e00c8611256108ae26d8458800b0a2414382590e161c2400286df0dee2d4c5ec8b8700923f840e5879d0f461d5c5c68bfb003e020403d95db0936304c1a983171846307c1158b890c19307e323926d04723084307862f0d6e307440386790a1a307a611c037169a04bc2878b5886a73f843d087bb06a61c1c1d4843b0e62309a5c6c2890e121c1c31a86fb0daa30825c4c28917b2012412c82bd169a006403d812f026a2d64609850f0a26197a5a9c6fd00091a8e38587070d451bde14482870dfa2cc2351c2bf0d45001614483e707c20dd414382590e12001437b944116711bde38486f728822f7a37bc0490dee19646118b8d1a3e072c3d187570f3230045a98b43891646223ccc49d23291bde38587090c1a18cc37b87992bdd1bde38487991845001614483e707c20dd414382591686578400295db0dee2dc624b849d17e91bde14395f3165500166288709000a1bbc59c40058dee00145b846f78e121bbc5c6400586a2072c00287f11a3e301a002c7090f421e8c3ba8757000a02042ac801f0dee30025b8c7092bc52d0e1438c5105120f9c1f0837504b218dc5b88bd916462de45ea8bdf092e2d0c3a98fa7213a11da5a1c1cb092e1ef40408b4300360af45b1929b2bbd2dc61438c51051209645c4865318462ce45c68c0f092e347c0e587a30eae2d4e3de80810dfe2d4c00d8c2f057a4a6c5b84b89850e314414483e707c20dd432f95f706a22e1c30087090e0e1bfc36a8b88abef18dc144828704b2090c3d087a30eea1d5c3f286f10ab257dc6038b811656072c002848b093a46245fa55f7850e)))) (q (q (q (ReplayFast.packedGroup 6 0x171c072820697eb10845fa4bff882e081a1a3c405068d1ede2e387b697f7372c63084971b9d2fe62488c6897eb0fc4a0194b097e71b84795933897e30fdc903434786120eac1a34bef86120eac217837497db10ac7c24beb869607941a24be188424c725eecc7304ba371a5edd3ed2b812f6629885e897af10cc8d24b898b26080a5b9c4391de92db62ec85ae96b73c048ba4b59893a50525a7cf3125452d361d7941296930584a0d47018cc21b843804b4189b23782091c6c502c2048a59ed39925bd2cae260867486b30d7c1ac4b178c02181c3524b1582ce24f257cc05d217d2b0e097807a904b0114099849f00fd1d9e02387668f3f1e6c7d3879f04851f5e025801d1f891eee30b86668ecf00740e58267010118668f294c084571864115470b8cca2652319c1531f5514de24687d7288d13e633d94b50d410fb62e095b0875312dc8c44005800a0a363518bbe848b100c3b392de800b001458b9198800b00141f6852b167a091496d806b17e509161d48b3d20c20a341f682450c662fec5ec801f0c32135402484590fb21f743e0875909f201fc1308beb0e0e14dc2f18c27089e1cd227ccb3d20c20a341f6852b09f204cc09a8b5917122d32319c633162a2cf2319c3ed07522cf41468245201e3d2c40792d10c6609b45ee8bd08c670ea41f684d50a5613e40028a2487532cf4830828d07da14ac27c8245000a1c2c38483a915862ff460e801f09ae2d3c01b87bb185219543068633185620945ed826500922e2415e8b5b046204cc03f87551e96413c37f8b6d066e2fb2412cac3167a1eec614800500d642ca3ddcac307da2cf43dd8bdb000a4b6c355852b17c11eee56183ed07522ff426b8b4f167a418460e828d003e14ac27c824504ca3f345c48b5a87530fb429584f907522dcc5fe43a9967a41841f6852b09f22fe4146801f07da3e743ea879b15860ea459e828d0f762f6c31e804904860d3c3718c211c191eee59e8f6b0c662be21d4cb3d051a0fb429584f904da2dcc5f68bf115f10a363dd83a920c22cac14682a717ea18a41f6852b09f209140028b731c3e30245a4861909aa08ac3ec88170e161c2484f8c0b0c9618323ddc3a917420fb429584f90f762ffc4128b7316652b0e1f6852b17dd20961d4882500620fb429584f9048a00141f083e7095e43e45eb8b4120863d2426b8b7715862e541aa8bba968300145d682c516812ffe3dd83ed0a5613e45fccb7318391eee3dd8b9c97e742cc5f0c2d92b112f5e02f84af21f202a482181e706f12cd60f380a88f770fb426a83ed0a5613e458143ed87da2cd41d487ba966b2cd484e4b818e0e2f5a59acb3517020fb25e9c05b210d2e0659e850d17612df613280491f812cd61f68b35167a2df41228005170212a45cc826d143d2e0659386ff185a2cda59acb3d166a308c5c04b3597e219843518b3497031a8c6194b7d96fa053425f80310d5600142d585a12b712df600284aa967b0ea45d04af998561be46118e0c895712ac854482597fa18bc4128b7c87db0ea4602906118262be41d48c0520c2304c38585ab07da16842cc86331f662fc4af64af9982e1be46118c1887532cf40028be1235e2e7457c84d509ae0ea427c846f0b5616845b98bf3169d2be65f083a909f211bc12280050e161c241ec870707ce2be4262803117a60b745c0805902861acc051860103c64e1411b4bf3806e0af45a2852097df13e45b94be380a204c429c4be188de0ea4ab24bd3875211bc2d58ffa970300c40f3882696f301448654b638e8e3cec5b14b738e161c1ca634b6b89ae288a5b1c63b22452cf61d48ba48457009411543a997c62cf41d486a30dfe2fca59ecc2d17692cc631d84748cb7012c00d81cd01010ea65f883a90d4630c21d4cb8117760ea412287090d462cc459e863b0cb61bb437785590ade0d9c5b58bd316c62de48278055229d196e351865b17c209141d486a316622cf45b5cbf10d46015c12290cb0fc23d2c5b94b3d97f62dac82787d51f4e2cf432d8fdd17b12cf638486ed0dde15641b38fdb17b12cc61d48245000a1c245bf833703ca470c30786010c5e0f0c37683670ab2454459e8bfb166230745ec801f1fb61f847a582bd08b2136c5a64b3d967a2f841328b5097cb527c0c04be387522ea25c0c6a317012f5638582db28592e061d48c270dbe2cd45f895e696e730c46018c1f16e52dfe01d917a96e312fc0f18808966b309c37c8c30875312f41d4498b84c23f82280c7d51f4e11d21d4c0050ce9091624583a90a023d8c122898b0d4657c24c5c98b092a12445fc498b965a123459442458752122c2808f63048a2cac5fa849b180a1eee3518c108a03122c8c485010f751a8e2fb87a08ce3192c3384501800a16ac2cc86a326de140227cc0050b56166427d82c509f11eee3dd83a9048a2fba3ddc3a9048a122c8c48b711656123c59447a18e0e1cba2d3cfb9165a125c60243a9848a122c00280310b4e0ea47898e330f42301caf2880900ba016c5c087bb17a91e861228005075238cc0188f131316169c02d805d029a1e842478ba88f43122c1f083e717f62f4c5bf906b0f422f8a1d4c5a700b2168412285ab075214824c5d5e516690ea62458005075220260a680aa8753169c02c85a1048a1c2c2d5870907522024603862917fe1832404c5a700b609145c0805d17aa) (ReplayFast.packedGroup 6 0x2ec62ed90cd1dee1c825d6c3f7184d2ea624d8fc286cb0d949ae4ba5803a097402492fb04852e869798856973b026404680149733124c29a8fbf21952e5600f849b00924ab25c8c0b1006a3bda5bbcef516cb0f441024b6380b204fc8584b5f9c5e54c427e4b51a6d249da5a2c5c10bb6105c1018d8b253e433439080b11ded07e60b3839726d207e2594c1c716c92c9e33d86550c192a9e6fd8d13026631c23b7d41b0ede4c5a51dc5d5147520e63bf8839154d2c7e23080eb09f52a9e98b92df017a1a2498a4a3b885a3bbc42392eb0e5203f43559332943b16fc2a585f89433195c16d835904a127f630a863909b644524fbc03919ea11b44f9c6310e45256624d944691fb18f40248267003a23f41218959072602024acc6171b0a1d5247ec0490c2e099c00e879d0f463d843ab8225073e0202451c2c316891cfe24e8a188def012428192ee8ddf04cc7de46a3807638ea2d3c2711c6d12ae14384aa8b43192402b92e70f75111e0ef84b3259a161c27584df20b10c765df8b290dee23f422386a3164e198400285ab07b216841f083e70b4e1bbc2ba95a10ada0ddc30086550a4a3ec414b873f23360d0c9c0831d13e62c7c4fe849f0dce3062377c5a707c20f9c1ba8c210dde4e044518c1909323002451c8a3093257aa451d3812bd11bbe2d383e107ce0dd461095dc8c3348249be45a787ce169c3308be7209200cc1f087070dde0dd4aee87090c311bbe0ee94128c33361c377444791fa1bdc3308b29177e001422382970f422c9c00285f7174a2e545c88b990c2e1bf45dd90f917424aec5d88b50888f111c59486f711fa2c9c2d083e107ce2e545cc8ef50c32263c428842d0baa1e34106818722d1186659486f711fa2c9c22385a107c22e545cc8ef51f464ce44c7444796521bdc47e8b270cc200143838447052e288430c8a1d0b6a2e5458d8b911732012430b8fa32b4e3f0230ccb290dee23f45938661000a111c14b80fd0b420f845ca8b991f46478c5dd898f0c3242ec39045998b6a5642223c05900de03f459486f711fa2c9c00283d90b321c1c1f3814321620d0c2238b911732080c5af8319154e256454d85bd0dfe5502223c00507ce0f641a185990e0e2e445cc820316be0c6455389f712b2228c1788447147523f65e18bbf16522ea41f083e711fa017413d914d16de303c0ee8f8891fb2ca45ce8bc7177e1bdc5b1831d11fa30bcaee48fd800a0f9c1ec834303d22ddc47e8b1b038e2d7a5b1c00507ce0f641a18ba90cc21c2438386a30dae4e045b14b9d978e2efc59486f717521984002870907b21c1c1f38bd1179a0d148bf86a30daa2d8e3159025000a2e845c88b1b173a2e945d6801d16c52f4602e827b21812f3659486f70e0e1b648174bc797862efc59486f7175219845e386a30b4d2f1e1f083e700ba09ec5b781dd21d220245f34bc3977e2ca45d482db05b2303a5d4c3e720c615ac1f0865d2b420de47a98bf70e0e0bac3984b6f8a4e0de41274b65803a011c0404b27800a2d945938bc696cb0014134826317852d8631e902c964f09a412f8bd096472ad4520868b15552c7e59c8005163e2c9c1f083e716460ddc12d92b68def2ea4594867504fa1bdc99293f7176a2eec37d8b9886a7189c1a9431d800a2d945e38bcd063a2d825b2cb6f06360c7c5b2428380ba0a0c860516986ea45a27e1c35b1f8611daa09c05b015202949f6c2f70e614bbe02492ee9f0313bc7f74bb18ca62ec25c0cfa708e12cb616c8f8096532e045df473f8e7e127c24c8b288e7f1cfc5965399828e41aa9c0c7090e0e545a5f3d5e517cd4df627f8466a6df18ec3dd53538c9a1bb2502c6e314094d3e14788088def1c241f083e706ee0dd432686f6a64b1c2438386250da94c4e017805b03aa0292969c6010dd93e8e1f083e70dbe0ddc7d14f1b82b23c6c1e88202a0af07c42e190570e414b0e20f83f50b6e4ac69c081fca4db0e5c613521d89fe4c4c7cd521387c60f541a14837815e20da070c7070e61035606a80e0a1fb037487e49f59ad231840e38d2c91cb27d4472839911c127d61cf83a513e92c5658a89faa42333d4a648722a0630034818520f82ee4842903c18721c547a61d790f4a3cf173490e51d987ea573a8d2c6a50e45465618491c0a3034d3c401517b8b6a30a28afc3a5229d454639b817ea29f16dc9978f8b210d43ae1d2956e9afb35f43fd50e587e20e5c22050a987ee40725b9c5df16e5427639891eaa10f0fd4aac4f9f84ce3e7a830c5990b4217e27fdd3a5285d3f863fc85ea9f5710bc7d54fc587563dca7dccdc51c220b2c6894bd98b9a2f627d9d1e7242d3eae1d5916c9f3b10b49924f6ba78e09741358e6097bb2f746da415b82b60fba79dc6d51c653cc68f48f369e5b03f49404f2b8b9a4a1a64bc493093e325a787cf2d1f213bee08b91529de339c4731848f1cd530ce6518c33195d2dce08b8b729db7135c26a8ce69dab107ca334e339c663b5476b86fb1cf93b5637c86ff1d0938ce7418edb0dfa3b52619c48f198130c620e8442985b3774ab58df698570b9c39b4c2987ee3e32613d58f1de22d2a611c5b707ea574260fc5b507ee574260bc4971931304e7c58440982347643fd4c0b87561142604c437034245b2422d55b03f51ed61cc86cd07ee3cdc3da884507963bea603c72f1c1d30167878b4a9807)) (q (ReplayFast.packedGroup 6 0x18f431c8dc51c2201ac13c90b289eb1f7c32d44ed9bf62de468944819fba3712211c49f0a1e37ea1abc49726dd0b3e1ab8cea80f70b3c3138d3b096e120403d8c711f6a44da03dcd3b059e12046fd8d1300f6422489d8672863344c4708407b8266006c022825905220a2413e8dd71b663714211831900f61d540c98f611af2089481a85fb1be2129624a86ee890312dc689910f25f233ac6eb8021165631c421184a504b20a2413e8db306321202252d10f19d6189c8978671211219447088df11b8a09845c644819b8a344c022910f19d62b0c3aa87531ec21e6c10f82251fea0a9c2fd8e0d04824b1c7dc42cf89ea0b3a1d4c4b70ce90b3e16783a91b650b3e69d82cf213237121abccf51c190b3e1678c7104ba13b46f884a51eea147428785591c2237ec3218357028233ac81c8e0d09020a446eb902d0ada35e2276c2cf18e20974013862717722eec32486f71bf6443c25a8ceb0a26384497c8dd709da383430d82af1fea19e45d28791100a0d4435a8d790a2214242328fcb1ecd13b625a84ed1ef91bde32482cf18e209741ab8495236113d6313800920e90d5e1568e05059e31c412e83570522375c27a848b092a37c47ba851d20fa15b42ac8e111a76540c6bc44f5855a38141ab82911bae0b3c638801d0092097421180810ea6421421ecbcb1be1108e0e6907d1a750d5e1568e05096e0ab470282cf18e209741ab8627110a04d485e8cea879f4acc70a43578c4e12548b18df0859f01640a182931a410ab637b8ceb007205041568c7100b20b3c245957c859f01640a0803904be18f430b8667101e20347b0879b179637c425380a7014a0a3c6eb8f97214a557a156c6f719d60504058905b1c1a00e412f863d0c2e03f45db8bb91776012400e849f11fa4b445be8dd7101e203440882c91ec21e6c3ab8f7f044a090c04082a7055a0aa418384231fde0f3c3a282cf09ce13d43dc87c925760d5c21e8df1030e063c03282170892128c8c18adc8def03f45db958318e2012424f8135231a1bdaac1c059028612e4019957d814e0a3c6eb956fa09255ae37f8e14aacf18b47db555f9a7607546bc52a58a1e37c28e4c51d1a2544562868dfa9f8b14347084f47a5923832363c63904b21264891880f1e96185488a9177003e36cc1438c70867f09647a386c71c2a4a948e4833f065e375ca4387bf84da31c2363c6390c2a1b1c3df4f47a342470c70a83370dfe375a2b9c4d50c72126430a84550cf21f543ec8573102e1f04356868d0a6a10ac2da931c8e8f45347088dd704f609a46d980312606383425c84bf1bca37ec26a86ff1c2a4684882833f065e34eca438029054e1d1c7a38fc49f3f3f0c7cf955b99d62e4469d5553882e559aaa0c3b30de12d9610a82130b262d922c1c5af230617bc2c15531801a00240df535f8c96229281cc4d90c363fd49af8690971b0b2c5c6903923693d169508f45265152ee21085cd2975545ea3792fca9cb0fd47c654d58732304aa65c6ab268d2c7e2e38b1ea4db0fc493645a7800a169a351c0050d451176014845c8f3309b43cc4fc58c22427a5acc49916b12f4e0178bd295f310bc7e2428389860a0a13fc27f15f12cae1498b2a96f3124c5bc54638c4256fa105c5d50415429e00290a68a07012428143cb8796518a22bc02908ad49062059240a3e317748f854c7a60255f2185c3e50615530615f955e8d9f0b643675147800a451a7ebc2671fad4576002915c98f3001463c53a987764ea29a3c4c90a7e4d1a361c3110d8552d62998a1ea96321142f544f1882e13c491454af8b6a28b2609cc130bcd3f9e1c38fe6a93f1c1ca654fe7860e3f9a9bdce130596345290cc383060e5352790cf211b893bfe1c68eff242d308e90c87c6975f0fd420f85cf1846110c098937a96af2e4c5ab82cb175d51061fa9552a82b0fec986541386760f029fbc4110db54f4e2089350a77b3f2c2d75381886a0dfa0fcc3f503f14df603a8c72a6d32f9c07f874ca6bb077c1e2535587ea16ec0fd5325889e371a983c40d0685363e1d68d8e82470d140918342a5f7176c3904c1988423062602c5b507ee0e646028f36a5cf3d0c63b52dd8b9e4ade2da85e6a55b17343944bff8b6a4f4a419c5c917fd1c164198704a22b126488a4d858b7e361262fd5d318be36fc12e8daaa32f1d148cb4b7b83162dea617cc2f0889491e0978c729c37386c222520388760bfa8cdc3d106e90d5e18383569b1f091c7b948c191822252693d19b18aa363c0e68d26a337466c62381cb1a89466e0e481c7191d03ce007800901e5423e2ee847b236d056e21985db281e57349a281f10e0e102c91f872d08a2423c0ad4f0983220e1c37284251e1145a696e820c9b0f003c0048d868d2b16ec06290da85470a8c34a50e58a7e43b285dc18d1c9540be3558f869f8304648994fbf8b66107c3458bcc9f63200c7d1c7d128cd3e2629893069c7714cc2f54e378a6216ccae84bb188722ec26c3c5db2216044410a413b8ed204ea6c2c5d90a7a17e2600c4090b86362c6008202985f3e2c2f34c2188420e9460cd1f91dd2421a607c4c90a7a4c22600d5cd17224d125f3c5cf27192f361fb9203088503be26484170b921a7c79180ef26aa49fc79e4bc788664ef25e1c42121c9048614d80d70242491a422c7f9108e56b23bec3f5108911060e9877d0881) (ReplayFast.packedGroup 6 0x37ec1568db3059e09cc03180671bae344c5538d7916f23eec00042ad84fe37141208df10c7609ac00e84a51a26018c16742858966062213fc18904fe117c18c807b055a0a146d942ad855a1d5c40882650c7a062424587ba84ff09940c484a3096646646f88dfb04fe36ca156c189091601bc19a8db325de12cc6fd82ad154d0cd618c807b0c6a0a161428b7e863309940c4848b00f6375c47e8db3066a0c6467582bd253655aa19ac07b0ea61e6c68f86ff1af238540aa927125363b9c5a943198092122c23b84b31bf509ce1398b7e859f01ec01e8bb9059e09b41358dd722ba36ca167c2411be218ec0c4848b00f62ee41678e110cae0b6c85982711b6600742598dfb094a344c18c812d026a33ac5c88217200a3fc218cc01d254d0b3e1208df1009606242598dfb1a3645c430882ce8483128c0c4c07b22fe385437f84231bae062412082791b8909066eb8189051e31c4024863d0632090403d803d17722eec0f287412412383419a844709de137c275815902aa33ac2c18d791fea4abc6f8879f0f210c660c4807b17722eec1478c71092e127c6f88dfb03ca111c3a0815909be13ac2c1418980f62ee45dd818918e20c646e284a1092e127c6f88dfb2772418c2b0850f0a1a4bfc3a044a18482286a18cc07b03ca0c640c48c7100f600f45dc8bbb0e8211ac30084a1092e127c6f88dfb230e1222250c07b007a48247068741031231c4024863d04822ee45dd88e7066a111c27784df09d6056467585831fea37c43c8879f02aa35e219acc71009218f400e824100f645fc70a86131bf60ab42fd4319831231c4120807b007a004418c8df100ca3dbc223874102fa0cd46fd8aa7262255fa223c03d1ede1d040be833509de13ac10243198022012431e801d048201ec8bf8e150c26125c473827f1bf60c6468980611af21e7c3c891ad1edd0c664248e110632221409787de863304b40a587d719d60a9c15792c71c1909fe31e801d10250626120807b007a09fc85a90bf03c237146bc804300b2017c0558d131be220240a38dfb19d6124c5bc80af0046239c3f0818920d9090603d82590942375c1208db304d6097c638827f1b89090631a8b7e80f701ec70283191bae111c12084a184d2108a120c3191bae01ec702956b088e09046f883191bae01ec7028d3b209231c48c484970cb61e4c6d94447848237c418c8dd700f6381469d848b097231c4136804b09e909062518241084746246d942418632375c03d8e05048255bc6384241888e0c646eb807b1c0a108c6e2824111f9108e18c8dd71a7601bc03d8e051f2e1e5c3ab826909462ee45dd91912772418c6bc85610ece47dc211812d154e143428295d725fe153a223c3191bae01ec7028d3b177218ec31e86391be2371470884a30b4e4644831914d05b636cc6bc855918e23d4c7cb8047038e054c1a78f64863301ec7028319079f18ec2888df0863301ec7028d3b17722eec2238dc504f2140c63883cf003636cc01f863522b6169c8ae8e1f046a37c4031806719d60ad424b8d131af2286409781c706310f3e2238dc504f2140c638807b1c0a185c13584a119d60f3c8598e110c6619c425184b31be237ec0258d1a8c6701ec70282790a0631c41358d3b0c66127c3b98dfb1ec213bc95992cd1c2919c62238dc504f2140c63883cf2166384403d8e0504d6128467590951c1a19e430b8d3b004e1eec4078f61100e4acc11286b51c2a0c5ca6443cf80f638141358d3b004e018c03580671a2637c46bc8497094a2ca46fd875509663d8483483ce8a0700cc25c81e7225512862238dc504f234ec2508e15209231c4338850316523fb46bc8d131a062cb2338c07b1c0a34ec319849f0ee637ec7b086f68943111c6e2827900f6381469d92b30f221dc4250863318e200cc3394633891609e424b8df1218e3d24831909b1af1128669d92b30f2e1d5c2238dc50c6631c459487bd1c3235e40e2844f219d111e03d8e051a7619c46d9825f0dde18cc6388049094200e467584471c2a4acc3c887970eae11dc7f68dfb1a262f2c9524447894200e467586711b6601ec702825f0dde18cc63880491a762ee45dd850308ee2ca46fd84471af1140e03d8e051a76009c3aa8f611efe3fd41538e0d20a63862250c6711b6601ec702825f0dde18cc63880491a76009c5db8ac319d6128470a863108d6128c2598df11bf645c4252850308ed1286024807b1c0a097c69d92b30f221e5c3ab84771bf612cc250843c958719c46d9807b1c0a097c377863318e2185c69d8ac31c2a4acc7b0880f0ccd2b0e03d8e0504be34ec013863108da11ac27784a31bf637c4409c2ad094a344a319cd3b004e00cc25c9049051e43ec0f390e901524e6470a8d131af2010c67592b3015e18ca377c6711b6601ec702824118e200cc14786728483122c03d8e0504be08ec0248497093e37c46fd84a10072143467586f70f221e6c37782408def3fd47a344a18942383437b82af0fbf345c67546f780f6381412f8d3b004e08ec7bf87910f36090428686ef8a1e3ee2338cb430ce119ce24581e70152202402f8dfb092637c2338c63500f6381433882651f6e31c2338c03f0c6a0a1411a8bb9046e451c2248e1f19d6463c70a807b1c0a34ec3388c710972287a338c6130ce2204c3de4671838a071c1e283611af117ee553918a8a23))) (q (q (ReplayFast.packedGroup 6 0x9640008de500f6381430a8bb900fa42cc708867922ba00dc675822b09b61f643ed8817213e1a34153833e846301ec7028dd70e8e1efa03ec25900f638140008de517722eec007800900c601740358d1318e237c41368dd722b608c415e82b519d6286403e822a8463456c1188235064e18043018f5d04a20a941ac42838c5e0afc92182330016002419983271f9e3d7430382a506b2093a140c0011bca01ec70288a3006a449c69d427f80f6381431c8fc482931c548284025804a31c403d8e05000237940a482759e9630320a4c02518e201ec70280011bca1f8440f814904b209b4132826b0cc6375c6e28db304ea2ee45dd92db22ce0b2416d82bb0666384491986ad0cf23832023c049008e37148638d7884eb11d46f8418980f60f3c7024149901e1d540008de500f6381430a86670c7618e46f88e11000237940128c71003e01ec702851d1a26209488a40258002379403d8e05029237148a68e1105025224675802513fa383413f8df104ea36cc13d805d218234ec80b8e15050606246eb4283829237148a6827b04fe079c87d88090a450a0613f8df10292371403d8e050002379412c82831b6609a46eb948919d6079c87d880905010a0e13f8df10292371413ac275006200046f294891062053467582819a262f8c6fd427f829209de6e28193a91209ec96d947305ae0b247a4834f0cba440468990630ab2017403d8e0517a215b469d8d7902a601340c98dd717ee07241878197002a1dcc0188f611f2e36ca0c9d48919d602bc0008de5004a41ac0968742829301ec70281491b6600c40c9825904c6375c13b8df100be2cd213bc0011bca05246d9807b1c0a064c9818e0d04ee33ac11587d51f4e098c6eb906b21f60534276427780f638140c982632732375a0c9c1491b66064c139d3031c19064e0a48db300f6381431e80011bca1854333880f1e9608ac67581931be20a1c0a38ccc832700046f2807b1c0a18f471e414980f6381431e80011bca097c0a4880f2245062603d8e05000237947cb8e190f2e1c543ed9044826300046f287e11e964bb2080c25f0b4101f63fb8e1080f701ec63884c30cea062403dc0011bca01f46eb807b09364be46fd40cf87720c0a03dc07d1bae01ec6e280490002379400f80cf1b66097414892f91bf63f0c67581011c223f3468981410262458c6f8906f0a6e0b2470682c305f904c603d8dc50c8609740008de50c42007c31186251c1a38544ac84d50cf21f543ec87dd100a205c3a4868d0d960892080c07d1bae01ec6e280cf1b664be46fd8291000237940a88e0d0cea2564256843d0fa9033e03e8dd70c520a2c8b18df100fa375c03d8dc5009200046f295c725f233ac6fd81350a7101f603d8dc5009200046f2801f04c2033c03e87a30eae1f9404081cb1af240d411f40cf819e36cc0008de5091612446f8864f114901f603d8dc504c201240008de5003e01f43ea87dd0eb202040e58d79206a10f203ec07d1be2033c6d9807b1b8a098402480011bca007c03781011a2604c42868dfb154e01fc1398d791002064c22c8d3b09aa0a245e78e0c84e701f4139410180fa37c40678db3000237942878dfb0512571c67584d7045633bc7068bcf1a7501f60678db300f6371413080490002379400f87f1236a41dc6bc82c9069e04043f3875900fa020403f8d3b038a04b401d815504ee4024a764277819e36cc03d8dc504c201240378aa7026212f49af410180f61202067c0cf02021d540a4cf4b029108fe7ee8df0829300049768de4826337147088fb922d5040603d8dc5009200046f280cf04c2007c037876700fe35e481a8df1020237ec7cf8aa6820301ec6e280011bca188425e8e45044a45d418b8e15252645e2067c07b1b8a098402480011bca007c2458491093637c46fd864f206a143c6bc917906a238548ba87910f3608fc2868fb880f709f403d407d8922196a03dd16500f634ec0008de5019e31c46fd849b029204046eb8fd71b6604c401490992b8e344c675804509ae01f422b8754829342645534101819e31c47b48d79008e00046f2849b026201ec69d802900fa1d547a5904f020104c60678c7100f634ec0e681c71bae3da46bc40cf8002379403d8d3b00522ee4853805d1b664aa4164814919d6426468980af165637ec26b8131229a384413b80cf055e3834896848b096220dc6f8427789ae18843ae875b10321f64348835b1c1a122c896414980ba052484c8276829313040a442779a2637ec13b8df10962522213bc07b1a76194413b84c3207a385213bc0011bca123482787d51f4e4244120d14d1c2101ee03d828318e101ee8b28dfb000237945dc806f003e126c1208d79008e01ec6d9917d0d4646846eb80631c2a072c553861d00fa1d547a5845909aa135c706827719d501ee8b2807a84830904139d0351be109065dc80670d4636cc7b48dd70ca24e1c1398155000237948b28dfb0936007c037804b17523e7c6758aa7006a01fc3aa81d919e104061408e1480f709046fd81330002379424d807b09aa0404a23427397722eec1338db30076415478982d7065a3c52120d0991a2501ee3ff8e0c800301ec000824083130a4c63840018312000425c8c70800301ec0008241a0fa3812000c189096600046fd82ad233236ca000c27f1b8a09046f88189091601bc03d845f050a) (ReplayFast.packedGroup 6 0x494c127806722a920867d5958d15f112062e18d8b040600d421b84810162433240fd26517223ce2199d40d1e1a49140bb859501ae442c19983db02be50da40cc0d70c2908a62e28f2309921a7c2d786bb273a43b4318881d001a155a091c40d04520c24091415b8bb610cc205872d1ff6056a22ac4330e0e178422a843d1de9204e8c0932e90230364885480d883a3e3a403c309075a3cd2402d1cb1dd2573a400c6f104611ffe87e94e889ff171427f47f78c6211923f7c2a128dd1f962f081190a7e42823efc55126ed1f7620e93ae8fb711ec264853b27fd15262e3854903de13242ee908f163e16bc08781150aa600523adc4330bbe1d6c5eb421b8bbe4a7410d47d99e3248623c9c7bb0cdd1d9e20b879324fe1d9c41947d7811a03ac79c47bf8e0e07bc2e484c90b5e154c2a8841708f6120c242934324fe03ac4198f3d02ee18ac36d40eb81b203ac00a47bda1fa3ce23ddc6250c46554a22cc11f08b11e8e29586ab01fa36b23cfc41323d91e660bd90088f2f30442f34793807a45fc90495528ee31214871476799ea554a3aec5df17ae10cc79c92650eb72e4439047578b92046410a8b77253e034494e4755a81a40223a9c553035a05cc8a147478336069487e474396ca1c6e08891028e0710cc9d946f78872047410946ef82224a2a365c4371ac91b1e2da92e71e6d1ab637086ac8d6b105c2e489f7106600f4938846d0c5a554a356c39f0e051a8e396817e8d2328ec41c468da57e4b3438d467380723c0a338d29d2291199e1e88d8a8cc71d048ce95ae8c7b104c77280d7040603a45d842bb869e0aea31cc6f1000118d62338465001255ea319c03300be0292317d29d0b0d18560b794368bf7170c2098ee51722080a15dc6f10575169e2ed85c30bf116861d290868b07027c0a7457394761f1a29cc4051fb10d561aa8ba48a6f108414c83f3232d144673e8cc104c23982281c5031d36124475c4503893a125c74744f58b722f62276c53d212d13ae1c68393070e23ea26dcdc91b9e123c6e544c180ca3dd2142c5c10e4509fe13f8284897705bc87e44b184b60212254c033097644e2250c035297e05f2240c5db08ef51bc39044758b6a476c90b445d8e1a0c5c36686d91ba911662f084c90b8e402422b83e107b21c8477b820288af07bc78d85ae88ab10245e344478b662f6221ec4172675108e2098204879f0f6c793436f8bb214f486f43659a5a0d6e552891502ce25ca1a8c13f280d014e029907e867f422c38f433583fe08041e883338b261c8218cc4af21ed0b5e2158ef8859f4fdc38d42bb8dca0002156c40f26210a2e3529552850b3b6c66f428381ca171c2f0811916ed0a0629f80e5279509fe6168edb168109de9ef8e4d1c62097464a42759c0e097c6e3427384b63982120ce7d1c9a097c718423f9ed64f1c71282651c8d08d631e8ba484631b8c00041cd8dc200020c9c41b17e106268e995ac8263399473d84991ce502060c3945e80ff485c77491d880fb34549238cec80f71714391404786de0dac1f7404589ae12348bb9067208d009602680af0e8500060008de500f63814012848b091e126424e8df11bf631c4022819309563c82022c07b1c0a00046f28025093a31c424c8dfb091e37c402284ab1b6501160228dd7004a122c0008de500f6381424c8dfb091e37c413f849d18e2011c0ee81e31af234ec7cb87910f36429413b4047808a375c012848b0002379403d8e05093237ec2478df104fe1274638805f032605346e290b1014a34ec0068f970f221e6c8528d790ada143c83c404580f638140008de5004a127463884991bf6122c0f3934e804b00046f2807b1c0a04c4638801f046237ec0238dd7004a1d547a58be9201e20842698e0d19d6386416186a70e2a55aa012c0471bae01ec0008131004a08c42628dfb1bca31c400f807d1c0a185441287991a2635e403f80491b8a197416c9387008a09c47088db30c721b1c26b866719d6203c5c88f611f2e34ea03fc07b000204c41188c71008e375c6f28e050f3235e400f807d1bf62094689808108ee0734aad404780f600940008131046213146fd8de518e2007c03e8e050312011c11a880f10223d2c3ab8be9201e208403f84d31c1a33ac1408aa6846b01ec00081891bca01f48918e0484630094254813118e201ec7028df10096432c3f0813118e201ec702800104ea3792115cb890e41011602291c8826301f40008de500f6381430a81311c1a08ac6fd84d50462199c4078f4b08a908c603d8e050c7a18e41208dc482634c0c6d982311c2245346e28131004a12bc11f4231800237949818db300fa009403d8e050c2a18e4333880d1f4e08ac6fd87ef19d633cc6899091095e37c2115c4bf004901f603e8e0d045608c4638422b8456371412c807b1c0a2ee45dd826d04d6375c1418db2846301f4706822b1b8a009412c807b1c0a00046f2805d046236cc1348dd7095e12fc0f38df11bf620a4675835b17c61f546898fa705b2432c1b280551af108c603e8272845701ec702826504be31c49818db280fb096401280011bca01ec702861500fa3714132825f04c631c46d98dd70062079c25784bf104e37c46fd8d1309aa2de45f187e119d63d2c15e901f08ba0cdc69d407d804a00046f2807b1c0a01f46d9826b18e2453425f8e110ae637ea03ec0250462)) (q (ReplayFast.packedGroup 6 0x200c3e894bd114d010e02192690086178c3b6833700363b9caa7932f10061f445f086df0b92104c101842302e60cec01486e30f0a1c1c0f78f17036e0dec12483008f0b4c9c42c4337803622e2021c7850086178c399801b1dce549cac5928f0b9a179c3fc8eef108e21f499c924b29161b7c3558187066e03a41d791e906120dec61692db21c51e16021801b1dce07bc2f187332a4e0cdc37a87851e2e03a23c2d527066e454c2e685e710fa1fe44238eef1a361b7c23d948b2496061c4734337a52e22ac9e188b48087010c07e85e30e66006c19b80e88087178c2c5847b00850cde00d8ee72a4e344c19b404381fa006c7739527008633bc19bc5cd0bce1fe477792eb10f9010eac585e30e66006c02180e98db234ea021c0fd00363b9caa787990f0a03a406b848b0bc61ccc2098559066e080c02185950b26517a3c2c01b030e2b043c240439a36010c690433797224e0c6f98d7b00b2018c6398dc70c923f6c79287e71bb21d6419b92ef1b691e663cc86d90bc61ccc00d8d3b9f8e385a3ccc41303fe006c773954f01fa108c2ca85930f32348436f8577030e1e163c2887927862202690c5cd0bce1fe48ef842d17c221e23ccc1730f31347e184837e9a372f84ad3889897c72f8c00a4cf18b6a232a561cac30a2104ee09d85ea98e300149f24c179d222d6460b8e8694e310842158a709583035c56047698bd61da409e4c339cd232542488e6e8a07140c6194be39fc644d2560c0e925391dd62cb80ba8ee3146c2bb41a9835247a23aad35b0889069e1f894c4833b069c0ce402981ae1dd200dc01b1dce00a43b888ff085a178c93d931d1f0a1d5472548ff8b662c0a3b9c30f293d1dc6014801b085a178c7739557263a3e1472592ab0eab1b7c355818701fa412c87140298036173c7738b53005249a478690c3248a54042c9859701ae00542429279265500a65a984130036173c77380290eaa16c42d9842304062aa406b816f07e20e64a5e801528ea1f1c0d386ab1dde211c975933901fa1b7c3b84755803600a45a9842d0ee6499479c816f01ae00540d3848524f64c743aa8f8491cf1aac8714773803600a421685cf0bc61ccc36c8e170bce4c7440187d10df611123aac6df0d5603f487140299dce104caab8b53085a00a45f392eb291629ec07e81870536239c2ee931d1f0a1b7c35590e3090a158400a816f0406057c2cb83db061e0b94a1c4195882616542a98423040603a40c0416b80be530a014ceef0ff200a200dc16b00363b9c4de8027265e200c3e8932711bd05ae0b5801b032a33cc94a85df03de178c1e0875511fe1c1c2e493370aa606b410a851b0ee523fe399935912011d561e085e30e1a1ccc9ac88fe832b05ac94a85df0036178c18b81950eaa1c1c2e493370aa606b422b82150a2e1dce2bb94ab0edb1cdc8dd4755862e0f043998dd9072e0e0c4844195862e1c3439994cc82d74a5400d8ee70eaa06543b6929f02d62a720cad2950e1a33cc2f18733078206523aac01b252a177c77381ef0bc60c5c1e087550eda1c1c2e492651e724a7c99b8bf701ae154c0d68be3042a146c2bb94ab1d4e46ea3b6d501252e2b023aac3170bc61c3439981958db231c20b5c5df0ea61d54a0f8cf1011b0f74a078fe28087177c21c8ef50e4206b408e4029888e2b82013c5b3138d006e6778b53038a3b9c0fb85e30ab2346c4d5926902ee430c92287331a7a035c00a8043034e35ec0a981950ee61db40b5801b004e00a46398db51bce02347b14d1b9dce26f4a5e87cf0f8a111c4e34d139dce49a4a80928d08324a3c0d185df16a61d4c78692450b2a035c00a806528be4c72681c57d0a9d06760ce801499e71d4ca06941f201206cc94e8fe311cd33c6473929c8eab1d4c3aa4cef96a633ae94683db251e068c08f94370c2a4972638cabb153a4054a6f4c2d8826483a608c31126a530362f1858490730e7410e883897ef0044004818097cb00bc5f24bf1a3821fe25f1c01502aa055ca04829b293d2f66a25922697a309349c04bcf89a24e0a5e5c4211dc12f1e07782fe97773d747944bb98d561b7c1258f28976f00442444bb187ea4ac240ccf8b265d1dd60748014832f49940ba88191e71001e0cb8775000d2ebe21085b71dc12ea6039839b03a12e3634e86970c1908a60768228957b1b8c55e4ad78dc62b5a504c6e314112e2621c829b08262d4c11586f7023a442ca128ef4845706640b7822a96fb0fec0fe4b7997ce3bbc3fc85cf1f112d96302911294eb1bc453a800096a7104ca754b43ab4a0ef417e4b4181d63d0259ac0d70b2a50dc885815e965b16d42f48f431f210b3621782cc94971b8c52548118bc2534c2e38459226620445bb4b29a71a42049444ac384da51fa553c6cd156129d63718a74846308c456447518b9e1d445f344f5a8421e043fd84f4954b02ac63a4763818a1d8a384c7091eed18f62e1863c8ae715cc2214a3b8e6240a250cd31524121e3a13fc27f185926de98a89b70f1d27f618e851a8ec71d8c98b474d8e9a4baa4dbd525241125ce8ce8741218925662fb8de6922b1cc46c248fd87ee16d4ab848fb823a51ea473c4d1284522962da8403114717342108f8c910b4d9c3764849975e4b0a41cc44f1b450b3621681ed26ca03fc14c91e30dbe0b3241bc5b518224b72418c6e3136d20a62da8796904b) (q (ReplayFast.packedGroup 6 0x13e20bec3dd02fa0adc14e83e30032006c203845119da190468a812f18e607840ed925d173905f615a82b9056e0a7c00d82f1003250b40be83171ffe1acc7d7865315f2383c12086111c0d0906153855919da36d43208023091611ec1138df30f223e9c17041af80360bc400c840703fe3cfc67686411a2a1ba40978b7118e505f615a82b9053e006c1788019080e3ffc3598faf0906194c0be8ecd035e36d413a8938835f0ad415b829d07ba0f8c00d82f10032101c120837f036e06bc0ff86412816005401e84c518be14ac3b44241856a006c17880190786018c512876882fb4a4c38e406384ee0d34120401980360b9c27f857d0bc600643d0801b0896113c27f8f1502fa196c23992532b52018c597929504a654947ca8601014614e411b90248cb705f427f847b0bc600643d0801b0896113c78a84070cb63b2c1b984bf097a409415a8759260a0dc23accecb21c645b48598fff23450dce765853b08f617741b9806721663de4a3094530b5a12fc023465b803611ce2278099897e12f49f5404b87c6057c7f1401993e2006402c8f15009613fc23d85dd0036178c227817d0cb64d0404c8ff1202611cc549872f1ffe1a7ca4644739db646bc239465b80b2012c1a880a329ce5494019825b252a11cc32d94e30fb5196e298891b1cca4e4456544739b7a53846e6417d9e2a28aa00ccf1513e2012c27f801b0bc6113c2be801917b627ac39785310e7e4f9c48d404b8bba494c94a89e68033006c225844f13e213fc78a85e3003228944f787db1dce1aac4a085b717d9006623d85dd091615646f48c671b9a012c23987e10fce3d843d287590cb634cc39780190e4235bc4f387f11b7900661538b9102aa207c6718019015a05f418b822f043e36a24f8c01b17ae13fc23d8523211e3c54203857d13e2130c561805b0ade4fc4a0394e7089e4534886825b058e28947924ac388f6215c56149f1880e178c4f88c3e958736ac56149f188f6442442b908f0bba36fc39749e7a5b6333c03190128cef181433b421ba2a64f3410d47698b9a52bc2f487fb10761da492f89f10ea2265a3b4c9e70ea2262227fcf1500361da427f89e9a7ea4d0405544ff89fe1da407e85e30036153c264852b1e2a19d4227872f0d3e3c8c39f902517f24d04a928f031c2a3cf24c7c9e90ea2263a5fcd5b502751da62f1801b09fe153c264852b0bba113c78a8bf900de02ac397869f1e461cfc4e28f031e7a02f43b44bf9803617742f184ff0a9e132478a8675089e0c74ac5872f1e46171439f8ac1204a271406d8f03090a2fe450f49c58d3e03b4616817926951cfe2e2869f277513fe78a801b0896113c2f189c501fa3c6c9fa95251dc2319c3979281017a1cfc264869f09fd3b8633a8ee08e7f19d46fa8dcd04da119c6ee873f1bee3c960a495129dc33b8457b4f1b8bba19d400d9341281e1c8494a80ab049e4faca5a8dcd1bea15bc684c6fd000127162ee8f15003619d42278559288a3c6c05589c503ba078c6b78d331a123c868a694429a1337d46e68dbd1db62d824e2c5dd0cea14cc57b94b5138a29fc36e80ff29824b6c6844f1b8cea113c61f82bd204a28aa78cc70b0ea227ba32bc65721c53c5e7f992649e2b0bc400d4ef98a62395e94b8aca9c4b0a7405d46c38aa21b0a6dfc6e90a4627dc340864b098936ae2ee86e90a4644242bb86eb0d012b0e2ee85232212417c2bb46e988f643da361c6e90d8509ce2ee8721035a402212dd43304b6098c9ee425b9b56096c6df4241848209cc13182691c4914462888ac3192a09947264e479b52391c134825b1cad391e738825f1c9109ce1398e469def31cc67681351bf93b8629594b52982409276dcdf51b9a098c6de4ecd97ae006a49cca2512711cf6300873c93d7373463382611b7924e6a9489950ea224e44f884f513d53b2e7a9925323fa093c87093ce8a0f141c2d74ea7a4123e6a748c56d21ed1a0634086b29d0f16aca00831c9ce7005401480ba808f4fac81292db000a0ad402385769ccb14c45424e3d800a101c15a91a89c3317342f487f91dde2f9c4e84a258a62289218ac1ad0629362e6c58e068037006c5774e15817a4a02708cac12191383681980fa8037006c4644e0588ca18c4a634df1908e4ab2452d29d24b9006e6f888a5003537ee90b8ad0914b178c39b817f114a2c4a6f8c01b07ea514400d87c90f024e9c5814de58fb60b748474dd78b8a54e200dc01b12fd371629889769b6716dc4b64d8b891e37ca6bcc5cd2b79359694a83c10726376269dc0ad11ce34f2690c5310ea1346e6f48df5091e125c6ee803318cd33be019911a8c83178c67742e188e63f7423880511b8e190468a82e11c25344e28a918299df2bdca1f4bf999de344c2478bf89a2737ac24e8c6499df376c6ef849718c530b607684c9082a1a7c79185c51e7a4ec423182c70db60fa47cc4bfb9d9639dc37d8ecc97c714cc57d4ac183e651a2549c531160520361fa880c91f32fec01984da81b72f8c06d801491cf21b442f8167114d22d68c49209058d081e2098015005205d410348ab9ec6189c63a4859874a53fa3ccc41304051e162e7930e8edb44242bb44eb87260f046e64423971a54e21c9c39309d60e941cc88f8872713ac481839f15250cde80a8a9c849314c457340438726280a00dc01b1dce0cdc021954f265e) (ReplayFast.packedGroup 6 0x2b842d9847311750b862db85b312a1006e00d90eb15dd01fe23d854310ae36aa00dc36d122201fc46f85cf0bd2200c3e8939b11da173c2f488030fa2554447882f3003505ee4858f93157101fe16f807f21d60b8203fc07f2a020b8447e811922a624242e685e910061f44ab881a707ea24040bd88da869b2cb47c8868b0b221faa170c2df00fe2ba4239407f80fe0d3416f85df02321d5c8a9842105c2457c4a8953b12990b8646788f30b6e0b8203fc07f05bd0db62d9891880ff04648a985df0eae0d34875807f11aa234437185b31af101fe2db807f0b9a0db21a6c34d05bd0dae3838737245246ec31586a50c1619fc8d9434d8232454c2ef8757069a04648a985df0eae0dac2db85eb0ff21fec423878108924a5c55c4449a42e11221a6c96b0b660d321b5c01b0232454c1b584f912d62ae42db833e89f316cc00d84738232454c94b8abe889356544b14373874a45ba1b6c80d11a10dae8f9801a86ab0fcc7d4417b8bbe1d4c0bd80dd01a21c6c94e821482f7177c3a9817b0e864a7438d823882f7103c0bd81fe869b258c19fc5cd1f650b86371931a85bf006417f42399dea0f743ba8b76807708e401d8037106509d62ee91e084833ffc593401980360b9c00c421ba4a6086a0d7c6ab274502662d28770808f4dec6e3401980320b7c00d84070132011c64181ae808f02642be85e30e5e177404c8f150032006c33a8889048209d476583b3008e1cfc4e2915884eb00642f1872f1e2a222433a801b089e1cfc12d42418bc62bdc2a788bd0cca37d20bfc87f085a0902074c42f1815026604c80190036101c074817f2a9e06bc21791dd08a20eac69d40e98132006400d840719e206bc2178451075603a20d7c019047d026600d844f00323c5404c888925b6101c2f18ecb252a06bc055805d229a4fcc13a83730a4506be00c801b1e2a026444485e30e5e562c02390990ca212f40d740479d964a542ee844b089e1c1c2039025057e0ad49828e3d06e214e41b580472a4a1654882872285bf0c34773954e8133006478a88870bc61cbc2ee801b080e113c225858b2096026417084c305be096a170c0990e0e4fac5ed8ffd096e0afc15a82bd0e7e18a428f8feb0e4609fcaa7866f0b5a4a5c30491b3115d0b7ea73805900b62b0a10dd153284e086a13ac5270cae094a120c78510fd08fe94b88b2835f11ec42b81ae83b71eec33641af88f617749d186e922121a0209dc64706a9006600d82e70031028e38392290b9204ea031ccb91b36071c6ae4019814615f478a80a300c61f6c8478ccf0a7600640d7944d01da118401884fd02a209d20d7cf150146018c3ed908f199e11ec29d801b003206bc5158c731bb209846e341af82fe0a9c22493251dce31cc77b8df32a420af416180ed0c9236d45ee8e0f04e623b44ca861b2b662e92051c0630992177478a801b014627a40d7914d25b614a20d7c1af0146562c78a8675003215640f181dd1c0e37646e38d3d1af6098c5b041af8146079cac540a3803600640318f152b16028c9a08675080e06ba051cee702fe548420380a303b6320c76541db8cea0b82051d3410cea0ecc7038d1518e63b2c992826502663c644c7406380360bc403181db13d215f400d82f100c6076c4f484c30036018c0ed805905e2028ca9284330032101ca738451252a0f0c18b83511c0e36d430b824083b7076c00d823f00c642649a0952500320b7a11fc01b03b64d04031801905e2178c515823f0766494c7038c7304ca371a11fc5dd0a22340c4f341db80c6006c00c81db213208fca9282df85e22ef46398dc7145609845ee8dd9056a3c4c2248c78847f006c17881db0cea11ec24580632132006420382a708664a5413984510786005c18b822f1b8e37cc5ee8ff71b69076e031801b00320bc420381db035f2ef40d741db80c6006c00c82f1080e0a9c219929504e611449298017078608bc62f86411c0e4c946da848b08f63dfc7228df2835f2efc6398e07145609941368dc71bb2494c16f835880c7006c03182f1035e19d423d84bd0a4506be2f181db1a0606ba0edc1db0036018c17880ab08f612fc29141db8036018c2f194530b5616b42d2801905e2101c515807d057a0adc2ee823f1d960d641b88046835f018c00c852308f6190209dc33f171903ce324847880c7018c2be81ae80c7006c1788ffd069a03cc00d82f1199e03f400c81db00de0164a738063144a04ea0edc0f30a3a144c7ff81da869b03cc00d82f10a3a144c07e84071ffa3ffc0ed806f00b2209ca059525252a54fc77c813a83b700640d784c508da00e477b41af803219020bec42f0e1103ce00d82f11ffe3ebc0d7817d057a03cc859834c82fb006c1788fff1f5e05f421784491d96006c17880191bb2381c6e38263145505f600d8fff05e20064203817d08a22ef468a8ced228e08dc097803118e505f600d82f11ffe3ebc82e817d080e0b1c7e8834c835f006c1788fff1f5e076c2178ecb035e0af41a641db803607bc1788fff1f5e41740be8019080e076c15e82c324520d347658bd506b20dc429c86d71c650d3600d82f1003209d66da82751455076e0f782f11ffe3ebc20381db058e00141f78473069a0dae76592db06da0dac3ac447396fe57521a6c1ef000a0fbc82e8fff069a0c241978f2f1c650d3611b803105c3144451541dba3ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a60f7870725321b440b9847d0cd2155c26285af011e2f3a3b8c29b086a1dca3b7ce6919fa135c73b476d878a4e3a3b4c1530edd1d763988e0e8eaf063c0c689b2884f399444d439b8b9a109c373839b0b1e4c720c2c4250dca06121cdd1cd031e0e6a395c393078235a2394c1411e711bd61d586828d670f24986455f88de157a340c2b52425196e1e28d688b430a8427a455d8fde4d421e6c6e117c10c861e6832089f33fcca59818087371b9c2ae436b803630321b4d4f7157d06be1b481cc82f74a7c78b41138de20732063c42d217501fe37095a680371da43ae817b00320dac00d85e3018e044c0bd86f5003201fc0f7836d035e172420b8f3926da55b4150872a835f00643599501114505ee00d8b7300fe05ec0d791f306d70db4089836b133a26cc1f98c232b9d0dae1b68113074a178c96c8a4707e655641cd87c6835f0db4089817b0b9a10848bd8acd25b227320bdc07f018e006c2f1836b02260db42e6842122f62c12089c0c706da2b9a03fc17b00fe0db4089886b1b8a43aa089c36d00fe05ec00d81131eaa16dc00c887b179626720bdc0c700fe00641b6801b116e29444b585b724ee1e043fd8f5509f226ea089c3f50b6e173c20f85e718261a04725407f80360db4063807f022e454c17485a080ff031c1b6807f022654fc0d784f88227044c3fc953f09f1044e00d80c70bc61bd439b817b086a10b42e68eef108e083c10693390e5203f40c386df0d5652a479482d1022505ee21680c70bc61cdc2e6801b06da54a427c87f9100605ec77788470fa2083c10693390e5203f40c386df0d5652a415290f507022b9c843865a89f3173c2f3417b90061f443fc8eef018e0db42e7817b09f20e945a545a18b4216dc4b58965128a0e941f992171dd255622d0c5cd0bce06be40187d1252e2ae42d0896480ff01fc4dd40c780363d541b689cb018e1d5c2958af711fe06ba3abc5e30eae17aa3b4c36d123106be21681ae8ebb3d5400d436d80363d541b647598a6255ca3abc39b0ff11d4656093368e7f0fcc71b472b89ea4cda374c531165917a64d0868b13ad11ee38a8df886db11ec1b689d088f711ec4e84599848e0a5a27ac4351fb1137643180cd10e9044e5de90d105490436086811300290dae21a81ef05d20daa23dc7f90bc60e6e825808086db173c2d985e6869b0fcc49442a5878e376409cc8e50736406a063c2ef00350266298889e808310aca7a401b80822a1447f8041003622fc2e685e70ff23bbc9c689c7252a395a00dc041150223fc00d931f0082272c020891b0082006c04c842b0b9a2c2c94b840b263a54dc56586df030e3eac555933d12f217241b6814b0409026600d804108564a5c96e931d2a6e2b2c3fd86df030e20ec7d5925f15550106063853111920264020801b02722a447c8931f108626943e292dc82730264063852d0a5601042d9801b08564c7c15284010d16166204cc0c70a6214b429585b30272006444588910856177423d80191f0a569c0d792970d561b7c43a888f1d0e4e8ca008feb03e206d404c4139803604e417a8a368273031c296852b0b66006c215931f05ea04e2152caff035e275a09cca5b035e2682063c041027213d415280c7152216cc1a642a589ea04e4152804109ba228227ac139054a006451a413980360104152813889bb3e4442187c50bd504e600c85b30b9a17a43fc87fb108e20ec26e8751065e177c27a85b30bd21ff43b280c7027113d62f1872f14d213d492f92171292290456883ab2b4913764668f911129131e0639534865f275c7c889a0854b562c02085430bc61cbc6fe424988f60202020c0412b15084e7ff8e4082ff156417a8632808316cc00d824900321734020852b0a62227c21585e7035e1fec43f87810eba1cfa020c0410b6611ec2e685e90ff202040bf89a48103211c77785dd24f2522c99c85a5010105fe2d9824908f610acad38f870dbe1aac70c85cd0bd21fe4777817f10fe03f4903948a80831734124801900361d7437482490032006c3ae80f7086616cc2e685e90ff61fa43c0847b08161c1c2f1842b2b4e3e1c36f86ab0e561cfc7ad84bf09663cb40f8870722a6084ca299405035a06cc26384cf09a2005426e82a50d120fbc39183310d7a0cbc020473f90de4a8c44a472b83e2006423d85dd0b664e8ca008feb0b4a1dc40da823f1eb6338a09cc13901fa5112124c01b0b9a150c98f85b30bce1fe412489d08e3b4a649bb46e9913e255436bd287146d1ace1f983f714bd1a060e48d7c8cb74f0c4bd46579fc639ca329c00d0ffd18560ba861484834174120433d867a31c2320c40d2435115698f84548a7310bc29c42bb8ab20aea1abc26b06ad18ce00c8b0c8c2f129c89f45ab894e18ca1a8c05906a1164621a8d8e8a77107c8b445138bae415a03fd15f125d006e581801b00fe16cc40945118b9e30ba27fc41d083e269200dc01b0a5601fc29685b309fe23dc48b841d035e237a27fc01b0a62218408c9153120e3bfc03f44f987ee0fd44bd44738b9e1fec2f34249885a09221b6c42b0bc63e141b692aa889317743b6436d8d5603f48258522849311ec2ee8eef108e083c10680fd030e4e8c88486ab0e5615da0d7d2ab1f0a03f40d7407f95c2006c488836d049214b42d98adf137e22ec53e842925b2392c9558abf030e03f403f436d8492) (ReplayFast.packedGroup 6 0x24f43808c748ddf17f4219925526822c342e584050dde4fa417e88510f8a1c0c2f093a9275a1c5c18584c92a7e17946e2886c8ddf10cc329d2550bc61cba2fec43324aa178c934872e8b2725b4199838982ee4d242c98f050342103c9468ceb07b64ea417c42e181de0b841c4931f06d60ab44b6438985c203bc4bf83890bfa0dac77384548bfb0e244b78bc706d50e261c482df161a551403f441d88660eaca85928a87130dac2f1872f071225fa102c5c722ae1d6c102438988663b9c91c82fc85c30dac1c4842b05c10e2620e85b70712569c370863314cd107600c8a630713173494388c8836316dc03f40ef81de06c453740ef836203bc20e8389033e257a1c4c0ef083a06c42218388883b06c407785fd06d61074377926712bd17f62fe836a833f04642f093211f820f440cc819f21fa194c11c9436871353e4a7e83f515562ac454b8d0f071229043cfc2f313fd195e3cf91c716a605bc2cb865692034c841ee8fc12646483448c46ef850604642f0853f2142258435585b51f0917f620e80ef05c304642f0853f21421aac17041b181de06c42fe836b021653f453a45fd88860ab44a9915f11e906c607781b1021653f40d0c6f104ae0002085c43706124a441d781a126321bbc08541b18bc606c400d858484af1b8456b41b18bfa0dac12b841d01ce04642f0853f0362428487286ab0b623e1212bc36b055a252c12b45fd8876178c2fe48a387ea16dc4478bcd09b23e3a221d4fd023217847e08199033e110a088cf0d248a03740688110888714fc36e80d52142150c89042578bc2046420e84c90a7e1494355825685c316dc7c24257888637c43e340ef81de29b40778257240618cc45192690876178c46a82e10799228e901843b0bc623541b5425781de4f0c54640ef81de095c45340ef84ae228c480920301de065c1b54901883a240431985cb13d6257a480ca5112b9228e12b841d114618cc2e58a4712022044a808f8d07ee2aba480ca3910061f447b88445074a2402523c5cb083a27ac8bd89609147095c4514a398b964adc55748a3887628e445185b5155d08a6383822890cb0c344f58f8d07e6219212bd20304ae291c93485e3149e54fc319841d0e9d293e21d88d4948f2a4c90148d58b8a1a7c46a4a2594c62ebc4bf4753805a402a3a7cc770e9e1fe212bc2572786232a12bc753144a107421d825717fe1b14199946b1521095e78685931e0a3474a8092450876178c19994910e660be41dd8a9128da54240008257282e293c3ac8acc944b1d4c5128633148e10742da85cb1851291e5238381088a1f1c42391e6944b10745124753957e1d4c6064abf883a2894549c019181928962e68a2487130e2444d4a91a3ea51749df4a858dce4c6a528c5b71dc62902523c98107ea30c43e388472aee473436f8c0915a528de8e688b0944b252ca908f8c93e35544ab987c70a62211c8e68ac693d716dca72475380361d4c93e801b0d5206cca0f49e9881253c244fc53f241a227c0a749e7886a47024e6c5c70a9111de21b847684bb097463e8e4304ca388a4e2c3d3228926961e9815e931f003400481c284bb097412f826b1911097672f825d197909a64c789a504ce09a465d49a5992609ac73c498f9c5a38fc1368c7a92c70a441e3495180d206ea4a6c2f30d4d25160a190f90a4524e60aa8fd292532dbc1ba491ba33209fa3bac6f90001165698087748223442c2ca85930e4208541ed81110e364de40af48ff81ce1a7c47f49198122442a48bc1e9013a521a488c3a5267d24261e9919a920f515484348ff8b8a439247ec3ab0612552433792cf0c9a2be246dc041109517f62e288da88931c1c0f792651e721ca43a384bb0296051c47e848524ea112403685fd06e123f69328f390d6a1ca425d814b028e160423f85231ffa1312145c60b051523ce2a48c0291e3177456048db91aa06c608c85e10a7e428412086dc822f045c8a985e125fa132429f8525036206ac36e80d5224251cc7cd84612a2d2356208943c9177132445d48d18dbe06a23efc4210fbd233e07e94ca91772b042ee853f268e1b7412084851175233620f87dfa806519a368c6d10fbd22f61dd81e885470a8c30648bb81aa43b22a4c0e5099214fc2a4921c916f1a6c6eb403b882e1724916803a91671b848e893e8915f1bc456a8000914315bc0f4410b821602740b881e88e870874715465781c61c6c3a1819f0cad227e08a80148bff4c847e083dd0332067c2ff910a91371084a6e48958e2a5162448c3070706536a2c1c7370b05223e2dd8bb09117021c00a417182e24922444c5c91e1a160e91491ab2375150e2a18582853b0a74906487586921c549a5486b8bae1c1c2e087bb10851e8636683fd031119ee8de83ed247e18ac39685c108161c1c9b68b170d4a02cc05a860b0cf61e82421c5c10e5a17e240fc42d1019204e1178014901b3c3c8fc47ffa0ba155a260c4c10a491ff6776820e82074fa408147ef87aa0a849b647eb9f46214a3f4c40f269205cc87e82048a6f0e0c18385368fcf40a43ddc50920b11e863d08c01237a07bc2ec92370b5e55b49c4923d0aad1e860f7843105de1144a48936b1f9e0b8a3c2c5bb2ab9040ea4592eb2672054c08186e3000d19a68fc8b0c899f1b440b981ef0e0e19a42ab84cf0b5d1dd68cc82c68ee7105434e86250e45)) (q (ReplayFast.packedGroup 6 0x10841a64179898e38844ce40cf8b0a033c0bc42d18dae2064222426d87e62792133c309243e16840b8424d9e9e4dd20bccf550b0a0934133926904da0c0c21882d102f2543c196905517b60b6c33a84bd095a148a196d02527d60d041968f4905b65014a4b42d18b0a178c0f486b10afa15a42b6867527d60b6c16c82d10a4652042a746b1931e254ca3b905520f62f6a136c5cd1151099e2f19485049a3d54133424d8b0a10d4184921f04da1c1c20885a102e21ac481d8833060623f422888950b9a09349f588a9910e24f494389de849b10443838309049a0b6c7ae82d1276e5252136c4350bc60c0c20293e084cf16142f1873318e637649ad826703d2061c49b826104da371c4548e06926f52bc2168e4a84cf173c2c2817902ee54842f388030fa224dc13682671c0e41546da4937942a3b5449b45a183ea16824a9d02527d6019c0e18255001a43ca49bc9dd13b6476449b455b800235bc2ad8de8929f093468f45858b0a0daa4a5c0fb241522de94b8a4c8c07180430188b68b1723dc84745858bc6161418b85490bc637942c549198396447247bc5dd09923842479d4a10ff522f676b8eb90ab6367a45dc5e1236d0f8e1f183d5292522a60338f7a9133019c12a488b845a4f523f9c55902251d2e6cd8e77039235722f2d3172b32225a2a4c549123d03a620280e88a9300fc005841da8ae27421b6c5b30e9d06462ac8c0c807f00fc586417fa50a4a8a06ec5b32a8e14c443e403f951617942a4803f02fe1074269836d07721d2c06e84050bc61cbc64182f71d9606423a5c4d3083a1a9c2d98d210bc62304603441d82fe134c1b6926912fe10749518a62883b173c2d992848323064420e8b4f149a4f5c4f1441d95b24f5c518419189a61a9c4c2894912822b4434583911ba100fe2a4874b0bca2a2c3f9803f160610a41dc80dd2a4215f44bf82f505ee10142f1872f0cea320c7658190807f0ee406e8429007e54fc72581872b4e4a5c36f8fab1595064629f83b92186173c95585e701fa1fe43fd841d0b263bbc3c080d5029e06445af816104b6506c4f2441d8ff61e043fc8eef07fe56640fd80bd083903768618177248a034406e90fd033a021c0f447f38a9217943a5800b15161fcc00c85cf119225fc5948a628fe700642f18f0d1a3a165c922938928a641747ff92690e5e1b54629474b8bca1d2c2a48a8b003648ac41280fd0bfa4d1ca9087f2904b10a435992aa8e972a2c00d84290e9623242e7938d1dde1fe45f185ea8e97173c3a5403f880a0ee4383803e8ffb0244445403f8a7e132486185c50bfa045408780d5002a05c427d8091007e07a41a183e520b11fce3558bec8f0f0fd41f989468ed3171c14080e51d4d1d6ea90894b20391d2e84787db01fa1aac3fe471781620052381c5b50b6e24d21a6cf8d13d60d32377c5b712611b5e2da89d28a932a2c16f85490bca1b5c57984290b9e27ac4be46d78bca0b7c2a486d715de1bbc380c5b72a5d1bbe9e189848daf179416f854915de173c36b953f0bce200c3e8952f2aa225249cd82f312811b5e2fe80fd24f61ace2db897e8bfb177438385c51175179600589d08a931524156932d06d5164e2ee853f24b1152658685e50b26103c00d8c030a7e15222f2d0c302ee491406e80d121fa067404388bd05f515262e3854905021e1c7434593a4d20ab400d42df85be2c322c0c5b7084f211463b441d82c2064204cc099084d0f26184840f02ee49143a38916873714b419f4389809a1da40fd419187721014106820f030e03f40f48917010e02441f1913526e506160c881848667171c383841711e508a65f885e6840b2dbc5f741118b6a42a2077c55b0001002e077800b040a002c077811104520ccc535422984520cce9a08c8714e908a62e68899045229e429885b30712006458685e50ff21fec4238781066647e4359894e8713173444c822914f214c451992830712253a114ca7b086649542f1872f08664d041dc822927b629d2114c5c5268210142f0870309920c2c9d4411181de002c0888205a63e29ea088c00b14de1074005836b11ee04441028ee70b0218cc3fd87810ff2211c20289530b6e08a418483ab23de47e41e481fb03fa2a340b080bd0b8a1a7c9d8868284530e6c5394205913a044411482050b0325549948a8e840b1fec3c0858112a5044644e80190222101410289528b034a2451a441d801603bc53e42298d52107453a41118b9a1b5a005c00b263e08a2005c00b0c66044400c8543990e044a005c111001608a49a085810a862c322c0c1110bc62d0c22a872e8abf03140618a3c8453002c0778a9c8223002c08882290c66150e21582f912bd0b8617c895684533b9c1b541118016044445485cd12fe4a1c520411181de002c54e836b0217178420487d308b25112005c0ef05c2002c98f810b29fa06c42e6842b0e4e21443e2884d0fe63f040c3932107a20f6c22194fd023204442f18db30bca16040ec81df03ba14ac2a183432332571c579855f098906c63708abc80170b84077800b04524d040d88b0c845322e4005842b045218cc17cc5b70e9d08a6005842b0b6e0be41dd822918121b7c98e42299576294c90b8c812511002e2c985fd086649549a08b0d077207c42f186ef05e24f6c412872f27d221343a587030bc2002c0bc9393045e08a43628875296e) (ReplayFast.packedGroup 6 0x294c15d818302da08ac2e79287117108ae0c1822a8267341c001813318b90aee4b7818383060aec01b8baf1092267a15dc2bb0e02060a15dc16d0575060e4a381830b9e3b543e787c506310b465fa8b0c857700dc43e4105820a0904884419b833600520a9c15304db3bbc212423f8b6e16cc497422b806e26f2114c07f147d07ae6028b04834f173ca6a41a380fe2ab20c1c037126105de01b89d082db05b40c1953f006e26fc2e785e70ff61e040bb8a5325462b820bbc96f02db060ca9f816d0b9e107c2f388030fa2529c4f58176833f0fc42e6842129a9060e0c18aef02da1acc0c2c3f1203905b601b816c830701fc01b8183135236cc2168f850d564d1c1708a9e830700dc0bb85b707ea4074196417780fe2572083c18303e6435a020c86717ea21a201bc1771eaa002c0c2819f2a02069c2e6803708664d0458685e1190e1c840c38041020e14c4798410788ea2b1a020cfe715a500de0c28f55033e01040bb81a700fe1b6400585e30e66041c58681a3006d069e0058893117e2274465842b08ea203445892951619041e0c28f55033e17340d3800b00fe321c0f58a531492409c08341ebaa0227c4570883d15e1069e51a8a810dd22a3201bcceb02ea0cd401b9022833f01040c2807f0bc611542c14199a9a6067c0cc88fb2215067e21c86f70e4205bc115859d13490616408804082ef067c02040f99e3e2bc2020c97f01f24d0402085cd144a4a1c52940419eaa03e49a08041113a22e421585cd10c903e64bf80f90b9a05dc9438a6082ef321c79582bb149103e67aa800b12fe07ac020889d118a03e44494041a9ee05dc7aa931f29fa07ac005844300822b3c5308a870a6e2baa020c1eb008206145248a731a1e2b1a0c2d1cd1dd2069a0bbcf55001653dc4b3817729fa25f20bbd1cd10a61f440d3817680833d54a7b8a7b157601049fc4177a63e25b2083c383113503e664388b111b628da020ca5300822aea067c98f2b2e3d6407c407f862e033c005803f0b9601fc08386d702ee179a083c07f0b0a041c9cb952080ff0c5c067800b030a01fc2c292691261061603f8317019e00fc5458585030a49a40838db3128e5544ac987c6835303fca0e4185819e01fc2c292690d660c5c01f8a8b0852061421783090b0a0ee42e58228830b1d3c2c7818512cd05de3fc884727d22a2a03fc5b7062e033c01f807f1515041e18b80cf007e041c54541118b6e041e214874e819f161408380cf047e06a425e843b02223d540bb82ed0ea905de2c281770f6e1f2441d832f1395033e7aa8111035212f42c2810702ee103c06783bb04da0b449e189b885a33d5408884bd0352267c20d8fb10dae4cba136c3090d72164211fc3af079104460838585095a0b440d4834d04da044411f42d18b0a041c16884ad835209b42569397068112b62e785852a8a179c3fc8eef108e10b498e948b0dbe061c8f491cb15a10b460d4826d02220b421a6c5b514c904460888a6485a31614aa2842d148a234498e41a98b0a49a4083cf55020e06a44cf423f884e29520d4c1a9020e251a0d4c1a90b9e16dc2f387fb0f023b7caae80210ff23bbc2f6815310920b2421241a98b9e16dc2f387f9020e16140d4834d095a56020d4c23f020e16dc2c281a9095a29120d4c4110e0e0c241d7843504ce0b440d494871141041e7aa810713a105b6377832c820f12f4083841f0b0a519c3e3884723ce485c99c897d11a2259a083c4bd05920c5c2c281c5109216dc20f85cf28ce51043e387c91dde1e042f6820f2b3201340a980c9017e05b4083875f0ed512f657784ad85de0bac067434d86120ebc4f3434187e6407211fc34d068208fc9e1889305de294a1a6ca6506830d349e184ad05de0d047aa89bc895b0d0411f8f5510f90d361a0823f2a423d5444082ef13820cb62e6832c86830d04a90823f1196173c2f388030fa20bbc76a8af08683548411f8401203a2324155c2ef15dd09b617782eb04d908fe09680cf047e0d0415585cf250e54842f387f9108e10c42c295ad161a0b44902896685a3091c5a642abaa420d040678807116d08fea90823f0b9e179c40187d1069a3b5425e423f9eaa1734a9085e70ff61e044e98931269a267a067c58504da49a416880cf04da0c342c2870708220aac11f4425a9160094975434d94a621244a342d18b0a09b493482d10b9e1614136841106321fe442380cf0e0e0aac6fd42d18b0a033c136870708220aac7aa86ef05a23d544cd43478b9e0c644228b0c86331acc2f342ab86120ebc2a7426d84da033c1a382ab117216140bb8f0d1a3a5754a48903f005a029c25f831885570d1c186826d0b0a22e420283b9069a173c2f387fb1006232c436830d0f02179441d81ed080647bc96f83050612224c15587c3084a22c21a6cf5510fa0d1e1a383030b0a103c2f184ac868f09b41a685cf068e131c21886530b09153e1339486898f25c49438a58868f0d342e7826d097a0d1ca9085cf0bce50c43fc4347886216141dc84050b9e54842f387fb10761fe426392870e221b144b38309068e14461a2800504cd131e8ca8a48897b294c943896c895b0ee4a41434d9eaa27421a0cf55133e0b46795893084db0b441a08585272e0444288901d074609b2168c585068205dc207843b019e3d54168838126b60c24a4343418eb617347aa8703065b))) (q (q (ReplayFast.packedGroup 6 0x235a199c00f0222217a186c42b0b9a040c42e88551146216a0d3c00f0222173404c800b034e0c341f888610fca1aac1cc9474861b002c42d891301c604642fe890e834f10ac081801906d22312088c42b00420c34003400f8132003c48f409981322742063c02111b9026654580990042069c0638111079a16d4239878122e62ab2088c0c7013200840d3883712ba00a408883f71539044608185b505021a24389883b08e5031e04c8333018e16dc01081a70222102c49084730f0245cc557440b8206102c58640c78666026401080c712fa2604081840b8bfa03f441240c791ae1acc0634333813200a401081a70206102c2078425161a110c1998ab4888710a42e7810307e20e5ca3a88cf2a0d1096081802112460ccc492440f8052102c0818aeb06662bc2205caef079a49b455643cd8042247a0ffc1ff000d0f26497892b0a622a12186c30d0c650e6e2da85cd0f2d0da60bb836d10b90d5685b81cc868f2fd445c409993a22a2c464809917ce1e34428924b0d563bbc3fc84291c762bec3ed8668825707d4095430d861a1d3a04cc0991516006407f8b7923c61b845834099803223141a3809929610d1eaa7842900321d3c4624341881a0ebc2d0826706121a0c90f8812867f27343db400f801e001a11ccee7000d006e46994151215006600d8019000d07fe3638632805348ac081400f83fe05bc30a8239001e00a20ffcb5327660f6c20981ff166a080a11cc5e102ea05bc30a900904710cd6370953c865f56149fe43218f022df217bd01f23860802170c16712d90b6e34f90d281c70c5c98f85590042038a166c5cb0bce200c3e88f45018e2f0c49641a3a9ee1fca081c02106d5038e2f194f70e6e0f041c986e1291d004e00982cc81b30fec3fd94b9100500fe2ff80df120100962e7841f05b5008600382e900420bd400340218b9a038c2db81c5025a03642f387f90ff6211c3c0803f085a392c95595ad034600843808aa08043211c77785b716fa56ac057802102ca009201fc5cd0bce200c3e887f9108e26fca5e91e7007e26ba06cc5cd01c616dc00380d90bce4a5c40187d1297a0da2012c10300490b6e1cc9506859b0eec0b8864081c7001c17a8aef12fe001c071841303fe05bc8e385b116a647cc9969215059a001c16d83f101a6005408a814f0a56574216dc00701a6005408a814f0a56307c55742cd92fe001c071841303fe05848e385b123e64cb432b89af0f6a275a133c3af04cd0aee8ce85948563101447e40a38826028a14ec6090e3908a608a8592843b07cc3b841fb838a16120d3c3170a91068e18b803e81a7034c14e4177838a0daa051c1ef01450376259868c81b30ba4005403780ce3de2003ca6300fe178c00386d9155a2c4c36681a6800f068c1fc821d02ee173c0f6803701ba49940b78f3900fe00ec003852b0a6614c457d8b030fae0364075847f03f62a2c14c8fe915a20ecc16641fba4ca05bc94f82eb2446432451587930a460b6c62f400781ba00dc10e8f3902ee02f49b485c90812001c2f1842d0e9a52c407e8b0d04520bac158936d2aaa40bc0fd42b18bba1efc0408fe0845300dc06e807f0076068c158822911110ac62788229907228aa01bc03713a208742e7928712fd087600388c883fb2abc10e8a2c83f71344a2941eb940a00020d3c72f1c2d05fe4c781e881930bbc545404d8b9e23cc2f34007809a05fc06e807f0bc6001c91584092a021cbc17b8c8313d203240d394d708ea28320d3c57d0bc61cbca6b8a27141e0e6c51040c98bc61cbc353807f1646383a05fd4fb03d1013606e817f00fe001c01d857d155a0bdc33a82290b662bec51586650a5a08741ce833f1c560ecc568400782ee173c0bf8559038a068c1fc86b312fe179c3fc87fb1dde1e0494b948b25d607f40fd804d017e03240b2800682ff05dc0d181a70b6605fc3d08b0c82ff2c4c0d3803700fe05fc4e88aad161a037420584d30bc656b442687b91e1207ac568417f834e05dc4bf85cf0b6605fa0d3c0dd034e08a69158b0283d70bdc1778448834f0d1c0bb4185873a22ca0c1ca99273e2aca06ec0dd14a60374170807f0bc6061419a8182833b56b44de418581ba0b8457041838d4e1ce408686d9066e3b62086c68b15e9037608680dd05c229742d9818501ba08a2086c18301bb03740f585b3021a01fc0d3873f114d037608681eb006e01fc0ce94bd0f9e1f1406e419d8b661d6443b416d86420ac2086c1eb00fe04340b6819d0b66069a0cecfbf155d05b60868037057504360f5810d0b660d02086c16d24ca3ce425d832f253e03440ce816f03d600dc03f857d1356270c1cc852d0bd61fe440188470fa20d544d1810d242e10849569577177226d20f5c07f006e0b8419a89c703d62aa21c1c7d92989069e1f9841f034d0d3629889c6865f01fc2f1832f066a1ccc36c8e17154e2c3a19ac2e102da01fc2f18582865f01fc1708335006e0d0419743358b662fd4554432f8b9a009c2f388030fa20f34a5e89ac85c30b84577432d876a1662170ca6302ee0b842e7841f1daa1f1c777820f01fa1f3c3e28847255a1aac2f5852b1b590b864668b0c85774f0c4e9422b8b9a108460940e5a6220f543db816f29a6039429f920d113e2e743b4416d95de05b40bb85cf01fa107c1078eef0f8e5544a538228830700dc4cf416d8306) (ReplayFast.packedGroup 6 0xfb4405923080ff07b48e7816f02c246f4175925705ce0ecc03f83fd0d9a56b4216884b0f6620ec38795bb1682487c18283250e8a0c8c154839d13bd01fe05e95ad10961ea43d98a65145a0fe40fe839d02d901365fa8aee808300642ac94a5076a0104075808b243e53cc608832c80830064a5284170e0e10d42e1855903de1fbc9b68709016a155c5b64027800e28a200dc42124c5006600c800f24d6006c536402587ee3bf41c68a948037006c2ac85428037006c007926b003206a44d5401b801e49ac45380198032006c00380190ab2321c457401ba3ca1fca00ccbf515162744464800f15de46f421480ff0ba6006400d8a630532203416b8b030d561764607401b87fa3b9c58186cd0b72062200ccbf515de0064012801b151a2bbc00c80250036274c0128aef0032006c46580ff03da10ac5778019004a006c77395ad1096213442788510f721ebc3c68f090416061c5688a69085e0ecc1e5949a8037171c8ab816f1e8215640f78707003500960038a89000e273c0d4802480332bbc0078b13062e1cb400c4025800e231a010c00715d9006e26485d90a7a16bc3ff930880334774920400f800e2c42005c6ad105620b442387b3244a1c9a003c00b1eaa003c9e18019000e01fc00582e7137d006600780070b0a16d4085400f8036001c03f800b05ce178c012800f11aa275a007c0070b0a00642db800f004e00841a68ad10dce35e2010c0070b0a008443f4027800e1614007802100fe002c17381a310f1009600d80070b0a160400740198016001c03f829b0b0a0b9c20685e300321cd45de8bbf09e9006e0038585001e008403f800b05ce009c2f1801b126a24b4431801911aa108411f83c88037001c2c2800f273e2b44003858500fe009c005898500331c1c10e8340800f2ab4003800b05de006c2db85cd0bce1fec3c092a10032001c94b802112060e4c8a7401b800e006400d8027001601040128b730ddd009640080248083002c0139297004b24ac5b9811312d1006e003812d0036173c00582c90b6e0fec02685e702d205943fc87fb04da0c8200dc0070032010496c802712cd0066003800b059204b42e680190b6e179c3fc87fb0f022df4ad5816902ca09b49508021018e038c5b9891c8033001c00c82ef0015006600d85cd000e00840139521033e00642f3401b8036002c177800680370264003800b00363bec051401b8132001c04081030036009c377819f1259006e051842d0b9a0e7c00d83f106e600943d194748147009c4be4099800e002c17780070102040c2e2800b022e009c1668db324da1bba040c007008300840204019804e04444694007804e0064a90800b0b9a179c3fd88030f021f4404c92a12b56001c49088e71e0e4d3484388ef05ce2432003c027003254842e685e701320fec00580070102028c210822b01b20e541728a2c8147009c00c95210b9a179c3fd8099107603e204cc5cd004e006441489808037009c4b640198b9a006400d8633001e009c2db85e70ff61e0495095ab11ce4a1c4774041804e235a00ccbf50b9a006400d8f4510be2434943804111dd006e013897e8033002c00c80a305f2001a00cc01b17ea006400dc00f06d5006600d80190225006e00d8081004e54fc2e685e70ff2211c04c81772b5a2372040c0a30015006e013953f0b9a179c3fd87810ff2211c0bb800b1172006c9bf819c80531c1c3a840278052009c0fd8aac8053020401483f1004e0e5c0bb85c703de002c2e694750d5604844e885df09924bf409487db0a4a519418e850a82430b440144081804e173c014839707e22d2c3e38847083e541c07e853b030e10ec0fd800b0bc61cdca3a87f50d561b7c0e282a51bb252a41e040298736002c7aa89d1005204840138191161a009c0bb85c70016132404087f91c7617ac2958b1315f61c1c58f858a8103177401381770992171c1248081063a12145608b408323002c7ce818d0f121de41758ba9145500a60908029119104861cd8af1004e04845868f39004e05dc2e381fb03de178c39b91bb24521a6c2748274824307140c84027804e247a04ccf550015009e04c82390242108400580071712009c3a7800e834726ec4d88f83088d048600580071712028c4df40998472003c08585b3273e2b1c08585b50b660264585410b884e003a04cc0990015028e17380068133001c14d85e3086a02643008c2b0145026609085c90536104c0f78435043a1c24a4f82070d5e092c09383ce80830b9c005400f800e0084319400b9516026400781770082042c2e683190132003c0bb80410216002c3fd8781254225fa020c00f0082173404c800b063204463fd81111005010600785cd034601040bb812d0bce16d45e38b1283470264005800f10061f445e18aee82231e043e892a1178625b2020c00f0b9a0264005933d001e05dc04c804102164c7c43740418bc61cdc00781c50132002c18b8111008235944be40418132002c18b81a30081044600781770132002c141834705bd003e48f8099001e001c6438111025a18cc9a081128223003c04c931f0665003e48f800f0222069c04c800b025a07fa0d3c12d000e18cc04c800b17ea069c0038af505f3178c8a841a7825a001c319809900162fd409680070c6610ac17c836d12d504460078099001604440d3830d06661f94355890d2976)) (q (ReplayFast.packedGroup 6 0x2fd455682d512fd0396589897f001e0b5448f883f155a039420f95bb1e210b56935891e85a3107446494f7001e2b444bf838b119220fc53183f311350b362a981808553361c2ed85c3097605d438d8b76826b151409a42a58612144490542a185ce299417382a108ba2ab2150c39d147d0a0e1338682823b07c416993e3023900de789803717b50906264853d0bb213b4120852484eb14f42df8bd9262909b6ac2912109d905f6305845302f909a63009470825707c409542658b7e489a129c2eb1515081e2f489ca83f725248ea897883db2d9c0e38b8283532d7458c81c716e9009e9858127004e0bbc16c82eb05ce07b421882dd04a606a40f983e503e206ec80186f083530f5c1f28f730352099400481fb07ca0f5c132800916425524337867508fa081c2a092f284cb513413441a983e207cca2782a103520a0c1368265289a09d2132c5ad07ae168c1f294930a82147c251905304c90a861eb81ef07ca558a141c1f116aa0a0c15080c310e6220c5c588c4854307bc0f8892712762e2c49f428383e2261c4ed8b8b13c1094e0f682eb05ba0b6417780270b5a07cc1eb85a307ca16a40fa81f10862094c7b9944f0aee019428780152802524c24180ab22f22c84136c0ab04e9094e2b7856b05b20f9480182e705d60b7417780270b5a0f5c2d1851f04a6081c0d442538bee496a0fdd0ab290d07b616c802703e60f940f8843103da4c2c1ba837700c215bc0dd41ed85d6009c1e18252835307c40fd81ed217206a2129c02705d60bbc16c82dd05ce094c0f881f3289e09b213acb9716322e4c48c8b7484db07c44768aad141a26541c28b7a84cb2eac9789371168e288a129c253078602ac2d685a3040e15049714207840e2e5a129c3c304a5009e007826d173e009c1de80a30cea2e9c16c8b9303be15ec0f381e516ea550458c8b5d00020994411426d804e168c2cd850f089e17e2013c3d708620bbc0138451034717dc0074027824e028c0f782d905d60b9c5d0826d25aa4bdc7d28275004e2f045a381a284eb07bc97b8fa5199a168c42186750d4e547c12d8a2284db049c051827505d60b9c5d08283004e15ec1368489024218043038fa50d4a547c511428384a62c84a87947721dd09d60fa81f3002a00d45d0826da38a07a2134cb1d20aa2c82129cb1d237e2c82125c3e7000a0d0a124cc01001d08fe3378faf283108e6aa6950c83c300bc0f0882684571c1c86c957884471c1c2089351086e176c0f885c10612182c303867f0d0a1bb4abc85af21b2155c1bc8d1f00220eb4129421d886a1bac4a74007800e2e62105c0072295081e003890483ff001c69f41fd800e2b920fdc00711d507b600389928353001c50541a7800e2a0a0d1c0071611067e33b8f3282b707c40ad95cd10d64d120cec3c711ca066658a8d2c80d301a402d84c4832317dc26241899bde376c80b8d30830734cc69a84931a6105de6fc90171a6505b663981c71a7905a639891cf0e5d0596058813f296d04d62eb8fc102323a442fc41218e8200f450c41179022161c40884c90b862c7c22c9149043222ec03491170405044622b927307a21f4c804410b8a8228ea081c3f5184d03e628b918281c731846d1801d04b236dc14b864901f237240818d0b094a038a081cda318c2040c071cdcd096a4afc0714103800e192400e84951fba3ef43f087e3025a04d47b087c119ba00e4058905b1ba2186c11182a71fde134c29a40f98922188400e845b0c921402071cda31ba2186c8878cdd2a363fd43c880e31baa189c3368aa30c9a374c00086790d6e570a071d10f19ba3fd43ca88170c364b348bc84d30c9654246e9870d0d2500fe58687df007d03660739314807f03641688007162200fc4af8ab1135e1b8448383a30f3d00fe2a2803e81b328fc5fa8a60818f26ac36689d281332c4c3668aac810728b436689fa8103285c1ce8aa080ff00642bd8b0c809b006458680418af6003a012c3f107050066003801924d62c4200cc019001e009402084090862473c0b781750b8615640f7857f0bb214f418e84c9219242842d782d50d82155a020c019001e009404091cf237a0bac600804d0b86010417b94910d4e2c8c03f857f2182079433a826880ff26244ec8a01103e27e2020c01905ce00960268019004a0664041804113563b9c03f40418106003c0128ee7003206640268f39007602644cc83f31dfa0e341d189a70082262204cc0251dce020c01d800f1e7201342ac86e12b5a000442986f10fa2010476a939b13b1020e0268a9c80ff1b84930841f14861facad64025809a028c012807f0d4e2c8c3ae407f801e170c2ac81ef0e0e105c9328f39087a4db40b79491016a17642d795110aae518430286bb01060a12012c0a3009a003c00c863d153a26ac03f87310b8617642fc8559063a0264012818280ff013400780190ab2031c03f8112818f47fc0088b530b86104c1018ee501ae17dc0f181e52446076c17282bd204a27fa051c57f001d02662ec84350b8607bc209829b23fe1c241f780110496049c2ab8507079d01fe21a81ef082e499494f91bb245205bc31586db06221c24150801520ca487a026c04d0032003c04091cf02c2300403f809907fa1b3456889d1060e0e1c3d88f088133274cad6884d0f723c24569407f980201fc4e84081a39e05bc0ba84310e5a) (q (ReplayFast.packedGroup 6 0x11f400480172062347c859800700aa041404a8d7303a7071c69b41059ae2071c69a40958cf21844347881510363e9c3a4908d044e369a02acd75038e34e2003cc35189e31ac6338c6918ca136402a8006808b04ec17a804511fe1cc2022c2b905860bd409d80e101a60c24206800f0a8a0bcc0a48319008a0fbc04a8b9b17462dac59f4045857e04ec0a4840d01a60c2418c81a705860244007854505e60bd41af836106c61cc4000869d020a36f466d8d671b4236e40228dbb22c6370a0d3c1a71b6218746d241a78c42187c6f1410585ea04ec06987310d2e1a74048836300020d841af800f107e020415f840d061205241a5949902c20c6448f82c30bea0c7c18b8545069e0bcc17482a7025a069c03781430d32430425781d3020a122c2bc829d0eee1de400186ab108e1f2c222831303c207fc3c8822728c6008c66f41ff8f363e9c0298fdd04be37aa0f0cd6f1ad6135c66941a78c8e07845d281a7189d07866d48cd918ba369426b8b95093607fc62f91a71b4d069e3238ba5186a318c63384d7008a288c632916318bd04ee04880d306121034007854505d20a9c92790291b0a41842cd81a705860ae415f873d20a20b6c803835907de403418c800106c243fc6f38db51af6371c70b81e10c3a04ec63941a7801e3614581800f1b0a15148148e0f1bfa135426c8de719da3814251814121ed04c60d38a1481230c7c069800f0a8a0bd409883211bb237446e68309081a1cc40488b0303321354a1a8682863f020417982f5063e247c191c3a514290c8609880d30612103400782bf068a05249279050863f02041d3891e863346641a5862d25e90a76ab0829d08450c4e3928ae285c3135c0ff40d3801e020448f802105e60bd406983c504ee15e4170898d25b2280a170c675074a11146e787c71dde286c38593d1141909de378823d800207f63708a08834f069c1fa8991184e28ba0d3c93f12862eb44934199857a0afc48d40d385e6066434c82f501020f1417485452792096c2a2819905ea0bcc040813101a60ba49e483c5028e1a640d384b9260609fa0d3c25b26063d8c13f419985ea0bcc04083c505d215149e48bdb05e604c4174854527920bd404083c50332034c15e82bf04fd06661d4919918e904c600782f5020723fc48a40e7a3065442069cac701ce040c17982e91d960bd4040891f01a604c43b681a682630084073810305e60ba476582f5010215e41e28675138e247c069818b1ad2475c9f5410385e6288a073c2f305ea020448f80d3004206f4073800f107e04c45648965020626ca098c08100420bcc17a891f033206f409841998eae062c4e44131923e034c32d40e78102247c01082f305d20bd40fe8a1314f22ae44dd8545031608f49e48d6681a7034c1d0838f1571034e509838b140d008617a82e905e60084007883f01ce02047e094f72a62034c48f8131057a051c2a2932107a20f6c91a8119078a0c8c0cc82e104ed04c62a294f7064241749da83110001039e007802102323f042b684ed1605034e08c85e10a7e039c36e90a1029e017c257912080430084040891f264210641e883db05d253dc1798fc1246a046406982f5078a003c41f8545074a04c405e814701be0af494e86f1111e0cd474282e1878a17d4398823f18ea06661d283c501f60b840cc423f8cea1dcc11f413185ea003c17994f70102247c01083a50a8a20fc1e2932108320f741e883db05d23f0491a811901a6053c874876f06261cc42b6929d0af20c6401780310cea0b1c1708715162a0d6c72381311c6a0c7c55643138de20c4c19a888f1b92135c6e64021a9ee3f0406982f50042037c94e83238de20612170c3c5068500861708020864304647e0814f0a4612bc82142e18102247c08c8fc129ee034c17982f5253a003c41f85450af204d418c83c5029e42b439882e1006221d454e43199f8215bc069929d26420f741e894f705e6046404082f50a8a15e409a8675078a053c856873100620b1c43a87150726352c6a486f91a8d008604081191f8253dc17982e905ea54c40108545029e410c257852320be0612189ce7519f6135c733431196021b9c563430d8a8a003a183cfe506950b6e20682c720a20d2a0afc6310509024620a94290509020617482f30102003c17a8aef0afe19d42bd809105ae28bc332854518d237d424a849b1bd6377c96d918918bd02ee60b80bb0936123465340bb99361254744409185ae2bf2040c00f0af64854048803f010102460af80bb013e02440f381e3060d02060f181e7010106160d880008103024404f815f082a01ec007857b010202ea03dd20908ce3c0c03d408185ea2b6c20a814d0286051c17982e905b6020436282852606000c33a8a17155a0c7c417839d1a8d020633a83050e2a020453b8a1115ba061454d4081810204c2183c415028e05343408875116a4c0ca60830584fe2c0a0afc00f0286051c0a6921505ea1cc42bd81e703c6077417c8e25060a10340af43058db208e470b42f98b2e446211cc03f066d057e04880870ffa4dcc11c40bb801e05340ee81e30286051c2e084150bf23d3438f859d0b3e1a7415c80bb0ffa057ca8683130db50b7e4b7898305af04b416b82df083e0fd477591f885bf003c17c89d123ca2b441c682df183225fa17cc2df123e30844bf42df825a07dc16bc2d1001e) (ReplayFast.packedGroup 6 0x15dc33b8f33008904a6007804b01c600f40178579023210dc21983e10082177c0f885090be616bc2b181390bee247c09488590a064be46194129a6fa247a071c04b07b604ec09480e28277003c2ef852909a219c2094c5df0096084480485530aee10dc0078677024a15e41b7874100820464052843307c204a42e08ac11e661424022c04515f504a639886771e66047e2818afa81c7047c45290088097012c00780e31fd640a409493211eaa0f541e981f102b6527c17f40e383e2003c02583d90bbe038c3904129889a1cc204acaad02ce25fa025c00f009635b404a83eb03e2038e09d90cc81c3119498089f281770edc1a1404b9ada06d404a83eb0082003c1b7891f0bbe148c7f58edd0232047c09480b7031215e40cc856f01c6012c055821b017603840228741231238140698b150305038615a80d303d502ee020844f0789012e020800f012a35b40da81ad0366177c76e85230af20fac7f581990ade038c09480b706de046408f81892012038405d82b905e209e4398804b078102ee17888c9160623e405d40e18702247c178873107262adcaa580e1215e0112071c36f0a46046409480b7123e19d415a909905260a4417880e310b22adc06c807518cd02ee4ba8adf0fba29fa04ac095051a559204ac00f06de01047aa9295264215e40bb809502923fac81482bb089e0bc433a80ab1d9601149f58a1e812b003c2ef872103e202542cb81031fd5025600790cd0bbe1c840bb80bb03e20fbc04a844f0333003c0f887e6812b003c1b79321219a177c390811f031209cc22885f71eaa0bf4129800f0af201041b7891f012a06640ce88bf01b201d468d829318cd067635380f704fd06664648b0315fe20f452d41898b8617ec9b64177801e02ec0a48feb14750256232954b0c0a02520a4c00f219a177c39081f10277142408140e381c6372a081c5f320b102ee7aa800f03e20fbc1b780bb0af2040caa5930106560a12081c5df0e42003c86685c103e21eec081413980021b8c5624103817607c41f793bf001e15e42ef940f0e424c849a88b4502b617041b780410ab2488476e856f020604e409d80d9119104ee000830104b204ec19484a1215e54aa09dc017062e0964116813b065605246e48da30416374209dc1a7027636946d38db10c8a11c47d38d2b0faa413a09dc189044a19145c0879082730fbc09c8dcd1bba0f141938329065609640bb8da882734d9c48f8139027602ac149828f1de104ee00b8317008a19d412c9533045a03dc6d482a70ee6087c30687910c6e19447d3813b194a4f04642413b80e211e46f44139865242bc7318e6b0922323a081c91f10b22adc03a80d901c20cc48578cb70df632d2070c91f10b22adc06c80750702319c9fe803110ea0bfa06cc52f1605034e12c8aa48177003c0f883ef06de02ec00785c10bbe4a5439081ad012a1af4302860b234902ee05d800f168a0104056815b06de35b40da809507260f043028579057619b426d83648177177c3048721012b06d418a409199d23f7c81040819cf239c426c8cf680ab367c66081c71ac5010e1d280428097197ca9c40378af211aa010c3d12755001e040891f006e001c17a82f301020f1c007854501a60084174804b02863c840488fff0a45012e0258007001e20fc17a808105e602ec0568139006e18041e382e913ea4e1c9f5404b800e003c41f82f501020bcc05d80ad027200dc30083c705d219d4261862913ea4e1c5ed4037800e0bd41798081078e003c41f80d300420ba40258675098619bc96785790c9a247c1bd80bb206200da025c00705ea0bcc040800f0a8a20fc069802105d204b402a809501b2131402540d985ea0bcc0408007001e247c174802101a620fc02a92db02720f1c05680bb13ea31d42b69031046d02ee056819c812b0bd417482f301020084069800f107e001c02a8103078e247c23281390af202b4236903113e901561e38545028e050c790809109da015401984b908d1024625790f900be0dec054856d2061015648f8139078e15140968dc91b6e372c26d8cdd05c23732025c0ad008a0d6c6978d35188634c400f8b310c763ef43f0826b1e9634ac5f494c10331011605d8c1716b2325a003c00f008a0364003804b056e1514182404b85ea034c00780910276011402a808101b2247c07085f5061210342a2883f05e60b1c05e81470282012c19d809506b20fbc3988419047e317c5118941111e285a098cd7303a631aa06fc48508fe161a04ac857257a06a2025c40d00950156206833900970a143984007801e011406c9199001e011406c813b0bea034c184840d05ea001c06f83070e8227dc0854007808a103417482c7053e015491780d3012201541b382f3075201140078545069e0a9c4a280071c1236bc7008dc118da184411a40078122008402a90a305e60ea4022800f0a8a053c08a80950096001a04ac56b09464ba2025c00f0a8a053c08a80d3012201541b382f30752317c01090a3008a1034163829f0102036448f831f0bb220fc17a812d0a3e169404a804b0676048414285790261025618b82a7002e545401e8631209a04147028f4f0c6e122c3868fbd012a37b202ac045081a0b1c14f83dd05e604ec1d48081001e036448f82f5012217d406983170a8a008415387310e1a1c8ca9c8e05067641247f2848b0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c12034c069001e032406882df0a8a0222068c119001e05142d380c90e624a7c79c926501a208fc317406981923d5410a800f0a9a176c2bc857f05be170c2d381190e62499c5a2817b24ca1ad43f480690512086a09ac2a918cd0466007914925f605043334089801e3f040d6813526420f8418383d1023203247aa82150bb61cc42b685f500961484070821309a20224022421b8522086caba410d8192001c52b810d16050cce1598c6686633aa4ad08d98841f083c65d432d85ba5492195c3ab080a0c24aa486751e6609f457c43279bfa0ae46394325a33211943a086312a310c8e6f38dfd050637ca190cde71c0e0ad46fe4315862a0c846ef82831bd50c8615a829f1bb50c7e2e1800e86330ebc18481e9122e02741e88928862b37a46ee829b1be90c4e3988707060f17640f88f5502320c1c89942418a7a17642df86dd0482128c91342fb81560bea123c3090b22091c2ae94930136447c77943078a7a4284071905d1f950c1686480e306de155435743019b9637341528c6085f719d4155401980322c3217ace971d5e0a7465b42b39bea0b0c6ee42ab85560aca179ccab050632d2174cd0d05523442159cc6318d20a6c632424da1f20932155c2ab1bbe0a746f542ab85520b0c6ed429999c20aa4672426d8c86013c33c879d0f4a1b246c0424da0c60dea0a2c00f0b86176c0a5814516ed0656094824c819303240ca8b1281930aac1368b0301920a643458f9110821eac174800f08020acc05e91bd12fd0aae0038a62854732f476182a51d6909b698f800f04ce0a8c4e8872d04d90a8e915897e84db1a4458942679b0a003a125c6550a3a1224116d597029d08762a290ff23d5083e65884d9187504ce0998da8840b51244db419981960bbc176800f000e2c0c1028a6914ae251c1fa8198840b032c581800f05de0bb400382ab07e62c4c0ccc3091eaa04b4301821d0332250416f893311b20e842ea853b040a006a0ccc199041d087620887070b7e152c18483af0496099c136903b1c5e13ec27e871505f1083e301830911da237c1d18efd0baa241c491853b040b083ca3a4199840a11143e38eef108e180c18489d10332522c99c924b041f061c36f86ab17a21b4415140cb85de3d5417682c9000e04b4065822d15e2285c4b789bf0baa10b4208870706124a8c3bf8eef108e083410793392b5a492c0c380fd0dbe2bcc355821c845b04b400382c905da3d5417780cb084208b478e8984845b1044383842107e60c241778f5505da3c744a082df1266519c1d185d50f8e211c99c924b0dbe1aac70d853b01fa061c10ec21d17760fa42d68bc10d121a1c11640cb93c6295c4d08947083e16ec1fa888f29460e8c2ea80ca85d30ffc92842e18caa561a16dc60b016d0b4e1398dce85a3101c64142cf8af600fa0bbc0f702ed0b2e1398994858f04a445642c3893a2bea03bc07715f50aee2978afa8573126c57d42b589322bea038c07115f50aa624b8afa854b125457d429f89262bea14ec49115f50a6e2478afa8507123457d4279893e2bea139c66515f5054e1d581528447088c007426d875e0a0a08bc53d022d09ae14d87ee8203124c0804261896e3df205dc4050175092e1d782a4847f05bc1544051827e1d4a027c04f00a104d609a800e846f04b402640138022004a116c1092a71089e1ec824a843f0424abc421b8212133a10bc403071104ae09582168433170c862802f1e15085617d8007060106ee3538e7b1d9e32f472f8261015d06261678f4c80eb01d457d41839b0a19ea0bbc6a702ee081c67340f981f21222049c1830311022604980890029016e02d93d921ba06ea108c00d002202a2105c65d0ca201120cccaef03322c320d8c1b105ae2b5a102c3a7064507fe927800e82bf446c0af846883d72bec6c58de683c31b84462404380860e9c1d183911205010e02188e280f301e457d4045898a0112005c39f0dc2174400541d38e5a003a0d9c47b1bed048e1d68122834f14f413a90ed04da4cca0b3c69f082a059c876419f860218f41814111863a04420cec4210ae5066661082d0822314f40884195a476003a088c5d90b8607bc0ca84c90222045a0cac4c90a7a144c08b418990ce3d6c4ad41838abe22320bbc17909ba21ea09ccf5b12ee030c52e411d823a0b4c9a8953081b34624acf402983de17642e0870719e604e401481950a36146406c4167a44e03b403d4153861210bc1024149880a1bd2065c53b0efa032c0a987c68277170c862820327fa016410c41398bbe05ec10a408d886e4d4439081ab011904a630292d28213170400740e38b7e13245b640af9606278c3458a3080a3190c86a404b801e012c07180d90a4615148998541001210dc21984390082247c10485590ade17dc0948001027201d468a8e131be631cc31f805127fa11e467687e3015e1d840848d151c2631cc16580ab04f6371a09cc01710b234547098df31bb218fc028935d078211e412c8317045a1f846da8f611eda087a094c43702710366071804b086e10cc1f0800f0bbe08442bc81290276147c2d2857715f60464464836f033e036468d413b801e046402085df03e214242f985af0ac604e42fb80fd123e04ec42c8d7b1bb234f40e390fb18e504ee48f8aef074a01d429584cc8253003c02580e3007a00bc2bc8211086e177c094851f0b4a) (ReplayFast.packedGroup 6 0x45208dcc49053e311208acd331a6a09e4621410f801e15e44b984650c621d048c48e271efa00945568095021e34d413c9020821f02543a08d328103003c2bc8025021e3df471387412602467458180810236323c69382a90229046e13c8c3709b2324a087cb03001e15e408d8c61021e373208dc1471b9a372426b8cdc822b15b4735410f85723722086c121001d04166fa8105054a15b46f540e5804a0714007814704220862067c00f0a8a175c00385bf099208a42bc8d85063a2b0406a878f21da28648299542813f377c15c82b2813b00941d2806c810f0e9c03c81d0807f01a44e89457004b01b416b800700da00fc3c3800f123e00942bd8069033a275201fc025000e003c0f793110f6e499c1ec89cd0502038c5b29192804b0c34012403b873a1d0a012c00f123e15ec2bf809f0076009404e810d007e18d4067403f923e009401d809f013a0434007857b01ca00fc043857f03fe06c2086c00f0af6039401f81df010e15fc06480070cea043402290632b0e2854300823318e90436043800f0afe11948ce93010c62053c086800f0bea15ec064872302520f4c1e8821505b20dda086c00f0afe119431893010219027648f80250076027c043800f0afe027408785f50cea01144b98465233a4c04318814f022a0436007857b019208e401f810d1c150456007857b01921c8c094821505b22712087c91f004a00ec04f809d019d03460d68ead196a0a7474a40cf801e0be40648fc90236085204ec00f0afe19d4007809d0b8607bc2bf857b20c6032406781e5218a080c0a083d107aa0f644e286590912176400886bf0b5e14541718214819f003c04e80cf0b86001c17b857f0af618d4831808718ea020c36c81bb015e1a9c06840cf801e15ec2bf9063000e49940f2837b0cb242dc094828b0dd90276007857f0af6418c04380c9000e00fc08a80cf0912180432c92930466271450a825d04722c5c1424087801e15ec2bf81e7010e0774713809d021e093418a410fa5520b1c1bd409d828e027418794730ff90276007857f0af6050c0ee81e7013a38a4801409f80760094007891f000e0c241d7810f029a027c043857b03ba078c7138319013a052e33a8314821f247c01283af001e00ec2bf857b2a960c240648675042a0aac04ec43520c64934801403b804a003c48f80c9000e02741da857b00760b54184857f2a96043c186804504fa0a24965825b0e62104410f8343223e07641bd410f801e15fc04e857b076a418c0678ef30a8a418c0078007022a12242ec823f0cb2043c0cd837a822b019411640cf800e003c7ba85450bb2033a083c5d9001d03960ec87472189034636c80d101323a72068c2b5058632ca01dc91f004a0ed404e800f0192001c036857f0af60b3c4b980d101ca17dc39880450076418c14b40e5801e247c0369237059d0346007891f004a01b416785c30afe15ec1da80c9000e09f4965909d01ca193494980d081cb19b48bc812901a30a141e9910680db03245774025801e247c012857b00da034437880c903090346007857b0afe0e04003803f07761bc421080d1020e03941184107928e24fc19a808881cb000499f8a4a81a3001c3c383811df901b648f802503ca079c007857f00d2032416a90c524ca0efc0a586d90522253403680d1018e3b2476782791985034648f800f0afe00940f2926505aa079c862814b12e606c40fb80e480db247c007857f004a079493282d503ce43140a58973036207dc034800701ca081a012c00f123e15fc068891f02e2003c036811505aa48dc003809d20c6003c034811502ea05a40b085c302fe0c742fb85f1020e053c25d8487004a00ec0ed8296804b00940d8c6d9000e1a9c064810d066e092a012cad1013200945564169a4ca05a491b4175931e05d40f44115813a003c06480070a8a176406784890cb206c400040cf8012045411f406d81a2247c0b8806d060e07fc0078069013a05fc2fb80450512003c2fb80c915de00fc003806908220c440b081e9019e4f140a7811503850c4600387870de2514400087c9066a1e049aa8310860f01a448f80d102e202740bf93ed04b50bce064873084b731cc6f3821d853a37ca0b7ccc51d760a7474f406d801e151400785c3019201b49328a3a80db247c0b8809d00d203440bf804504fa07640b7806d001e170c0648a3a80db1ef4394806c82e3247c0688171029a027c33a8087000e389c13b831520c6122412d8601237105c648f80d1001e15fc0b8867500d2087400742df8c12180458b8188843b05fc2a2804482e3003c2a280c9042a247c06881712106032410a891f001e03442bf8007043a176408d9237047d087648f80d101920854007857f20c6001c2f8811b043a08fa125ce9d19860ae4764423f829e092cacd421d81a2003c2fa891f0afe19d403480c9000e0b5417b8c7515a22ab44ca8a17112228ba0b8c00f0afe01a4064800703d2568408d8655029e087406792650e61041e032810f0a2e05c400a816f020d05fe233874102fd086e6d495a3005632620d6c1ad1d1a0a9464f41ad85720bca068c041123d01a6068823f123e01a458181ad252a03247aa8a71000e086c577423fa9fa06b210dc91114c506b6a7b81a0828b1bc40008c5f03f904662ed80452a960c949d240d1801e03242ed83131439022613994670746)) (q (ReplayFast.packedGroup 6 0xc2409486ed0daa181c1a284530679040607f813726ad0126039823704922c3448f807f0492003c03986f1009208dc0de8b0d239e46f401a800b024204b462d8d83050e130c25c84bf095e36346c488bd1b26366c0808d9682430924007807300920bac11b81bd025a473c8de8035001617dc2f8844b189e023c257812b0482516c290404980e608dc12481bd025a2c34007891f239e46f401a800b0de201242fb85f100fe04840a0c6e118b104860e0944d095e1b7203fc18f031a26d2024c073001e1bc409682fd086208dc58691cf237a170c918807f2922151c02441178de235c412f823c80ff0f0c218800b025a10240f7940b0d5209ac19486e1167101ce2bc800e8017003c096800b00fe247a005c0750af2002a024c44f2051002e0d0807500e607148de91cf006a170c087812d081209240f7842f0af22c3400584510be204541848173104204a435f8f4f068a001419e82bd1c3e16bc02482eb0995045601a818109f23fcc0ac815706ea2f7c1b885af1eba0b043428452801707140b083b107561b640418ff3001606346bb400b9312265c1fe86cd001504462eb91bd239e00d42e181ef0b5e0124166410f83a604b40878183001d043e0e991dc816302e40588f50821b04442bc811681e73e6423f92b881cb04dc97540d5803e2322067d07d03d1033633a801d1e65032e019807a81931bc40f080008167230c43880cd112d021e032804480d319d400e8e4080af15fcaa5404f86120eac202951d029101260f78405085e0c2429c82c101664db201fc00f002e09240cf402b807e021a00fc2bb16050076064806900920a4431486270c4a19ac12c829304fa007c6518ea31ca238e400e91750f221e6c7d3898b1d4a00ac747850f0a1a15d40868ea080571804302907720e6032a00fc6250c52189c00f80e501aa033c63f8caf005645d402b804e819f03cc007404f8f221e6c7d384b120ee032c665834f0ab24d8a00fc6250c52189c287850d019e007c709850f0c4a18a4300810f009e371a087cd231ebe0452027c04f021e36d2067cc41019e322a08ac10f021a371a087c79d1ec245d470b410d8c86013c8528d04819319ac0348049052218a431386230c4a183c12c8e831c6239a473f802b052609f464a8e4d053a39bc287850d1a4a09b47404069809201a46fe4053802e03da024c049001e0a4403485f71b99012603486290c4a012400785f70219012613e8293001e19ac14880690c52189c31186250c1e0964556821f0e620bac19582130cee17dc6d4821b0092089481a8791000203243cd805313163152086cda9063637e2082c0811bb903267248e590df6396a024c62900d20a4431386250cd60964024879d1ec20a4c0864049852201a4313866b04b20a4c0428049020902160648c84809302146528eab0092262c321824305ea42941a7810f1b29021602b87f120ee02141a782f526c615bc62a829d1b21043e2b79362821b36a410d80d122ea04167318e6b053a323a079c21d12b1035606a8cc881cb395414e8c8a81ab3a8c14e8ebe819f32546638cc9194631fc027802b16b5032e02b80f2810f021c74940c99c9e0a7472940c18ace162204ecd130b0d02268c28586810f3aa414e8cb28103319c14e8de880d319ac034807996060aec038c017119101b663182a51bb501a6313800f0c4614ac132403f807e0a0c1528c9c807f3a2c15c8ca8804b17dc18a4017802e00fc5864017801e151404e8017004a0714064800700da0ab40388081042a2bbc1e28a2b0f0e0c2421a800f0af209cc012807900d2001c4e88a631696107c3e687cb0f4e1de413780870476061c1bf86df01110206038800f002e01b4156857901920c742df85d7004a0714034800705da0eb4148828f15de13fc3c3843f0f8e1eb411484c9158203540dc878f029e043407e808123060dbc3558a6320222a2a040cb1903da09e45b481c7170901c6007801700da15e4067867505a628aa036c00f0af20c7400b833f001e15e401281c5019202b404a806d1a5a258c147811480db00940e280c9078e34b200bc09d001e15e401281c50192001c040806d16061a9c3868071002e0a3c07290f1078a032c10a409f8666027c63182b518d1005e00b800f0af2001c03692cb00e2414c19980450ad6003c2bc809f18d20ad464f86f9194101c6007800700da1a9c2e0922080db020400b807100da030400785d70b860bcc2fc40c1801e15e418e81ef004a0714064929f24ca105ca1d955302f6202c0b08bf70782258c556929302ae3f3c022856b06fe10641998aef07e2110404fc279013d01b60388b03002e0204036800f01820a44022856d0ad617043838579004a071406481050782087c36894130da609fc0d481411a2647c2082c1c5075a02b404a811481831c3401281c501920f141e38199042901b6581801704fe02f4003806d088a1f243c0883b0f0a251c7c8898080e32c0c00b814704fd005e581800f0af21194980810f23121d0418b89730c02183c2338017233a389c7be8025000e04840828da9028601e403881c7044a1e447b0880f029a0d5c68080c11d81053619880c119aa15b467f40c1855e251c06081630e75050e7138c66820b003c2bc8025020a09e414f81430ada30d426c8130828730e426c8ca8820b003c2bc8025020a083a090c00f0af2) (ReplayFast.packedGroup 6 0x44409e85af1f96181423241cf807a05647859568826304c40d88c6b058637fa0d9c10f0242489a098cbab0366073c09881ad824206b4264810f230607020e7cc1d06a62ff2098cde1026218d20e3cf01256504c609881b3090656843a081b91efa357c0e38d9c8387189c2328627217a02d20d9c1b3026332740e1856d039e1d0409881b8839f070c2b08b331756038a0e1cb331756070431a41b384f206cc0e781c30c690786083850500c5070e5d581c2839f073c13c856d03c204846fb41e18e8204c20edc1210c69073e13c8bab0372048460a81cf03a3158407141cf975606e40e1c121182a070605a80e3007211ac3028601176e155a0dcc91f008218d20d9c2791d26068c74f414b822204f481b85051f96018a080c4b91c4d008e23780ab04b20a4c13d8287051e35046ac8d431a8e04043249049006644a46b095c91a52187c18d90a50f3a3d848ba822100460a9c6688175299d046e14d829f1a9e41248358d5b0dfe3512080c101053e0ad46a641019aaa0a0c6a840f98236311a072c0e5195a09e475740d185520a7c62340859d7a03947694081a31218a4022406f9d7209e46574063851a16ba02ac06f00c609e402a4007802e001c0d1868901aa0204ad090350aea03e439e40818346001c06a8085010233bc04e80aa810302049808ddc810b077498083331bba40d40404065a266120c0324007a602001c0d1808503720c52042c007034602149658314810b001c0d1814b057e0a9c12c8085000e068c04ec293062902160d180d5000e04fc87380450c463ccc03480490ca21a8417a851f0c6e314404287150b4a03442bb809d161a1e443cd86e50485027610d94d11b51001e003810109061cf432780d503461a2498085871bea068c0d9833303ce54b2003c13f022a068c18e80070d4e1c6400b809c81f306cc3ba8df4813b1a9c07c81c103de10f49b6809d2249070606a80f719c62c0c7ad88c881f3035402481c0800f01240d1800701aa03e40e0c04106fa070207cc91f000e03540e182a70092068c34487310e2a2e3407c81cf06fa36a48cc8332839f068c0d98df51ade184c07c8b0d20c60df40c78dbd046a319a07cc56b0da21b0c275406580ca03e20e1c01705e2070c1be80410155070e06a8049034607069808332837740c47d041b9820201220d8c64f009102c613192d6806f189c01b400f8162003a086c10d001d06b6132800e835335fc00741198232003a012c025001d015e02b800e834f0814007419f860a003a0cec6a3001d066e10c800e82bf057c0074199834e003a0cad201001d040e081800e805300a400740e381c6003a09dc13b001d056e0ad800e832309d40074037806e003a0c6c2f9001d042e085800e8317210c00741878d22003a0c2c959001d060e240800e83032864007417f8b4e003a0bec36f001d05d6276800e82e7473c007417187da003a0b4d333001d058e92b800e82c348fc0074157a37a003a0a7d241001d0536862800e828f406400741438f1e003a0a0c5d7001d04fe2f8800e827b17bc00741378bb6003a099c547001d04b62a0800e824314f400741178bf2003a08ac5f5001d04462f9800e821f16fc0074101800e2c5a074c00f0b7e49bc09f84ec81cb0a7c1548cb681af003c29e85d90dba0b741b740b5a62a003a03fd1fb001d016e814800e809319d400e866c803f002c0968249001e46f48e780bd02c208dc48f804900b62c3403f818d0202073c129877b01561d94627813d02aa2544074801e80b701240078237001604b4124805b01ca02ac33a804f025a02ac48f91cf237a00d42e1800b1636313c0c580b51dce035c00f8c67021e14143a082fa821f175c5608015233a121417d40b5825a02ac0058b1b239e46f401a85c303de043c07a80b502222b42087c0ab0cea31a458d85d701d2043c6338561056a424c631410f9636138c8c140e9815619d463482fb18ca13bc14f8c6681cb003c8de80bd0016094c03f80ff01c901fe12489d080b7003c02491cf237a002c096824917224c4c02d825327f6274202dc12d0092003c8e79313237a08dc00584091636170c0f7856d20b20bec2738662809f0b2c6344049801e15e4090800f237a012415e82f1046e247c8e780350016043c096824903de2c3402d804f0db206045f280c702ae315c59b82c1085e01fa027c04f001e08dc02482f1237a0af402d8b0d123e170c005824901d201fc37881410bb24062027c00f046e012417891bd057a016c15b82e71dce247c8e780350b86002c0968409049207bc225844f0bee17c408b804f0229045e0968b0d00fe1bc49e48141289a130c09981171acd013e410804f17de22146c1820a80b73b9c8e791bd006a09242fd815500b606f47f989510562013c0c880e88243003c11b91bd00920af417380bd239e002c0878409049204842bc8b0d020229d44108309075604ae094938a8243003c11b891f237a012417891cf001615e401a8b0d031a04dc0968be48093003c11b891f237a02f48e7800b021e04b40398b0d009204840c6810104a604ac5f28035026f3fcc627412b88120924410830907560652090c1ef04921024096810f0016003c8de91cf0b8608dc0398049024204ac1d5844f0db22f940638cc8825710bc92d85f1022a20841848194824310bc175878b076205f42f881151042))) (q (q (ReplayFast.packedGroup 6 0x3dd408c40098082028c01d8017019e02bc004806d03ba5364023829302320c52023c06d0cea4fd418a837d0caa080a004c0af019e028c03b8b2b03d60024067807703ba00ec051804120c61434287824d008e29d203bc0d30012028c02080af0556418c9f580cf002e00ec03b82fd05a24b9411e4077814602bc06982ab0a1a033c13380410a1e418c004801701660bc412980f716ae052c03b807d0191034e05780cf01460346024864f04b502be05180af04c242140c640af8146034405781f129b20d7409080d2815f028c06892bf02c2002406781c301b21b6400b813f1a2e4624059812f07ae101c0ac81e9029602bc0c880d2825f028c06892bf02c2002406781c301b21b6400b813f1a2e462401d804108a2320c1ef815903d244440a580ae81b3101406c40af98e602bcadb829905d204bc7e3413f81a204e6090810081a3028c06781c504ce04e2067c009014601040d1813f063a053c0b18145019e077408240cf8082028c004813f063a053c0b181450076033c0688fb6819f01040518009034604fc18e814f02c605140678134828b4624042908520c6185c04882972b9605120b1c14f027e068c00b803b0146010403681dd29b2058c1be84c90286195498441638146068c0d4814f8082005c58681a30012028c0e280d5027201b40ee813d0ab6033418a413d8346373489e90411a1237d2036c06d0362027a09cc261020206e409a40998dc220c2004c0170076028c02083bd0766079c33a800905fa02640b082bf028902661dc86d9089e026470b40098cea4b6c128824f0c02002423582aa817f041c04840b38082005c00c403b808200ec1778018807710c401d81d305ce4954133814e80c704f42708062808704d496482aa807700ec0908042815f380c6f782a918e5010e01d8267002e043c05980a300820bac173844f01ae010c0cc826920a602bc1be80bf091102ce16480a304a619d2057c10f0862010420283b924aa0b9c1759459027e1324185403b85de0b9c05180d50d4e03dc01d8df719c604e4460403b81ee1a9c0208b0d014607140d18f5502ee00ec01581fb02c602cc676403b8862068c92a81e705d62cac70e82eb0862495435380a31c1e2c8c05782a104e600ea0e1c3d3285507064c086cd12b902d618f81ef061a056405a807f0f3208047c094ac827704ec01793132b9244ca059c0b303823d6c061897a838302cc7ad8a5e82c716f42e986e1085a2fccad691e3109621443c0878d042e083209ac0e702c504160c6817502fa039c6fa81351ead01b603681048353063418a41a580822c340ee855a831b01a40be416f84ce0402073c1c3054a09e46f54091821e070427992090122003400480e682c737a409a8df4810b0b84042414d863a05340a0863503822cec13c8c24829b0ae415a8cc08283328c13c8e9a823337f470382b504f2379c30b8c7281f34b040ac40e98992041c260817c81cb03a49fe814281c3005c14980aa81a70a3428481e481a33ffc0be40b5807200f40a64083ab9205d203bc9090f15019e0b780671cd609e4736406785520a94738405781f202d46aa82a51ab1010e02b81ff0086005c87481df00ee2c3464382e100ce4624812888701060602033c46502521b840334077863a010c0d281ff233e4674083807680af010c00b81ff010a161c068811500ae058c0be80e1082a0c0a02bc1ff010a05f402b40778072139c23592b90c0a4ef202bc58703be07fc04290e923121fdc02b807681a307fc042818d020e147a05ac0f901a209e46a94085a32240dc31a91c502d23f2c08789fc81070cb461f4077a04a020c1518def055231ba033c0e51d8a32fc1528eb6808707fc87480670ada01bc06981ff010a019c2b6804101a6005c0ff90e92066010c227935c808700f40a09189016a010c0c5807711910246272930080ef1b6401f8077204a020c58a809111c101de07c807500ee23a205ac1f1007a4624aa583492426118c05a804380860c0205ac18b086610149f7406781a607fc03395310109019e06981ff00ce021623392090169019e0ff81df010a019c00b90e9001213248c4863508ca18049b1825518ea07f407280d51d8902160ff90e90212043c31a846708ca1fdc0049531131e181430081df02321bcc12a88ab0109019e06981ff00ce54c430c406783fe0c740ef827721d246245928c7500ce095430486011f9611ac2d78137131d034e00b81ff21d246248cf8039212a467433984e708d618143008fcb2b420c740698205212604dc09f9363037a06a40ef81d90692021444c8c74810b020c0fe8084840b43a48c481f107ca0f5c95c81bd00f62fac03381df18ea0812069d189008241641f283d725824ae403d834b00ce0f0c069820581062eca0ffc0171faa011481b8fcb0ada418c2ba92b5063a038c0ff4203a1fe016a0ffc0d50665073e0d18c72838731a414f8c6480df073c03781c3054a33020e7cec71d620aa465c41c3853e01ba0b7cc8f191a0a7c648406d80da0a0c15c8c6482631b6404c8c4a805705bc0e78131038600aa0f6c6730169073e0b78131039e32a4659829f1975073e0e78279054a3aca0e7cec105523aa20b7c13118d605bc0d18ed105523aea0acc111027a1d0401e84ef09be20740318605039e0564020855682df07b409881a302dd07b6090826083cb) (ReplayFast.packedGroup 6 0x484008810f022e1cc43b3929f2b9200ca03ec7311e461a7c0f681b28043041c09084c90012043c38381d3158201f4a2780210a4101f60398002804f041c00b80a30992043c56080112192009c07191830aa205f4357807d08c603b419780328147041c264810f158204840f78b41024e49ca050c1a30089027e38393d2813b0eb4123409782420412048c10905bd023e0849210804b00940f5408b80122082044c1112309021e1468102810b02cc0bd408381664cda010c011004101f6090914080df0484876406b88720472014c1970051019e00b805f27f901760638c6e80ab2c4c3c1897e807f515c586403b824201cc082403380e605f409080450c9604840248044805f0c2409b84371dea00fc0f880fb08ee02e42d790d91f961814a91402380721c5a00ac09b011e005200cc07300f9001e1fa80668007001c0198055038a4d3c0e280190066005c0018055004600bc0b581ea8047008c6bd4019802e01546bd8019000e071405582950045001e02a8007123d006602a801901c100ce02a8007123e005c02a80031af60c8c190805f205642c4011cdd9039234f2001c01700aa00ec02a80ab051e015401980a500ba16ac03780851af6020c001855909523c0c03580870046398496b8e7c810f01546bd829f023639dc0588e5c80d739bc75f86ff1d71000e04180550066029402e95c90b56021c03780851af6000c8248b0d123e1d2c0c7806b1aae0a7c011406b839239bc741806b1c99020e3a080550066020a043c0551ec600cc04380838b56020a043c03b00a9021612c8011015501be02a80330242119a02ac01100aa01bc04280d11c0d021602a811100220c743308085023e2cec044408585860612037c0f9123e01660b68d7a80ab0164330806f18e60044330831d058609e474c8c1b010a004402a408583a2161a02cc059198202147be83271945021602c8cc1031a043c008808480b337f402c80870572379a043cf7d031a00447be810f010b030408b4059857200440a0805900ab247c3a0805480b300442c38c2500de0c740e84035806a5674078402d80b2021a006c00d005a066a03ec011027601f4124831d03de0c7c03280110276068c3988767008a0206034804a80cb15b4032407d82fe02d418e831f03de46140258069023d01de01980e480d7071c83b406788062bd2028c017015501360088586803b0964035801d2112128c008831d00d6007402684c9021e0964028858723122f248c1405180be019a00ec06b0242043c12c8f9b003a017c01684af00a1007603b804d04b2007462f407784b206cc035864f0c464582035c25902fa004403b81b302a201aa03bc01102ea099c026825900fa0ea403b801701ae2f1468c8c7480ef09641d4801704b205d4008807d04ce013403b800518ea035c68c40778242043c876825902ea004403e804d00ee571463a407784ce01dc090810f21da00e40408175033e096468c408184b205d4008807d04ce0134090810f08be02042c38c7511ee346203ec121021e0d44ab390ec80ef0484087817517821a2487681f303ea06cc01c801500b2013412c8b19020a2e3c22f8e1e80d705d4090810f1f360d44022404d84b20132033c4a70066014600880a8809b013496d806b0242041c36790b305b236b2026c175199e05f2023c07300cd00862b681bc803b06cc1628142803307540034011802201340518041003a00640d1806d010a04d200cc0190212016c090801d0022006408480a3009a0374155807d0295007600c8109014619d4024801d036218240108189008e4afc0284047808e008605181b1034600840c68f7c8043028c010401980121cc400c4021809a01b200cc0a3003201340e2802100a30134051825a803300440ef804d0146010481a9063238a56842ba814b04ce542439e814d17f50046051801100d206c40be8f7d009a01b40d1825a8023028c0268051003201dc03e804102220784008800104ae028c020801900a20444026807700fa0784008850d0a1e418c0048f2906f60ed410a407d96322e9c1618b9a80ef028c02081da803301440d1804d01460064639405180a2028c18e804d008204d404f8635020e02445d1827916310146051831d009a01046fa801701aa2e9c09a80bf013d01360ee8006802315c400886be8043099c63982610372006670382a91be5001e00b804d007604540518041000e008400c81010066185cab38175030206649ca805905ca3fc2010c1a301460104034913d019a03a406a81a48033028c01d80250146010400b803b00be448400c8097004203540284021809a04540d181691f36008480540518076079c05180410279006602f80a30082005c01d81e7014e00b40a180d50279001e7e09133026e1c841e8803b0012001c02080a3003201dc02887310196050a03bc00700760086051810f001204840b38730800f04dc3909331226600ec004804d02ca01dc051800700420a1c10a4077826e4cc400482fe8077011c0968047024201dc01d810103d500ee020803b008e01dc831837d00be4104890850f079e12ac3008609008e078c0f381111e760b7c20a8195260e1b6a03bcb2b008f005c13380468077002401d8214808f028c06a8dfc8077010458680a1007641040e6403b814200ec595813903d500ee050803b02de027201dc08b0142)) (q (ReplayFast.packedGroup 6 0x2b40078013000d000e00780070006004e0058c728007000c009800707560714a4c81d729b20052009c003009a004c0e28007080a50bc00180172932400401682e702a60052016c003038a03640038405285e5264800802d006a05c200bc02f000e1014a178003038a52648008031002e00cc01680358122005485b808a8067000c009804c80630bc4003402f800e1014a178003009a07140b882f12932005c8008013005b002400780f1040e1a9c66b8c3d039633e2014c675009d000e003840500520ceca17807322fe003c0e280031c1a15b4195811e805301cc0038405038a00a4a17802d019a01243288af91c1a000a016ce330ade000a014c00700e601d400783b70cea330400cc2731455003e004800f13a1005631c80090131003e007800702b6092402a400f800e0d740e28019001e0144072835100f9003e00c81c5006a0064007810f000e10cca0894d902b609240f881c5018201cc25784b9170e4f640ae80e3028605f40d983d9000a02f434488352a0a2abc5da8b3d0381003e00394d906ba06ac01480150972003a014c1c500690066003835d0492059400c802d0052001c1ae81c501fe00c4a6c80dd02b60bac1db80bb0292222c7d695311ffe15b4025402d8032001c1248433282253640e2809b01f600b420283b7050e4f143418073037d00b600c800706ba09240b2802985e2001c0ad82490d4e00a200cc00706ba10cca0894d9038a014406a80e501920062014cb230126339a00cc00729b20714556814900e654c2003c00913a2001c00c897e804f1034002822f0119009618494931295006600c831f015100660128411004e006c0c180190341009e003897e804b00244e880250e0e04240e28027082e060c03f8f39253e021404193a1016244cc070851700522c34378839307821cac0778dca804f00bc0164025800e009c00d802512da00be0e280ad074a4cd4586929507820254696402d800e25b2012c025005a4a54026402d804a071401a8027005a07c4383810900ca00ea012c02704ce07140398b0d005a1b2c0d780250612027c3658073026610443838109005e1184a4e83e30e2a13f2016c007066a18e2012c07303e210443838109086e1b2c04f802520e2132407982230d3e02da013c027005a0424019402da66a2c32013c10d001226fa00ec1b10101006e00489d0801b0034639400780362bbc1d280071626298c2de80d0800f006c0038aad0f062c4a003c3a50036001c0138a2b088a1f243c080c5003a2c0a013c3a50036001c58985bd02462b4420d80a328f1006e577801b074a04246108421161a033c581807300f5006e0048aef07ea0e940138aad13a2298c068858d0b76308400d880516062c3436f8ad1036a1fb400e83ad1455009e53180bf03f1009604e92fc8027043c022400d8346319a004c013001a247c0598041161a00244aa80b9283900260048041161a02cc4b795ad273e2fd44298ad1155a1f44403939b12810036009897f003e00fc03a81c5004e003405780a501fe000c02f873102ea105c0af8025034601a2013cc730e621d9c05540238cfa1a92009c01303ee029c021804d063a132408788f102420044013806d012e12148c1807716322e8c01180c2804f043c07c806f2ace050a010c021063a0484087802702d2019c0348ff90059009e013810080430c742648121021e074c001804d004241642b681b701a5010e0fb8053008602d4581404380f233b40d18ce28027010c0098009011d00fe039803e8027004c02d40438026016c03c80430012247c03a807105e20b9c33a8c6904e62c0c4f78a31017203da044c07500f2319a038c00901ad010e02d80e9014e016c004891f00ea074c0218c730012082403880028087058406f870701b6022402140df8012247c03a8b1905e2202206dc2f10ce9010e004804301af0bc4028405b80b62bba053c011011f01cc01f891e80b7004420f891f074a033c581401384ce016c009407782ea048403680c709ee01dc0d6407d88c2050a009c01d021e1cc434f84151e4606cc037863101da01f40398b0d28ae507407e80b902ea05a4053847f20ba036c04789ed002623d203dc69f00de03b40d9841500f5016e0c3801d033a0bc451840458266016a016c4c9021e01cc0088143005a03e4022918300ef2c6403a891e805b050c264810f11e207bc075802d24e501a60d880690a45019e00884c9036601bc0ba92730072037c95c403580ce035c01a406782ea049403b80fe806b019c0a14017802e00d2038c0170375002e0058070803f007c0384101802e069a07fc0172b9103e600b832e81ef1d8c03840f5802e05da03ac07500e1024e00b8092811b041c04640f3820e08aa078c17900e103a6083818a81cb005ca2640e1820e115a06ec0172625036600b84a081af005c2d540d5802e2f4a069c017174103465a88070819f1a5403840cb802e5492064c01729cd031e61f8070818b4c3403840c3a5c201c2060c107028d029600b80a4817f030c03840b981fe01c205ac0c500e102c600b80f4815f01c400b8237001a3e82055c1cf00d900ce039831d03de1324090918324e600cc0b9815716c600ea054c01902160132053c1070242132408790a10a4203cc3574019802e0062051c193048a436c3e486c50d1202f43c08b4926c100ce0838017009a) (q (ReplayFast.packedGroup 4 0x31a2004c009001e002c006807300ea0c740368b19007200dc67a8089035a04d2006c0050029002e096852b001e01d400640098012002c0028003001e001c1738013089e068c00a80c71a4e01cc065818100f1004e0058003001e0162004c009000a001c0018173002603a407a801500e60082009c0090346001c0018173001e099c09680f100ea30d2005c009000a07140de807300ea003c003800b05e200a2005c005038a06f403980750aca003c003800b021205840b880e90c562c6404380630045002e0038005038a06f4039800302e6003c01080090d4e081c0154005800a006c003815b000605cc02a8aac800b001c00d929529b20d740ad81f10006071420283ab02920c24113853900d6009c16d93848007000c03a800f063a02ac0068b1920fa00f49048741035a039a001c073000e000c0e98017001600140038003002e002c00a808b02520c241d58013080a074c0e294991e9e40041a28bef258a09c4a778526800b10141f3800500e600541d5812b0115004e00f80068017001c009800b0012001c00b800303a6003c36c805c802f001c0e28249015a001c00181d329b207140aa835d00c2005c0df83ab161a101412480252a120d5200bc073000e53641248003001e071449c804d003a15b40504013838a02b2001c1c50006) (ReplayFast.packedGroup 2 0x10022247a000c00100e62c3400281128003013403a8007001253640ad8003001e15b40008c4d0262068c00680568003001c00494d90ada15bc219800302e6003c04a800d0002002c37e801924720edc0d18046801b001c004815b000619d402483b72a1251f2005c075001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31048 : (runProg 6 (evenMask 217) (s31048,get4 s31048 0) p31048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4657 u42 42) u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R Z4658 u42 42) u56 56) u106 106) u120 120)
  have u33 := (R (R (R (R Z4659 u42 42) u56 56) u106 106) u120 120)
  have u97 := (R (R (R (R Z4660 u42 42) u56 56) u106 106) u120 120)
  have good : Claims4 f s31048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z5350,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),Z6564,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z4782,Z165,Z165⟩,⟨Z1024,(R (R Z5552 u42 42) u106 106),Z1024,Z1024⟩,⟨Z1799,Z6807,Z1799,Z1799⟩,⟨(R u113 Z2719 113),(R Z7729 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z4989,Z314,Z314⟩,⟨(R (R u88 Z1252 88) u120 120),(R (R Z5796 u42 42) u106 106),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z1975,Z7010,Z1975,Z1975⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z509 u106 106),(R (R Z5176 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1413,Z6260,Z1413,Z1413⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z7311,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u17 17),Z5380,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6664,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2532 49),Z7495,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z4824,Z187,Z187⟩,⟨(R u93 Z1082 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6846,Z1845,Z1845⟩,⟨(R Z2781 u120 120),(R Z7765 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z5040 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,Z5978,Z1328,Z1328⟩,⟨(R u103 Z2025 103),Z7092,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3208⟩,⟨⟨Z544,(R (R Z5218 u56 56) u120 120),Z544,Z544⟩,⟨Z1430,(R (R Z6316 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R Z959 u17 17),(R (R Z5439 u56 56) u120 120),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6747 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z7553,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z256,(R (R Z4872 u56 56) u120 120),Z256,Z256⟩,⟨(R u88 Z1135 88),Z5661,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,(R Z6873 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2939 113),Z7803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5084 u56 56) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1353,(R (R Z6044 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u103 Z2061 103),Z7209,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3320⟩,⟨⟨Z563,Z5266,Z563,Z563⟩,⟨(R Z1462 u124 124),Z6350,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4747 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R (R Z5488 u42 42) u106 106),Z997,Z997⟩,⟨Z1751,(R (R Z6782 u16 16) u80 80),Z1751,Z1751⟩,⟨Z2628,(R Z7622 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z286,Z4939,Z286,Z286⟩,⟨Z1193,(R (R Z5718 u42 42) u106 106),Z1193,Z1193⟩,⟨Z1953,(R (R Z6937 u16 16) u80 80),Z1953,Z1953⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z459,Z5125,Z459,Z459⟩,⟨Z1392,Z6180,Z1392,Z1392⟩,⟨(R u108 Z2217 108),Z7280,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3385⟩,⟨⟨Z605,Z5321,Z605,Z605⟩,⟨(R u93 Z1492 93),(R Z6448 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z5357,Z724,Z724⟩,⟨(R u93 Z1529 93),Z6584,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,(R (R Z4795 u56 56) u120 120),Z173,Z173⟩,⟨(R u88 Z1028 88),(R (R Z5567 u42 42) u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1815 u97 97),Z6815,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2734,Z7735,Z2734,Z2734⟩⟩,⟨⟨(R Z326 u39 39),Z5000,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1281 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2007 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z515,Z5195,Z515,Z515⟩,⟨Z1418,Z6284,Z1418,Z1418⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z7319 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,(R (R Z5398 u42 42) u106 106),Z920,Z920⟩,⟨(R u29 Z1567 29),Z6676,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z7513,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,(R (R Z4834 u56 56) u120 120),Z191,Z191⟩,⟨Z1102,(R (R Z5618 u42 42) u106 106),Z1102,Z1102⟩,⟨(R u108 Z1849 108),Z6851,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2786 u120 120),Z7771,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z5058,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1336,Z5992,Z1336,Z1336⟩,⟨(R u103 Z2029 103),Z7182,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z548,Z5236,Z548,Z548⟩,⟨Z1434,(R (R Z6328 u16 16) u80 80),Z1434,Z1434⟩,⟨(R u109 Z2324 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R (R Z5447 u42 42) u106 106),Z970,Z970⟩,⟨(R u88 Z1637 88),Z6758,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2591 49),Z7580,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,(R (R (R (R Z4885 u42 42) u56 56) u106 106) u120 120),Z264,Z264⟩,⟨Z1148,Z5674,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6882 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2950 60),Z7809,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z392,(R (R Z5098 u56 56) u120 120),Z392,Z392⟩,⟨Z1357,Z6068,Z1357,Z1357⟩,⟨Z2069,Z7245,Z2069,Z2069⟩,Z3328⟩,⟨⟨Z568,Z5279,Z568,Z568⟩,⟨(R u29 Z1468 29),Z6378,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R (R Z5504 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1761 u97 97),(R (R Z6787 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2664,(R Z7696 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z290,(R (R Z4945 u42 42) u106 106),Z290,Z290⟩,⟨(R u88 Z1230 88),Z5723,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1960,(R (R Z6943 u16 16) u80 80),Z1960,Z1960⟩,Z3041⟩,⟨⟨Z476,Z5132,Z476,Z476⟩,⟨Z1396,Z6210,Z1396,Z1396⟩,⟨(R u108 Z2222 108),(R (R Z7296 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3399⟩,⟨⟨(R Z612 u80 80),Z5330,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z6510,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7453 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z5363,Z767,Z767⟩,⟨(R u93 Z1533 93),(R Z6600 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z178,Z4803,Z178,Z178⟩,⟨(R u88 Z1033 88),(R (R Z5582 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1822,Z6833,Z1822,Z1822⟩,⟨(R Z2757 u56 56),Z7742,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z331,(R (R Z5008 u56 56) u120 120),Z331,Z331⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5843 u42 42) u56 56) u106 106) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2012 103),(R (R Z7076 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z531,(R (R Z5201 u42 42) u106 106),Z531,Z531⟩,⟨(R u60 Z1422 60),(R (R Z6296 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2303 45),Z7354,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u81 81),(R (R Z5413 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1581 93),(R Z6708 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R Z7521 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4842 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),(R (R Z5639 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z6857,Z1854,Z1854⟩,⟨(R u103 Z2832 103),(R Z7775 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,(R (R Z5066 u42 42) u106 106),Z357,Z357⟩,⟨Z1343,Z6008,Z1343,Z1343⟩,⟨Z2045,(R (R Z7193 u16 16) u80 80),Z2045,Z2045⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z555,Z5247,Z555,Z555⟩,⟨Z1444,(R (R Z6336 u16 16) u80 80),Z1444,Z1444⟩,⟨Z2329,(R (R Z7408 u16 16) u80 80),Z2329,Z2329⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u81 81),Z5455,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1655 u80 80),Z6766,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7596 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z275,Z4909,Z275,Z275⟩,⟨(R u88 Z1175 88),(R (R (R (R Z5689 u42 42) u56 56) u106 106) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6911,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2979,(R Z7836 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z406,Z5106,Z406,Z406⟩,⟨Z1368,Z6092,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z7251,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3339⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R (R Z5294 u42 42) u56 56) u106 106) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z6408,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7439 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3619⟩⟩,⟨⟨⟨Z150,Z4766,Z150,Z150⟩,⟨(R u88 Z1016 88),Z5521,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6791 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2677 u120 120),Z7706,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z294,(R (R Z4962 u56 56) u120 120),Z294,Z294⟩,⟨(R u88 Z1238 88),(R (R Z5736 u42 42) u106 106),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1966,Z6949,Z1966,Z1966⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z488,Z5146,Z488,Z488⟩,⟨Z1404,Z6228,Z1404,Z1404⟩,⟨Z2229,(R (R Z7301 u16 16) u80 80),Z2229,Z2229⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5338,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z6528,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2467 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z5373,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z6624,Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z4815,Z182,Z182⟩,⟨(R u29 Z1044 29),Z5596,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z6840,Z1830,Z1830⟩,⟨Z2770,(R Z7747 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z5022 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1321,(R (R Z5970 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u103 Z2019 103),Z7084,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3199⟩,⟨⟨Z539,Z5209,Z539,Z539⟩,⟨(R u60 Z1426 60),(R (R Z6308 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z7372,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z934 u81 81),Z5432,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1593 93),Z6722,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R Z7530 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4852 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),Z5654,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1859 108),(R Z6862 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2921 113),(R Z7786 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5074,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1348,Z6024,Z1348,Z1348⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7198 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z559,Z5256,Z559,Z559⟩,⟨Z1451,(R (R Z6342 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5462,Z989,Z989⟩,⟨(R Z1735 u33 33),Z6777,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2615 113),Z7609,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R (R Z4917 u56 56) u120 120),Z282,Z282⟩,⟨(R u88 Z1180 88),(R (R Z5703 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1940,(R (R Z6932 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7847 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z5117,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨Z2189,Z7266,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u108 Z595 108),Z5314,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1488 93),Z6428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z4773,Z161,Z161⟩,⟨(R u88 Z1020 88),Z5533,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6800,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),Z7718,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4979,Z298,Z298⟩,⟨(R u88 Z1248 88),(R (R Z5757 u56 56) u120 120),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1971,Z6987,Z1971,Z1971⟩,(R u60 Z3054 60)⟩,⟨⟨Z499,(R (R Z5161 u56 56) u120 120),Z499,Z499⟩,⟨Z1409,Z6244,Z1409,Z1409⟩,⟨(R u108 Z2273 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3434⟩,⟨⟨(R Z692 u16 16),Z5343,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z6540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),(R (R Z7465 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z720 u80 80),Z5352,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R Z6568 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z4787,Z166,Z166⟩,⟨Z1025,Z5554,Z1025,Z1025⟩,⟨(R u103 Z1808 103),Z6809,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R Z7731 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,Z4991,Z317,Z317⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R (R (R Z5798 u42 42) u56 56) u106 106) u120 120),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1976,(R (R Z7053 u16 16) u80 80),Z1976,Z1976⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z510 u106 106),(R (R Z5179 u56 56) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,Z6262,Z1414,Z1414⟩,⟨(R u108 (R Z2290 u106 106) 108),Z7314,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u17 17),(R (R Z5383 u42 42) u106 106),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1564 29),Z6668,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z7498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z4828,Z188,Z188⟩,⟨(R u93 Z1083 93),Z5606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),(R Z6847 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2782 u120 120),(R Z7767 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z343,(R (R Z5043 u56 56) u120 120),Z343,Z343⟩,⟨Z1330,Z5980,Z1330,Z1330⟩,⟨(R u103 Z2026 103),(R Z7094 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3209⟩,⟨⟨Z545,(R (R Z5228 u42 42) u106 106),Z545,Z545⟩,⟨(R u60 Z1431 60),(R (R Z6318 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R Z960 u17 17),Z5441,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z7554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z4874,Z261,Z261⟩,⟨(R u88 Z1137 88),Z5663,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1864 108),Z6875,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2942,Z7805,Z2942,Z2942⟩⟩,⟨⟨(R u88 Z385 88),Z5086,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1354,Z6052,Z1354,Z1354⟩,⟨(R u103 Z2063 103),Z7221,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3321⟩,⟨⟨Z564,(R (R Z5270 u42 42) u106 106),Z564,Z564⟩,⟨(R Z1463 u124 124),Z6352,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2359 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R (R (R Z5490 u42 42) u56 56) u106 106) u120 120),Z998,Z998⟩,⟨Z1757,(R (R Z6783 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u60 Z2637 60),Z7689,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z287,Z4940,Z287,Z287⟩,⟨Z1200,Z5719,Z1200,Z1200⟩,⟨Z1954,(R (R Z6938 u16 16) u80 80),Z1954,Z1954⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z460,Z5127,Z460,Z460⟩,⟨Z1393,Z6184,Z1393,Z1393⟩,⟨(R u108 Z2218 108),(R Z7282 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3393⟩,⟨⟨(R u108 Z606 108),(R (R Z5323 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1493 93),Z6496,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z7450 u16 16) u80 80),Z2435,Z2435⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z5358,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),Z6588,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z4799,Z175,Z175⟩,⟨Z1030,(R (R (R (R Z5568 u42 42) u56 56) u106 106) u120 120),Z1030,Z1030⟩,⟨Z1818,(R Z6817 u64 64),Z1818,Z1818⟩,⟨Z2754,Z7736,Z2754,Z2754⟩⟩,⟨⟨Z328,Z5003,Z328,Z328⟩,⟨(R u93 Z1286 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2008 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z518,Z5196,Z518,Z518⟩,⟨Z1419,Z6286,Z1419,Z1419⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z7323,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R (R (R (R Z5399 u42 42) u56 56) u106 106) u120 120),Z922,Z922⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6680,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2553 113),Z7516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z4838,Z192,Z192⟩,⟨Z1105,(R (R Z5621 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1851,Z6853,Z1851,Z1851⟩,⟨Z2787,Z7772,Z2787,Z2787⟩⟩,⟨⟨Z347,Z5061,Z347,Z347⟩,⟨Z1337,Z5996,Z1337,Z1337⟩,⟨Z2030,(R (R Z7188 u16 16) u80 80),Z2030,Z2030⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z550,(R (R Z5240 u42 42) u106 106),Z550,Z550⟩,⟨Z1440,(R (R Z6330 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5448,Z979,Z979⟩,⟨(R u88 Z1641 88),Z6761,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2602 113),Z7582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,(R (R Z4887 u42 42) u106 106),Z265,Z265⟩,⟨Z1167,(R (R Z5676 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z6883 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2953,(R Z7816 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u88 Z395 88),Z5100,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨Z2071,Z7246,Z2071,Z2071⟩,Z3333⟩,⟨⟨Z573,(R (R Z5281 u56 56) u120 120),Z573,Z573⟩,⟨(R u29 Z1473 29),Z6380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5510,Z1005,Z1005⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6788 u16 16) u80 80),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2670,Z7697,Z2670,Z2670⟩⟩,⟨⟨Z291,Z4947,Z291,Z291⟩,⟨(R u88 Z1232 88),(R (R Z5732 u42 42) u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1961,(R (R Z6944 u16 16) u80 80),Z1961,Z1961⟩,Z3045⟩,⟨⟨Z480,Z5139,Z480,Z480⟩,⟨Z1400,Z6212,Z1400,Z1400⟩,⟨(R u108 Z2223 108),(R (R Z7297 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3412⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5331,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z6512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7455 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z5364,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z6608,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,(R (R Z4806 u42 42) u106 106),Z179,Z179⟩,⟨(R u88 Z1034 88),Z5587,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1824,Z6834,Z1824,Z1824⟩,⟨Z2759,Z7743,Z2759,Z2759⟩⟩,⟨⟨Z332,Z5010,Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5848 u42 42) u56 56) u106 106) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2013 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z533,Z5203,Z533,Z533⟩,⟨(R u60 Z1423 60),(R (R Z6298 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2313 109),(R Z7361 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u81 81),Z5420,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1582 93),(R Z6712 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z7522,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4845 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),Z5641,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1855 108),Z6858,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7782,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z360,(R (R Z5069 u56 56) u120 120),Z360,Z360⟩,⟨Z1344,Z6012,Z1344,Z1344⟩,⟨Z2048,(R (R Z7194 u16 16) u80 80),Z2048,Z2048⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z556,Z5249,Z556,Z556⟩,⟨Z1445,(R (R Z6338 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u81 81),(R (R Z5457 u42 42) u106 106),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1712,Z6770,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7597,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z4910,Z276,Z276⟩,⟨(R u88 Z1177 88),(R (R Z5691 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1924,(R (R Z6917 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2990,Z7840,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5108 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z6096,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z7257,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3351⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5296 u42 42) u106 106),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z6412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z4768,Z158,Z158⟩,⟨Z1017,(R (R Z5525 u42 42) u106 106),Z1017,Z1017⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2678 u124 124),Z7709,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z295,Z4967,Z295,Z295⟩,⟨(R u88 Z1239 88),(R (R Z5739 u56 56) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1967,Z6950,Z1967,Z1967⟩,(R Z3049 u124 124)⟩,⟨⟨Z491,(R (R Z5150 u42 42) u106 106),Z491,Z491⟩,⟨Z1406,(R Z6232 u64 64),Z1406,Z1406⟩,⟨Z2230,(R (R Z7302 u16 16) u80 80),Z2230,Z2230⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5340,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6532 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2472 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z5375 u42 42) u106 106),Z776,Z776⟩,⟨(R u29 Z1554 29),(R Z6626 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z7490,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z4817,Z183,Z183⟩,⟨(R u93 Z1070 93),Z5598,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6842,Z1831,Z1831⟩,⟨Z2777,(R Z7758 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z5025 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1322,(R (R Z5972 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z7085,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3205⟩,⟨⟨Z541,Z5210,Z541,Z541⟩,⟨Z1427,(R (R Z6310 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u109 Z2317 109),(R Z7376 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z5433,Z936,Z936⟩,⟨Z1606,Z6725,Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z7533,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,(R (R Z4855 u56 56) u120 120),Z244,Z244⟩,⟨(R u88 Z1132 88),(R (R Z5656 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,Z6869,Z1860,Z1860⟩,⟨(R u113 Z2927 113),(R Z7790 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5076,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1349,(R Z6026 u64 64),Z1349,Z1349⟩,⟨(R u103 Z2057 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3317⟩,⟨⟨Z560,Z5259,Z560,Z560⟩,⟨Z1453,(R (R Z6344 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4740,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R (R Z5469 u56 56) u120 120),Z991,Z991⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6778 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2616 113),Z7610,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z4919,Z283,Z283⟩,⟨(R u88 Z1181 88),(R (R Z5710 u42 42) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,(R (R Z6933 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7852 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z5118,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6152,Z1389,Z1389⟩,⟨Z2209,Z7269,Z2209,Z2209⟩,Z3375⟩,⟨⟨Z599,Z5315,Z599,Z599⟩,⟨(R u93 Z1489 93),Z6432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩⟩,⟨⟨⟨Z162,Z4775,Z162,Z162⟩,⟨(R u88 Z1021 88),(R (R Z5535 u42 42) u106 106),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z1796 103),Z6801,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),Z7720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z299,Z4980,Z299,Z299⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R (R (R Z5770 u42 42) u56 56) u106 106) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1972,Z6990,Z1972,Z1972⟩,(R u60 Z3056 60)⟩,⟨⟨Z502,Z5163,Z502,Z502⟩,⟨Z1410,Z6250,Z1410,Z1410⟩,⟨(R u108 Z2275 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3436⟩,⟨⟨(R Z694 u16 16),(R (R Z5345 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z6548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z5353,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z6572,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z4789,Z167,Z167⟩,⟨(R u88 Z1026 88),(R (R Z5555 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u103 Z1809 103),Z6810,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2726 113),(R Z7732 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4997,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1254,(R (R Z5800 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u103 Z2004 103),(R Z7067 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z511 u106 106),(R (R Z5188 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1416,Z6270,Z1416,Z1416⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z7316,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u17 17),(R (R Z5386 u56 56) u120 120),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1565 29),(R Z6670 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z7500 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z4829,Z189,Z189⟩,⟨(R Z1091 u81 81),(R (R Z5610 u42 42) u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1847,Z6848,Z1847,Z1847⟩,⟨(R Z2783 u120 120),(R Z7768 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z5052 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1332,Z5986,Z1332,Z1332⟩,⟨(R u103 Z2027 103),(R Z7127 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R (R Z5231 u56 56) u120 120),Z546,Z546⟩,⟨(R u60 Z1432 60),(R (R Z6320 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z962 u17 17),Z5443,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6755,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z7555,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,(R (R Z4883 u42 42) u106 106),Z262,Z262⟩,⟨Z1140,(R (R Z5668 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1867,(R Z6877 u64 64),Z1867,Z1867⟩,⟨Z2946,Z7806,Z2946,Z2946⟩⟩,⟨⟨(R u88 Z389 88),Z5093,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1355,Z6060,Z1355,Z1355⟩,⟨(R u103 Z2065 103),Z7240,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3323⟩,⟨⟨Z565,(R (R Z5273 u56 56) u120 120),Z565,Z565⟩,⟨(R Z1464 u124 124),Z6358,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2363 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5492 u42 42) u106 106),Z999,Z999⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z6784 u16 16) u80 80),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u60 Z2648 60),Z7694,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z288,Z4941,Z288,Z288⟩,⟨(R u88 Z1228 88),Z5720,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1956,(R (R Z6940 u16 16) u80 80),Z1956,Z1956⟩,(R u60 Z3009 60)⟩,⟨⟨Z465,Z5129,Z465,Z465⟩,⟨Z1394,Z6192,Z1394,Z1394⟩,⟨(R u108 Z2219 108),(R (R Z7293 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3395⟩,⟨⟨(R u108 Z607 108),Z5325,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1494 93),Z6500,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z5359 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z6592,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z176,Z4800,Z176,Z176⟩,⟨Z1031,(R (R Z5570 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1819,Z6830,Z1819,Z1819⟩,⟨(R Z2755 u56 56),Z7738,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z329,(R (R Z5005 u42 42) u106 106),Z329,Z329⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5839 u42 42) u56 56) u106 106) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3158⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u60 Z1420 60),Z6288,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),(R Z7331 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R (R Z5401 u42 42) u106 106),Z923,Z923⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6692,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2554 113),Z7517,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z4839,Z193,Z193⟩,⟨Z1113,(R (R (R (R Z5634 u42 42) u56 56) u106 106) u120 120),Z1113,Z1113⟩,⟨(R u108 Z1852 108),Z6854,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7773,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z353,Z5062,Z353,Z353⟩,⟨Z1341,Z6000,Z1341,Z1341⟩,⟨Z2041,(R (R Z7191 u16 16) u80 80),Z2041,Z2041⟩,Z3306⟩,⟨⟨Z551,Z5241,Z551,Z551⟩,⟨Z1441,(R (R Z6332 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u109 Z2326 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z5450 u56 56) u120 120),Z980,Z980⟩,⟨(R u88 Z1647 88),(R Z6763 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2603 113),(R Z7587 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,(R (R Z4899 u56 56) u120 120),Z267,Z267⟩,⟨(R Z1169 u24 24),Z5678,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z6886 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2959 60),(R Z7817 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u88 Z398 88),Z5103,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1359,Z6080,Z1359,Z1359⟩,⟨Z2074,Z7248,Z2074,Z2074⟩,Z3335⟩,⟨⟨Z579,Z5283,Z579,Z579⟩,⟨(R u29 Z1477 29),Z6392,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7436 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3617⟩⟩,⟨⟨⟨Z139,(R (R Z4761 u42 42) u106 106),Z139,Z139⟩,⟨Z1009,(R (R Z5514 u42 42) u106 106),Z1009,Z1009⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6789 u16 16) u80 80),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7699,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z292,(R (R Z4948 u56 56) u120 120),Z292,Z292⟩,⟨(R u88 Z1233 88),(R (R Z5733 u42 42) u106 106),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1962,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5141 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1401,Z6216,Z1401,Z1401⟩,⟨(R u108 Z2224 108),(R (R Z7298 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5333 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z6516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7456 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3810,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z772 u80 80),(R (R Z5366 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),Z6612,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,(R (R Z4809 u56 56) u120 120),Z180,Z180⟩,⟨Z1035,(R (R Z5591 u42 42) u106 106),Z1035,Z1035⟩,⟨Z1825,(R Z6838 u64 64),Z1825,Z1825⟩,⟨Z2768,Z7745,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z5014 u42 42) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1304 u81 81),Z5960,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2015 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3195⟩,⟨⟨Z534,(R (R Z5204 u56 56) u120 120),Z534,Z534⟩,⟨Z1424,(R (R Z6300 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z7362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u81 81),(R (R Z5424 u42 42) u106 106),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1590 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z7525,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R (R Z5648 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,Z6860,Z1856,Z1856⟩,⟨Z2893,Z7784,Z2893,Z2893⟩⟩,⟨⟨Z366,Z5071,Z366,Z366⟩,⟨Z1345,Z6016,Z1345,Z1345⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7196 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z557,(R (R Z5251 u42 42) u106 106),Z557,Z557⟩,⟨Z1447,(R (R Z6340 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u81 81),Z5458,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6771,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2613 113),(R Z7604 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,Z4912,Z277,Z277⟩,⟨(R u88 Z1178 88),Z5693,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1936,Z6924,Z1936,Z1936⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7841 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5111 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z6098 u64 64),Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z7259,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3352⟩,⟨⟨Z593,(R (R Z5299 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1486 93),Z6416,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7441 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3632⟩⟩,⟨⟨⟨Z159,Z4769,Z159,Z159⟩,⟨Z1018,Z5526,Z1018,Z1018⟩,⟨(R (R Z1788 u33 33) u39 39),Z6793,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7710,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z296,(R (R Z4972 u42 42) u106 106),Z296,Z296⟩,⟨(R u88 Z1241 88),(R (R Z5748 u56 56) u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1968,Z6953,Z1968,Z1968⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z496,(R (R Z5153 u56 56) u120 120),Z496,Z496⟩,⟨Z1407,(R (R Z6234 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2235,(R (R Z7303 u16 16) u80 80),Z2235,Z2235⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5341,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z6536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2473 108),(R (R Z7462 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z5377,Z894,Z894⟩,⟨(R u29 Z1555 29),Z6656,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z7491,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,(R (R Z4819 u42 42) u106 106),Z184,Z184⟩,⟨(R u93 Z1076 93),(R (R Z5601 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6843,Z1834,Z1834⟩,⟨Z2778,Z7760,Z2778,Z2778⟩⟩,⟨⟨Z340,(R (R Z5036 u42 42) u106 106),Z340,Z340⟩,⟨Z1323,Z5974,Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z7086,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3206⟩,⟨⟨Z542,Z5213,Z542,Z542⟩,⟨(R u60 Z1428 60),(R (R Z6312 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z7383,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,Z5434,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),Z6726,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2579 49),Z7537,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,(R (R Z4864 u56 56) u120 120),Z247,Z247⟩,⟨(R u88 Z1133 88),Z5657,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1861 108),Z6871,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2928 113),Z7794,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5081 u42 42) u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1350,(R Z6028 u64 64),Z1350,Z1350⟩,⟨(R u103 Z2058 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3318⟩,⟨⟨Z561,(R (R Z5261 u42 42) u106 106),Z561,Z561⟩,⟨Z1456,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1456,Z1456⟩,⟨(R u45 Z2339 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5474 u42 42) u106 106),Z992,Z992⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z6779 u16 16) u80 80),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2617 113),(R Z7611 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z284,(R (R Z4930 u42 42) u106 106),Z284,Z284⟩,⟨(R u88 Z1184 88),Z5711,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1948,(R (R Z6935 u16 16) u80 80),Z1948,Z1948⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5120 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z6174 u16 16) u80 80),Z1390,Z1390⟩,⟨(R Z2212 u44 44),(R Z7271 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3378⟩,⟨⟨(R u108 Z600 108),Z5316,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1490 93),Z6440,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7445 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3641⟩⟩,⟨⟨⟨Z163,(R (R Z4777 u42 42) u106 106),Z163,Z163⟩,⟨(R u88 Z1022 88),(R (R Z5538 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1797 103),Z6803,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2713 113),(R Z7722 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4981,Z300,Z300⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5775 u56 56) u120 120),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1973,(R Z6991 u64 64),Z1973,Z1973⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z507 u106 106),(R (R Z5172 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1411,Z6252,Z1411,Z1411⟩,⟨(R u108 Z2277 108),Z7307,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3437⟩,⟨⟨(R Z695 u16 16),Z5346,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),Z6552,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3767,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z722,Z5354,Z722,Z722⟩,⟨(R u93 Z1528 93),Z6580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,(R (R Z4792 u42 42) u106 106),Z172,Z172⟩,⟨(R u88 Z1027 88),(R (R Z5566 u42 42) u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z1810 103),Z6812,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2731,Z7733,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4998 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2006 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z512,Z5193,Z512,Z512⟩,⟨(R u60 Z1417 60),Z6272,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),Z7318,(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u17 17),Z5388,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6672 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2551 113),Z7512,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,(R (R Z4831 u42 42) u106 106),Z190,Z190⟩,⟨Z1095,Z5615,Z1095,Z1095⟩,⟨Z1848,Z6850,Z1848,Z1848⟩,⟨(R Z2784 u120 120),Z7770,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z5057,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1335,Z5988,Z1335,Z1335⟩,⟨(R u103 Z2028 103),Z7180,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z547,Z5235,Z547,Z547⟩,⟨(R u60 Z1433 60),(R (R Z6326 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2323 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z967,Z5445,Z967,Z967⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6756,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z7556 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,(R (R Z4884 u42 42) u106 106),Z263,Z263⟩,⟨Z1146,(R (R Z5673 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1871,(R Z6880 u64 64),Z1871,Z1871⟩,⟨(R u60 Z2947 60),(R Z7807 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5095 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨Z2067,Z7242,Z2067,Z2067⟩,Z3327⟩,⟨⟨Z567,(R (R Z5278 u42 42) u106 106),Z567,Z567⟩,⟨(R Z1465 u124 124),Z6360,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2364 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4755,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,(R (R Z5495 u56 56) u120 120),Z1003,Z1003⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6785 u16 16) u80 80),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R Z2651 u56 56),Z7695,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z289,Z4942,Z289,Z289⟩,⟨(R u88 Z1229 88),(R (R Z5721 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,(R (R Z6941 u16 16) u80 80),Z1957,Z1957⟩,(R u63 Z3018 63)⟩,⟨⟨Z471,(R (R Z5131 u42 42) u106 106),Z471,Z471⟩,⟨Z1395,Z6202,Z1395,Z1395⟩,⟨(R u108 Z2220 108),(R (R Z7294 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3397⟩,⟨⟨(R u108 Z611 108),Z5327,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1495 93),Z6504,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z5361,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z6596,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z177,Z4801,Z177,Z177⟩,⟨(R u88 Z1032 88),(R (R Z5573 u56 56) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1821,Z6831,Z1821,Z1821⟩,⟨(R Z2756 u56 56),(R Z7740 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u103 Z330 103),Z5006,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),(R (R Z5841 u42 42) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨Z1421,(R (R Z6294 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z7345,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z5404 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1580 93),Z6704,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z7520,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4840,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R (R Z5636 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u108 Z1853 108),(R Z6855 u64 64),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u103 Z2829 103),Z7774,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z5064,Z354,Z354⟩,⟨Z1342,Z6006,Z1342,Z1342⟩,⟨Z2043,(R (R Z7192 u16 16) u80 80),Z2043,Z2043⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z554,(R (R Z5243 u56 56) u120 120),Z554,Z554⟩,⟨Z1442,(R (R Z6334 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2328 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z983 u81 81),Z5452,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u88 Z1650 88),(R (R Z6764 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2604 113),Z7589,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z4907,Z270,Z270⟩,⟨(R Z1172 u24 24),(R (R Z5687 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6903,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2961 60),Z7834,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z401 u80 80),Z5104,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,Z6084,Z1360,Z1360⟩,⟨(R Z2082 u120 120),Z7249,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3337⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5293 u42 42) u106 106),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6406,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3618⟩⟩,⟨⟨⟨Z141,(R (R Z4764 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1014 u24 24),(R (R Z5517 u56 56) u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1765,(R (R Z6790 u16 16) u80 80),Z1765,Z1765⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7704 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4959 u42 42) u106 106),Z293,Z293⟩,⟨(R u88 Z1235 88),(R (R (R (R Z5734 u42 42) u56 56) u106 106) u120 120),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1963,Z6946,Z1963,Z1963⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z486,(R (R Z5144 u56 56) u120 120),Z486,Z486⟩,⟨Z1403,Z6224,Z1403,Z1403⟩,⟨(R u108 Z2225 108),(R (R Z7299 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5336 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z6524,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2466 108),(R (R Z7458 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R Z773 u80 80),(R (R Z5369 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),Z6620,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z4811,Z181,Z181⟩,⟨Z1039,(R (R Z5594 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1828,Z6839,Z1828,Z1828⟩,⟨Z2769,Z7746,Z2769,Z2769⟩⟩,⟨⟨Z334,(R (R Z5017 u56 56) u120 120),Z334,Z334⟩,⟨Z1307,Z5968,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z7082,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3196⟩,⟨⟨Z536,Z5206,Z536,Z536⟩,⟨Z1425,(R (R Z6306 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z7369 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u81 81),(R (R Z5427 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1591 93),Z6720,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z7529,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z4850,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),Z5653,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1858 108),Z6861,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2895 49),Z7785,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5073,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1347,Z6020,Z1347,Z1347⟩,⟨(R Z2052 u39 39),(R (R Z7197 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z558,Z5252,Z558,Z558⟩,⟨Z1450,(R (R Z6341 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u45 Z2333 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z988 u81 81),(R (R Z5460 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6776,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2614 113),Z7606,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R (R Z4914 u42 42) u106 106),Z281,Z281⟩,⟨(R u88 Z1179 88),(R (R Z5694 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,Z6927,Z1937,Z1937⟩,⟨(R Z2994 u124 124),(R Z7842 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z6110 u16 16) u80 80),Z1383,Z1383⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7264 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3357⟩,⟨⟨Z594,(R (R Z5308 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1487 93),Z6426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩⟩,⟨⟨⟨Z160,Z4771,Z160,Z160⟩,⟨Z1019,Z5532,Z1019,Z1019⟩,⟨(R Z1789 u33 33),Z6795,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7711 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z297,(R (R Z4975 u56 56) u120 120),Z297,Z297⟩,⟨(R u88 Z1244 88),(R (R Z5754 u42 42) u106 106),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1969,Z6986,Z1969,Z1969⟩,(R Z3051 u127 127)⟩,⟨⟨Z497,(R (R Z5158 u42 42) u106 106),Z497,Z497⟩,⟨Z1408,(R (R Z6236 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2241,(R (R Z7304 u16 16) u80 80),Z2241,Z2241⟩,Z3432⟩,⟨⟨Z671,Z5342,Z671,Z671⟩,⟨(R u29 Z1504 29),Z6538,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2478 108),(R (R Z7463 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u17 17),(R (R Z5378 u56 56) u120 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1556 29),Z6660,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z7492,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,(R (R Z4822 u56 56) u120 120),Z185,Z185⟩,⟨(R u93 Z1077 93),Z5602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6845,Z1837,Z1837⟩,⟨Z2780,(R Z7762 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z5038 u42 42) u56 56) u106 106) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,Z5976,Z1327,Z1327⟩,⟨(R u103 Z2024 103),Z7089,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3207⟩,⟨⟨Z543,(R (R Z5215 u42 42) u106 106),Z543,Z543⟩,⟨(R u60 Z1429 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),(R Z7387 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z957 u17 17),(R (R Z5436 u42 42) u106 106),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2586 49),Z7552,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,(R (R Z4869 u42 42) u106 106),Z255,Z255⟩,⟨(R u88 Z1134 88),(R (R Z5659 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1862 108),Z6872,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2933 113),(R Z7795 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z5082,Z380,Z380⟩,⟨Z1351,(R (R Z6042 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u103 Z2060 103),Z7205,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3319⟩,⟨⟨Z562,(R (R Z5264 u56 56) u120 120),Z562,Z562⟩,⟨(R Z1461 u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4744 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5479,Z993,Z993⟩,⟨Z1750,(R (R Z6780 u16 16) u80 80),Z1750,Z1750⟩,⟨Z2626,Z7620,Z2626,Z2626⟩⟩,⟨⟨Z285,(R (R Z4933 u56 56) u120 120),Z285,Z285⟩,⟨Z1186,(R (R Z5713 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1951,(R (R Z6936 u16 16) u80 80),Z1951,Z1951⟩,Z2999⟩,⟨⟨Z455,(R (R Z5123 u56 56) u120 120),Z455,Z455⟩,⟨Z1391,(R (R Z6176 u16 16) u80 80),Z1391,Z1391⟩,⟨(R Z2214 u44 44),Z7278,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3382⟩,⟨⟨(R u108 Z601 108),(R (R Z5320 u42 42) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1491 93),Z6444,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3642⟩⟩,⟨⟨⟨Z164,(R (R Z4780 u56 56) u120 120),Z164,Z164⟩,⟨Z1023,(R (R Z5547 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u103 Z1798 103),(R Z6805 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),(R Z7726 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,(R (R Z4984 u42 42) u106 106),Z308,Z308⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5784 u56 56) u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1974,Z7001,Z1974,Z1974⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z508 u106 106),(R (R (R (R Z5174 u42 42) u56 56) u106 106) u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1412,Z6256,Z1412,Z1412⟩,⟨(R u108 Z2286 108),Z7309,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3451⟩,⟨⟨(R Z718 u80 80),(R (R Z5348 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6560,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7474 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31048 ok31048)
