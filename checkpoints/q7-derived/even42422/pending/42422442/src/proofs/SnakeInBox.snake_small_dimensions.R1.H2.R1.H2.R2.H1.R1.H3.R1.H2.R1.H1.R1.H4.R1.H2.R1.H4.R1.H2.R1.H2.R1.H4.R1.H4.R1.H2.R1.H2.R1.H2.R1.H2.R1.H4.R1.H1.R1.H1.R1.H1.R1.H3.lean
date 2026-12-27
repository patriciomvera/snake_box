import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 972885277557686304) (lf 57349)) (node (lf 417827) (lf 900814493138354220) (lf 417827) (lf 417827)) (node (lf 12953567416) (lf 7896071254737473241142) (lf 12953567416) (lf 12953567416)) (node (lf 1597603) (lf 1062968269717995608) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111943) (lf 89620802043934) (lf 9076861025044543668262) (lf 110512261111943)) (node (lf 26941055131685) (lf 954855490448949276) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 698136016694919176) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 1044909887320621064) (lf 15906676941) (lf 15906676941))) (node (node (lf 6420178585566483398790) (lf 100066833752118) (lf 9076870070726705397868) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 81372115238932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805122822326) (lf 9002749776382260445198) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5973155863) (lf 105561572507683) (lf 5973155863) (lf 5973155863)) (node (lf 1007659) (lf 810742499382820908) (lf 1007659) (lf 1007659)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 1062931982679539734) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3375445) (lf 7231871364596804927524) (lf 1597579)) (node (lf 99517413499013) (lf 98965711208500) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9298167919530025418806) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1108015258624950299) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 13087408254) (lf 1108013059601662000) (lf 13624254603)) (node (lf 103915460010125) (lf 9297969746852769595420) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 972862740790706184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 882782497342226444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329107) (lf 878307491996762156) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759956) (lf 918821193858514974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 1130538756333289492) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597305) (lf 972858889278324756) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 963864886713696300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 10402529328) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 1098960780235505686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 7231952429390097743908) (lf 10000343173)) (node (lf 100617059360903) (lf 1135017066924834888) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 9298167925027583557696) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 954870333855924252) (lf 9002983986652628320312) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 8265042150715703230492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791060552) (lf 738675560435449868) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 8560117989505461846028) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248530) (lf 95668451393582) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957927) (lf 1008905283852566580) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 1062934734277804054) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703804) (lf 828743699055116308) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 121506572181645) (lf 810733704497758236) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 8265042160611307880494) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 101163324801080) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 9076897045045469675542) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8707836070477622345764) (lf 2617368583)) (node (lf 128104447385737) (lf 6346391615862070296604) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 963882478899740748) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 738665111048454152) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 864780749256523806) (lf 9076861041537218084932) (lf 9961448981879698046982)) (node (lf 1466419) (lf 900812295054622750) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1130537656284774412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1103514964915290292) (lf 675618011578810382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 1008906383028650038) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 1135017068535447624) (lf 4362543159) (lf 4362543159)) (node (lf 1007699) (lf 129752774836256) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 1044916484390387732) (lf 3195139) (lf 3195139))) (node (node (lf 855771350710796430) (lf 1134993977180651550) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 7822320306140008218676) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1062957274601717828) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 101158828245024) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518673074317735018500) (lf 3211591) (lf 127550328799264) (lf 9518673074317735018500)) (node (lf 1466531) (lf 94567664697388) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7896107283534492270646) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 95668451541038) (lf 972878680487821360) (lf 110512261177481)) (node (lf 33538393350181) (lf 6641602571436743295004) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 85221278220296) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 8707908112678497615880) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724123619464) (lf 112163273637964) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 882790749048438804) (lf 7986667543) (lf 7986667543)) (node (lf 7986913369) (lf 9076842997451894620174) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825377289) (lf 918844288233209928) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1044926383417786406) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 6789140491931134230550) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8707610890496253411364) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1008906381753581622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9298059838636526469184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 107213659275292) (lf 882806687403638840) (lf 1155085)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728458) (lf 1062934733338279944) (lf 15973728458) (lf 15973728458)) (node (lf 16040911023) (lf 1062926485121400844) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704491029) (lf 918841537910636588) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 8265105202209998159902) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130494776001740822) (lf 6510288983) (lf 6510288983)) (node (lf 729145) (lf 1098959680723746836) (lf 729145) (lf 729145))) (node (node (lf 1286299) (lf 116561319805012) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 7084360467899201519662) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 127553751547952) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 9076626829067826954262) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 8707691955289546227748) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 1135019265948090444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047159881) (lf 918844283602698312) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 1134996726765027356) (lf 9076861034940148318264) (lf 112711552868493)) (node (lf 131404458746023) (lf 9298077833243826683932) (lf 131404458746023) (lf 131404458746023)) (node (lf 12470512451469814947858) (lf 1130504670935449612) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8389566517) (lf 882782498147827724) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 918834390816620598) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 90170355646496) (lf 123159866687700) (lf 123159866687700)) (node (lf 8523800687) (lf 1062930883168043028) (lf 8523800687) (lf 8523800687))) (node (node (lf 990895282651873420) (lf 918820095554846748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 963865986225324078) (lf 16980091037) (lf 16980091037)) (node (lf 6510338129) (lf 1130531062167699512) (lf 6510338129) (lf 6510338129)) (node (lf 3457327) (lf 882795691481792544) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3219847) (lf 9076843009546522525732) (lf 319495)) (node (lf 1044928033423917192) (lf 7526983236581629083676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127556839309448) (lf 8265105231896812109908) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 1098953083654111240) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 1098997064119550032) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 8264916051025648255006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 828747553117241358) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800691) (lf 738668406630514702) (lf 8523800691) (lf 8523800691))) (node (node (lf 963857191810515078) (lf 107214598553654) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466997) (lf 1135019267558703180) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 90170355744804) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 105564391735360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 7822338320538517733428) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 118757658394704) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 127550328537120) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1071975465952673824) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1008901983707070510) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940565911115726917) (lf 7896125297933001785398) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693605) (lf 1130534363923857512) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812293645844612) (lf 109964250185800) (lf 1044942872669356080) (lf 900812293645844612)) (node (lf 33538124849165) (lf 774704906270769180) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 85221278351368) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 666609712812425228) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 123158389915744) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 7822320294045380313118) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1130522263658627092) (lf 135804250415255) (lf 135804250415255)) (node (lf 974905) (lf 9002686729286012026900) (lf 974905) (lf 974905))) (node (node (lf 5972959241) (lf 109962102554696) (lf 5972959241) (lf 5972959241)) (node (lf 1564843) (lf 7527172396562072010796) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1071947981182058534) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 8560027923010472411158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 882795691481890852) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 918839886764146752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 179226167279622) (lf 9298077853035035983936) (lf 179226167279622) (lf 179226167279622)) (node (lf 860263) (lf 666607513789169672) (lf 860263) (lf 860263))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 9002893914660080746552) (lf 42334217805837)) (node (lf 26941189316623) (lf 7527136358968959959068) (lf 26941189316623) (lf 26941189316623)) (node (lf 15973728398) (lf 1098963530357309448) (lf 15973728398) (lf 15973728398)) (node (lf 1949932) (lf 8707601870102859120652) (lf 1949932) (lf 1949932))) (node (node (lf 83418980840616371454885892) (lf 94568939765804) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 1134993975972691998) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 828744803063103510) (lf 6510288981) (lf 6510288981)) (node (lf 1007723) (lf 6789140490831622602772) (lf 1007723) (lf 1007723))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 134150821412912) (lf 8523620447) (lf 8523620447)) (node (lf 3260709) (lf 1044917583902015510) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 101716168335525) (lf 116557897252948) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 828737101985218568) (lf 15638257833) (lf 15638257833))) (node (node (lf 7526974222789667537028) (lf 92369916772382) (lf 1098986069003206724) (lf 7526974222789667537028)) (node (lf 1071952929991475342) (lf 954848891365916700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 972862741059141644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1107962482066587660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838725143) (lf 1008913530995081268) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 918839888374759488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 101163324604448) (lf 778333) (lf 778333)) (node (lf 1040481) (lf 7969822183543728963604) (lf 1040481) (lf 1040481))) (node (node (lf 34636696838159) (lf 85771571675164) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 7084369478396991160372) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1130537659237564472) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 1098968476816801824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 1107976775717486630) (lf 10134610055)) (node (lf 7181033515) (lf 711654511487467548) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 1135023662786642004) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 8707691939896383438856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 1008913529518686238) (lf 1108013059601662032) (lf 96216999387271)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130534357884059662) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1107963581577822222) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780949) (lf 918841539252813888) (lf 2214780949) (lf 2214780949)) (node (lf 106115288719529) (lf 1135030262674980960) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 90170356006948) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9003083046053221351444) (lf 3547567) (lf 3547567))) (node (node (lf 4362346527) (lf 117659019640918) (lf 4362346527) (lf 4362346527)) (node (lf 35737953509409) (lf 8265096207105371308084) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990887) (lf 129752774836304) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 882806686598234144) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1108016358136594464) (lf 1335431)) (node (lf 99517413531813) (lf 918833289694380084) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565911115702276) (lf 8265096208204882935862) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906709733) (lf 1130538761970434152) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 138549405024380) (lf 129749620490288) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 7379508363183486566428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 882790748243132424) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648378493627318318) (lf 6051207673089068548108) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161191059) (lf 13087604862) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 900806795349000222) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108004270019068054) (lf 1130533258775068692) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958569) (lf 81367081943060) (lf 958569) (lf 958569))) (node (node (lf 10330573028833030750228) (lf 1135019269370642508) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1466523) (lf 7822338316140471222316) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 101165472088112) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 8560036930209727168534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1062939679261065252) (lf 2483200005)) (node (lf 96218610196615) (lf 918844284810657864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 954868682575216704) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 666607517010395144) (lf 974951) (lf 974951))) (node (node (lf 95117487743115) (lf 900809546141335580) (lf 1062950674377605176) (lf 95117487743115)) (node (lf 25841409253391) (lf 9298023790048298139676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791060552) (lf 698139315498287116) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662547) (lf 1044912086343614476) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 864790095776448564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 137998776270870) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 8707601874500905631764) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 138551552360572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 138005219033136) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 9003056025554968707094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1071946878650286116) (lf 1543577607)) (node (lf 128105521160359) (lf 1135030261064368224) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 1008916276150272072) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474212521) (lf 1062924286098145288) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046286980976582788) (lf 783715955963707422) (lf 9002983993249698086980) (lf 7527046286980976582788)) (node (lf 1369129474381430828) (lf 1134992876461064220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 1130533258238197772) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 9076861010750892507148) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 900827140072210486) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 918844286421270600) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 16844980256) (lf 778323) (lf 778323)) (node (lf 1024065) (lf 882786896194338836) (lf 1024065) (lf 1024065))) (node (node (lf 86441664369572614550798358) (lf 864777999537930270) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 15101313244) (lf 138001863278660) (lf 15101313244) (lf 15101313244)) (node (lf 3424565) (lf 91264834125856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3441023) (lf 972868784883367974) (lf 1122313)) (node (lf 11745452171) (lf 819747501627588636) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 1135030259856408672) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 8560172030501967134728) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 94569275613228) (lf 9076843038133824847960) (lf 11745239183)) (node (lf 31339638579237) (lf 810734802801426462) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 7231862345302922264590) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825475607) (lf 1008911880586788928) (lf 3825475607) (lf 3825475607)) (node (lf 105565532897448) (lf 7084360466799689891884) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728715) (lf 1098968479434702884) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 82466593570838) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 783720902826508332) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624304824) (lf 963869284760207412) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 138005219033168) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 1062950674377408544) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 1044942872669356064) (lf 90117)) (node (lf 1351843) (lf 918828891647868972) (lf 1351843) (lf 1351843)) (node (lf 12953551032) (lf 8265006136212335362102) (lf 12953551032) (lf 12953551032)) (node (lf 8929278100447367282850) (lf 1130533263338471512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 11275624592) (lf 9076897053841562697766) (lf 92918464454789)) (node (lf 26941055131661) (lf 1008898685977493532) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 698139315229851656) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 1062924286098538504) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724190736521) (lf 105564391891008) (lf 9076897092324469669996) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 819742002056183838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 137998641790996) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 9076536752677232869390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2214764553) (lf 105564056043584) (lf 2214764553) (lf 2214764553)) (node (lf 94905178124558540946620442) (lf 7527091331768779194412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 1107967979624333334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3391829) (lf 747687703466000420) (lf 1335443)) (node (lf 125906229502117) (lf 864791193677463606) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1008906380545622070) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1108015261108060268) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 734173611149213724) (lf 1099008059235991600) (lf 11476787339)) (node (lf 130303739076749) (lf 810733703289798684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1130522262853320712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958119) (lf 76971182915596) (lf 1958119) (lf 1958119))) (node (node (lf 46731190509587) (lf 900814494413422636) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 8265096195010743402526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 82471626735638) (lf 5973401685) (lf 5973401685)) (node (lf 7852466233) (lf 1044916484389994516) (lf 7852466233) (lf 7852466233))) (node (node (lf 237595) (lf 1135023665269669972) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 9298167914032467279916) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 16844980272) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 1107967979624464406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 828752496758816804) (lf 11074084997)) (node (lf 127005338427527) (lf 109960827486280) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973352521) (lf 1008911878103760960) (lf 5973352521) (lf 5973352521)) (node (lf 15638257831) (lf 9076464691784659927048) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 963859940924637212) (lf 9076770962947600744504) (lf 112709673787525)) (node (lf 91277957943849737030778894) (lf 9298059818845317169180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 747682759690207244) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 8707691942095406694412) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087049461892) (lf 819754099167117364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 1135006073419169844) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 1130534358420930582) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054572732) (lf 882786895388868628) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 846763051944411276) (lf 819740903752515612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 9298059828740921819182) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 138001057972280) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 747687700647411744) (lf 3391789) (lf 3391789)))) (node (node (node (lf 122887) (lf 3252619) (lf 8781623046772594769956) (lf 122887)) (node (lf 128105521160329) (lf 6641539521041959993372) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 9298167931624653324364) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 9002749773083725561864) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 878307491057238046) (lf 1044953867785797712) (lf 1215988393071165446)) (node (lf 3691421747) (lf 963862689837924382) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1130538755796418572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298262528114529304756) (lf 6051207674188580175886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 1008913531129298998) (lf 118209782210711) (lf 118209782210711)) (node (lf 466999) (lf 109962438099016) (lf 466999) (lf 466999)) (node (lf 679963) (lf 134150821412896) (lf 679963) (lf 679963)) (node (lf 3219847) (lf 1098959680724140052) (lf 3219847) (lf 3219847))) (node (node (lf 999886538786652302) (lf 86871083302942) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 8265042163909842763828) (lf 12953575599) (lf 12953575599)) (node (lf 13060808272824844976162) (lf 1130533261996294212) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3408183) (lf 107756703318048) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 129749620490272) (lf 1106053)) (node (lf 1351717) (lf 864786795630952494) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 107214061830190) (lf 1107986671322202160) (lf 756683911430455428)) (node (lf 26941055082509) (lf 7527046286976412385308) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 738675560167014408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 9076842994153359736840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731948684) (lf 116561320149076) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1130511268542185492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 9076861011850404134926) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972860937) (lf 963880284506996808) (lf 5972860937) (lf 5972860937)) (node (lf 1548443) (lf 8265006130714777223212) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 3326223) (lf 7231862349700968775702) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8781397866791225835556) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1135007171320184886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 900825487046672448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1108016360619688046) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 774708756574732316) (lf 7969876246530466807864) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 9297978754052024352796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14899822734) (lf 1130533257969762312) (lf 14899822734) (lf 14899822734)) (node (lf 16040960233) (lf 1107962482066194444) (lf 16040960233) (lf 16040960233))) (node (node (lf 5704425477) (lf 1008900885470511148) (lf 5704425477) (lf 5704425477)) (node (lf 31339772698647) (lf 963857190132301854) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 85222217875478) (lf 5973401673) (lf 5973401673)) (node (lf 7047159865) (lf 1107966880112705556) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302683) (lf 1135024764781297750) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 138004279394352) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 882787995705966614) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 9076626836764408348708) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 112159850741836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286921) (lf 8265096218100487585864) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 9002686722688942260232) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 1135014318951071772) (lf 972885277557784644) (lf 112710479093893)) (node (lf 131403384938639) (lf 918820094346887196) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 882790748511567884) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 1044912086343876620) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563219) (lf 954862087988478004) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 963870387090407478) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647496) (lf 137999849668640) (lf 119311374647496) (lf 119311374647496)) (node (lf 115457101795695841518534718) (lf 1098959680723877908) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8117414155484147122316) (lf 954848892573876252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1062950677531951160) (lf 6510288977) (lf 6510288977)) (node (lf 3178801) (lf 90165322481696) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9076861023945032040484) (lf 9597689991)) (node (lf 1044936279962468488) (lf 7895918118056491204636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845983368) (lf 963886876946251860) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234301610) (lf 7231952413996934955016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387275) (lf 954870333990141982) (lf 1108004263508508752) (lf 96216999387275)) (node (lf 12282405043) (lf 774706005782396958) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 85221681266702) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 78068547059726) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851410) (lf 900825489529700416) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532537) (lf 112161461354572) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 137999715532836) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 9076843000750429503508) (lf 3350935) (lf 3350935))) (node (node (lf 2214846493) (lf 109962438246472) (lf 2214846493) (lf 2214846493)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 138003205521488) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 130849266073632) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1108004263508508704) (lf 1597573)) (node (lf 10773348927599370608674) (lf 95667176325166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953868503918762827780) (lf 8265060179407863906358) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564549) (lf 1099005862830047336) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812294115631238) (lf 112163273441356) (lf 1098986069003108400) (lf 900812294115631238)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 137997836484616) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 666609716033650700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 138549740724348) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7896107270340352737310) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101266) (lf 1044920335634071572) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986815065) (lf 9076473705580984451092) (lf 7986815065) (lf 7986815065))) (node (node (lf 5973155873) (lf 109964250038344) (lf 5973155873) (lf 5973155873)) (node (lf 1564827) (lf 7896107278036934131756) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 9076536757075279380502) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 90165322580004) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1008911879311720512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 179227241021446) (lf 918839885556187200) (lf 179227241021446) (lf 179227241021446)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 819744752848519196) (lf 9076680890955053170744) (lf 9887797112474035109892)) (node (lf 61026184060967) (lf 7822284264148849655836) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783528078) (lf 1130537656016338952) (lf 130856783528078) (lf 130856783528078)) (node (lf 1949928) (lf 8560036924712169029644) (lf 1949928) (lf 1949928))) (node (node (lf 99516339626131) (lf 107213927465004) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 810742502201393196) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 1130504671606538262) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 738671708118220820) (lf 2072827) (lf 2072827))) (node (node (lf 18143888187405) (lf 123156242088032) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 138005084799024) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 1107967979624726550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 972867685371740196) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1008923973939626070) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 9298122893429356281928) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 882780298318970888) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7527046280383705464964) (lf 107213659291678) (lf 1107993268392165444) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 963856090620674076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 9003056020057410568204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691175943) (lf 1135006073083625524) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925142) (lf 1008911880922333248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 107762541953056) (lf 761939) (lf 761939)) (node (lf 1040449) (lf 8707691946493453205524) (lf 1040449) (lf 1040449))) (node (node (lf 52228882882575) (lf 92369581113374) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523358271) (lf 8264961099116549947444) (lf 8523358271) (lf 8523358271)) (node (lf 106389051217826615441096736) (lf 1107986671658254392) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309875) (lf 1107975676205760544) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 7969822193439333613606) (lf 11208351879)) (node (lf 11745468587) (lf 774711505353801756) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 9298167937122211463254) (lf 1679563) (lf 1679563)) (node (lf 13429788191944845590604) (lf 9002839845076273135624) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731956871) (lf 1134996726899245086) (lf 1071986461069115472) (lf 9731956871)) (node (lf 16308920467) (lf 7822230222052832739358) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1130538755930636302) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675913) (lf 954868685058244672) (lf 1543675913) (lf 1543675913)) (node (lf 106115288703145) (lf 123156577632352) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 137999715794980) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 9076897043945958047764) (lf 3383707) (lf 3383707))) (node (node (lf 6509830175) (lf 123156577779808) (lf 6509830175) (lf 6509830175)) (node (lf 4362543153) (lf 9298113875234985246772) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 138004547862608) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 101160438923296) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1108019656671526944) (lf 1597575)) (node (lf 125905692598437) (lf 954862086713409588) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 954863185017077814) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645))) (node (node (lf 80396297311661228071944203) (lf 138551552508028) (lf 134148203872304) (lf 80396297311661228071944203)) (node (lf 90673421238057828838834188) (lf 7527082315773431414812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1130511267736879112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648386740300103726) (lf 9076473701182937939980) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 1130534358286712852) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958553) (lf 828743699054985236) (lf 958553) (lf 958553))) (node (node (lf 10330573028832359645192) (lf 112161125810252) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 138001057775664) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 9002758787979561713686) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1071946878650023972) (lf 4630683653)) (node (lf 127005338443943) (lf 954873081829687368) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 8265105220901695832128) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 7969660047360073564168) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 900827138327379996) (lf 1098979471933440056) (lf 112709673787531)) (node (lf 61026049810471) (lf 864776898818342940) (lf 61026049810471) (lf 61026049810471)) (node (lf 184723389907016) (lf 1130484879725854732) (lf 184723389907016) (lf 184723389907016)) (node (lf 16443662515) (lf 1098955282677366796) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 900827139535339566) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 900818892795478068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 972862741730230294) (lf 6510288969) (lf 6510288969)) (node (lf 8389566573) (lf 9002749779680795328532) (lf 8389566573) (lf 8389566573))) (node (node (lf 85837127663781805736280076) (lf 711654512695427100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 882806692436803640) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 9076843001849941131286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 1098968476817162276) (lf 2617319431)) (node (lf 128104447402121) (lf 123154967019616) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 1135017065716875336) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 1098953083653980168) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 810737553727979550) (lf 9076770969544670511172) (lf 1171471)) (node (lf 167129056133164) (lf 774711505488019486) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762974726248130400632900) (lf 1071941932861472780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980628) (lf 666610812324053006) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532435) (lf 918841538581725238) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 954873083440300104) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 118757658394656) (lf 778315) (lf 778315)) (node (lf 794689) (lf 8560172037099036901396) (lf 794689) (lf 794689))) (node (node (lf 86441664369572614550798350) (lf 900806796556959774) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 9298023803242437673012) (lf 4228243487) (lf 4228243487)) (node (lf 15101313240) (lf 1130522266879852612) (lf 15101313240) (lf 15101313240)) (node (lf 3473717) (lf 972868784883023904) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188989884648439812) (lf 3506559) (lf 1062940778772955174) (lf 1188989884648439812)) (node (lf 15772016811) (lf 864783497901375516) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 10402881584) (lf 1663115) (lf 1663115)) (node (lf 15906726093) (lf 8707745983091911983112) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480971) (lf 107213927809068) (lf 9076861052532334362712) (lf 10671480971)) (node (lf 64324987412517) (lf 7379517371482252951582) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 738671711003901972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259766) (lf 738668409583337486) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972959255) (lf 1008913531800387648) (lf 5972959255) (lf 5972959255)) (node (lf 105565532881064) (lf 7527082324569524437036) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056403) (lf 91269867372582) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 828744798566613014) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 810742500590780460) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 9298167918430513791028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1044953871208480856) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1098979471933243424) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 1062957271447273504) (lf 286725)) (node (lf 1368227) (lf 1008900884195442732) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130537661385048152) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 94568939913260) (lf 882806686598234160) (lf 110510650499205)) (node (lf 59926672416811) (lf 1134999475544096796) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 1130484879457419272) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1098953083654373384) (lf 16980484301) (lf 16980484301))) (node (node (lf 79724123619464) (lf 109964250382408) (lf 9076897093423981297774) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 7379562407478526738462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986683991) (lf 828747553519894548) (lf 7986683991) (lf 7986683991)) (node (lf 974965) (lf 9002839848374808018958) (lf 974965) (lf 974965))) (node (node (lf 3825475605) (lf 107215269642304) (lf 3825475605) (lf 3825475605)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 91269867634726) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7969741127546529169444) (lf 1597587)) (node (lf 6641602578041397330052) (lf 900819990696493110) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 1135007170112225334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1108015258960576620) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 878288799225069596) (lf 1108015258624950320) (lf 13624270987)) (node (lf 846771849111306380) (lf 7379517370382741323804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681615) (lf 1044920334828765192) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 972854491231813644) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946329093) (lf 900827139401121836) (lf 1946329093) (lf 1946329093)) (node (lf 9002857884217955877012) (lf 9298113863140357341214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 738675561106538518) (lf 5973401685) (lf 5973401685)) (node (lf 860249) (lf 1062930883167911956) (lf 860249) (lf 860249))) (node (node (lf 253979) (lf 1135023667417153620) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1008900882987483180) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 118757658394672) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 7231952421693516349462) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 7969822192339821985828) (lf 13221568645)) (node (lf 127005875298439) (lf 954875280852942924) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047094345) (lf 1135012667670364224) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 7231799291609604079624) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 1008895937198424092) (lf 9003056044246666379320) (lf 95118293082253)) (node (lf 131403384971431) (lf 900805695837372444) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 85221546786828) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 9002839847275296391180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957683957892) (lf 900818892459933748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 98967321821236) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1130537656955863062) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 81369229557780) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 990878240020267148) (lf 864776900026302492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 900815591442022446) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 972878682836893752) (lf 1826975) (lf 1826975)) (node (lf 3457325) (lf 90163174998048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 9076770951952484466724) (lf 2617434119)) (node (lf 828755251310133384) (lf 7084261378811794538524) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557845983428) (lf 1008918475173527628) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726059) (lf 882780298319101960) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997189164187654) (lf 900827138461597726) (lf 1062968266563715152) (lf 1215997189164187654)) (node (lf 3557187603) (lf 1008898686111711262) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 698140415144149006) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 9002686725987477143566) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145159) (lf 1135007172595253302) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 954875282463555660) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 135250333057056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 1107966880113098772) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 94569275457580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 9298059832039456702516) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 5369102368) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 135247849717792) (lf 1138821)) (node (lf 29140078338053) (lf 900815592649981998) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 98966986424372) (lf 107757508788272) (lf 900799099506311300)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 747682759421771784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 9003074032256896827400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731948680) (lf 117660831776854) (lf 9731948680) (lf 9731948680)) (node (lf 134702322573461) (lf 9298023791147809767454) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 85222083919892) (lf 119311441748119) (lf 119311441748119)) (node (lf 974953) (lf 675621313334919188) (lf 974953) (lf 974953))) (node (node (lf 5973155861) (lf 1008916280780783688) (lf 5973155861) (lf 5973155861)) (node (lf 2056381) (lf 9298023798844391161900) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1062940781927301158) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 738672807629848598) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 100065222836278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 7896125303430559924288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 878296495806578716) (lf 8560172056890246201400) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 819740902544556060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973564558) (lf 1071941932593037320) (lf 15973564558) (lf 15973564558)) (node (lf 15973843176) (lf 738667307924226060) (lf 15973843176) (lf 15973843176))) (node (node (lf 5704687637) (lf 1008913530458210348) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508519) (lf 9298167906335885885470) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 82471626866710) (lf 729175) (lf 729175)) (node (lf 1024123) (lf 6125057704176870785044) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1135030259721961507) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9297969756748374245422) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 129752774836272) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 8560172038198548529174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 882795692287361060) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 1008922874427998292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028745) (lf 9298113886230101524552) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 9076473698983914684424) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 89620667678748) (lf 1044942872669454404) (lf 112711552966797)) (node (lf 855780147877691534) (lf 8265096193911231774748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 1130511268005314572) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 1062926485121794060) (lf 7852433461) (lf 7852433461))) (node (node (lf 3691175955) (lf 963869287243235380) (lf 3691175955) (lf 3691175955)) (node (lf 135801968320663) (lf 1008906383364194358) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 10402267168) (lf 123159866687688) (lf 123159866687688)) (node (lf 1040509) (lf 7231952420594004721684) (lf 1040509) (lf 1040509))) (node (node (lf 1302559) (lf 1008892088102420508) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1008901982499110958) (lf 4362592311) (lf 4362592311)) (node (lf 53332287299617) (lf 1130533261190987832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 972867685371379744) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 828753594659766310) (lf 10134560903)) (node (lf 1044936279962452104) (lf 8264852999531353325596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296242312) (lf 9298167936022699835476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 828737103596027912) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 963877533244899358) (lf 1062977062656868432) (lf 9731956875)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 1044920335231418382) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523800631) (lf 828740400520101902) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870385950048390) (lf 900827140743299136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1135023665605214292) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 9003074038853966594068) (lf 3449251) (lf 3449251))) (node (node (lf 35736342749213) (lf 112161461502028) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144030826654) (lf 9298077846437966217268) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 127553751547984) (lf 1876131) (lf 1876131)) (node (lf 3440955) (lf 134148203610144) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1108013059601661984) (lf 1138823)) (node (lf 10773348923200854310916) (lf 864790094165835828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940561512800755716) (lf 9298077847537477845046) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564517) (lf 1130537662458789992) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294115631236) (lf 116561319952468) (lf 118753162035248) (lf 900812294115631236)) (node (lf 90671650296583557193433100) (lf 783712105525526556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 828747552714588168) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 8707529812508821061644) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 138551552704636) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8265042151815214858270) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176150) (lf 1130531059751780372) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986815033) (lf 738671705165398036) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155849) (lf 954875284275494988) (lf 5973155849) (lf 5973155849)) (node (lf 2056383) (lf 8265042159511796252716) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1107976778201088038) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 747680004737122326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 972867685371478052) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1135012668878323776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468229559387750406) (lf 8265096213702441074752) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 909415) (lf 666607514862911496) (lf 909415) (lf 909415))) (node (node (lf 9887797121270128132100) (lf 864780749122306076) (lf 972878680488017976) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 7896071240443822080028) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395977) (lf 1107970729612066824) (lf 53331750395977) (lf 53331750395977)) (node (lf 1933544) (lf 9002758782482003574796) (lf 1933544) (lf 1933544))) (node (node (lf 117108525670547) (lf 810743601377476654) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 918828893258481708) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 1130511268676403222) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 7969732111551181389844) (lf 2056435) (lf 2056435))) (node (node (lf 85835946946058649289785356) (lf 123158389571680) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 9297978763947629002798) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 135247849455643) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 9002983967960930648086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1044925280483409956) (lf 1105927)) (node (lf 128104447402149) (lf 1135024763506229334) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 963880279876485192) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 74772159660040) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582794) (lf 774708756708950046) (lf 8560262135479863541828) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 9298167905236374257692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 1130531059214909452) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 9076842996352382992396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 98966986276916) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 1135012670488936512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 138001863180320) (lf 761931) (lf 761931)) (node (lf 8523620417) (lf 9002839851673342902292) (lf 8523620417) (lf 8523620417))) (node (node (lf 86440483642843358226989070) (lf 774706006990356510) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309039) (lf 819754096684089396) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 1130538758749208632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375413) (lf 91262686642208) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 8560172046994641551398) (lf 11208417415)) (node (lf 11611234443) (lf 783718704608559132) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1008923972731666518) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 882780299124572168) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938927759) (lf 89620801896478) (lf 1108015258624950352) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1130485979774369812) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805995245751) (lf 738668407435853838) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825393685) (lf 954870336271843392) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 138549740421244) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 738672804677025814) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 138549740568700) (lf 4362346525) (lf 4362346525)) (node (lf 4362477601) (lf 954862085505450036) (lf 4362477601) (lf 4362477601)) (node (lf 1892515) (lf 134150821412944) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 972878680487821344) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 747687701318516772) (lf 1204363)) (node (lf 99517145063557) (lf 1008905282241953844) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1099008061853302892) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 9664708643) (lf 135247849717808) (lf 9597722763)) (node (lf 95119232770189) (lf 7822230220953321111580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 85221278613512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648386740300070958) (lf 76969035431948) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 8265060166213724373022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 1098963531162615828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958521) (lf 882786895388737556) (lf 958521) (lf 958521))) (node (node (lf 10330573028833030750216) (lf 112163273293900) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 107762541953072) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 9076545764274534137878) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1098968476816900132) (lf 4630814725)) (node (lf 100616656707719) (lf 963880281084444744) (lf 100616656707719) (lf 100616656707719)) (node (lf 5973286981) (lf 9298122889031309770816) (lf 5973286981) (lf 5973286981)) (node (lf 843815) (lf 8559955857719852957704) (lf 843815) (lf 843815))) (node (node (lf 112710479093899) (lf 918841536836894748) (lf 1107986671322398776) (lf 112710479093899)) (node (lf 34637770711055) (lf 7527172387765978988572) (lf 34637770711055) (lf 34637770711055)) (node (lf 184724396580940) (lf 698140415009931276) (lf 184724396580940) (lf 184724396580940)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 918833291304992820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794713) (lf 1044920335768289302) (lf 794713) (lf 794713)) (node (lf 114852565098911132447113276) (lf 747678907372978196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 92369446895644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1130511270958104632) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 9076861016248450646038) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3309935) (lf 1107975676206120996) (lf 73735)) (node (lf 101716168319113) (lf 138548129808508) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 8265096220299510841420) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 1107960283042938888) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 819744752982736926) (lf 9003056050843736145988) (lf 25840603750411)) (node (lf 167130062790702) (lf 783718704742776862) (lf 167130062790702) (lf 167130062790702)) (node (lf 102762089264516544363790356) (lf 1130534357749841932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 963877534855512118) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 963880282695057480) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 127553751547936) (lf 778267) (lf 778267)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 918821195066474526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 864790092957876276) (lf 8523341871) (lf 8523341871)) (node (lf 15101296856) (lf 1044942876092203076) (lf 15101296856) (lf 15101296856)) (node (lf 3506485) (lf 1071947978161569824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 1107976775717748774) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 900812294920405020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 698134917183275016) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 9002893888271801679880) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480967) (lf 95668787241006) (lf 9076861061328427384936) (lf 10671480967)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1130494775867523092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928128694) (lf 7969732108252646506510) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3825393673) (lf 1135012670153392192) (lf 3825393673) (lf 3825393673)) (node (lf 516147) (lf 7822230229749414133804) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 137999849750566) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 82468741054486) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 819749699845537836) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1008905281033994292) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1044953869060997208) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 1107986671322202144) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 1107993268392067104) (lf 90119)) (node (lf 1400995) (lf 1135001673762045996) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 864791192469504054) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1108004263508508699) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261111941) (lf 107213927612460) (lf 101160438923312) (lf 110512261111941)) (node (lf 24741897609229) (lf 92369446748188) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 698140414741495816) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 1107960283043332104) (lf 16980484269) (lf 16980484269))) (node (node (lf 79724123619464) (lf 112161461657676) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401623) (lf 828743703551475732) (lf 5973401623) (lf 5973401623)) (node (lf 7986913385) (lf 1107963581578215438) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972959253) (lf 918844280247222307) (lf 5972959253) (lf 5972959253)) (node (lf 1548467) (lf 819749698637578284) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130522264866586662) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 738672805482364950) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 918834389206007862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1130538762238869612) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 92369916755996) (lf 1108019656671526960) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 7896026204447548293148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 1130531058946473992) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 1044912086343483404) (lf 1958063) (lf 1958063))) (node (node (lf 3557007381) (lf 918828892922937388) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 954849990877544478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 747682760361295894) (lf 6510288983) (lf 6510288983)) (node (lf 860217) (lf 1071938082556870676) (lf 860217) (lf 860217))) (node (node (lf 221195) (lf 116559172321364) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 1135001672554086444) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 138003205521456) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 828744800177422358) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1008918476381487180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416009) (lf 9298077857433082495048) (lf 5436416009) (lf 5436416009)) (node (lf 16040911015) (lf 675614716265152520) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 1008913529384468508) (lf 9076843020541638803512) (lf 112710479126669)) (node (lf 131403384971407) (lf 7822338307344378200092) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 828747552983023628) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 9076626823570268815372) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519248516) (lf 900827139937992756) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 900819992307105846) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1130538756467507222) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 1044916484390125588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873428) (lf 900805697045331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 918829989951537198) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1130522266074546232) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 828752495148040224) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3187075) (lf 9003056033251550101540) (lf 188423)) (node (lf 1044936279962468516) (lf 7379409283991684235292) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118760746287240) (lf 1135019264740130892) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040943819) (lf 74772159791112) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997190170861574) (lf 918823944785068062) (lf 1071975465952673872) (lf 1215997190170861574)) (node (lf 7717953587) (lf 92369580965918) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771155) (lf 1130494775464869902) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 9076473702282449567758) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 100066497904694) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 963882481718313036) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 138005219033120) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 8707836061681529323540) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459918) (lf 95668787085358) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 900818889976905780) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130538759554515012) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 118753161773088) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1044953867785797664) (lf 1204357)) (node (lf 55528894341157) (lf 963865987433283630) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 900819989488533558) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1071984265065775208) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 107215269789760) (lf 972885277557686320) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 9297933718055750565916) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1130494775062216712) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 9076861008551869251592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731932296) (lf 123156577935456) (lf 9731932296) (lf 9731932296)) (node (lf 103916265447589) (lf 864777998329970718) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 137998642053140) (lf 122610110881943) (lf 122610110881943)) (node (lf 974937) (lf 8707538824106122330132) (lf 974937) (lf 974937))) (node (node (lf 3825475593) (lf 1135017070347386952) (lf 3825475593) (lf 3825475593)) (node (lf 1564851) (lf 864785694911365164) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130533259983028262) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 7969732112650693017622) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 828752495148138532) (lf 2483101701)) (node (lf 1368103) (lf 900825488254632000) (lf 1368103) (lf 1368103)) (node (lf 179227241136200) (lf 8265060184905422045248) (lf 179227241136200) (lf 179227241136200)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 783715955829489692) (lf 8707746009480191049784) (lf 42333143932933)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 1130534357481406472) (lf 130856783528078) (lf 130856783528078)) (node (lf 15973843176) (lf 738667310071709708) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 1008893186406088734) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 137998776008726) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 738671705970737172) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1135030262339436640) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 810743598894448686) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 138004547862576) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 9076680872263355498518) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1135023663994601556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 954873080621727816) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 738665108095631368) (lf 15638257865) (lf 15638257865))) (node (node (lf 6346382602072256233604) (lf 107212853723164) (lf 1062957271447371844) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 85221547048972) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1098955282677628940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 1008905283517022260) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 100066833449014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671304) (lf 101165472088096) (lf 123159866671304) (lf 123159866671304)) (node (lf 8523849825) (lf 828743700665794580) (lf 8523849825) (lf 8523849825))) (node (node (lf 18144022421519) (lf 1134992877669023772) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 1135002772065714222) (lf 4362592303) (lf 4362592303)) (node (lf 6510288929) (lf 1130534360702631992) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 1044925280483049504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 1098969576328527910) (lf 11208302727)) (node (lf 3154485291) (lf 9297870667660967264284) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1008922873220038740) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 7969822176946659196936) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 87420906365063) (lf 1008895937332641822) (lf 1099005860212703312) (lf 87420906365063)) (node (lf 12282388627) (lf 783713205037154334) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1062934733740933134) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 882783596853854222) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870386419851398) (lf 918839888039215168) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 117659019493462) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 882795697320525860) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9076861015148939018260) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793629) (lf 116559508013140) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 918833288486420532) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138004279394384) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 135247849455648) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1108015258624950304) (lf 1204359)) (node (lf 10773348927598900822020) (lf 900818891184865332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910847266820) (lf 918834387998048310) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6778560549) (lf 1108013062084804712) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 123158389719136) (lf 127550328799280) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 7084360458003596869660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103782) (lf 9002677717688710758412) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12013707411) (lf 11275624574) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 9298059819944828796958) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 1062934734143586324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 747678904554356756) (lf 7986683961) (lf 7986683961))) (node (node (lf 10330573015638220111880) (lf 963882483530252364) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1466539) (lf 9298059827641410191404) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130538757541249062) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 6789149499130388987926) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1044925280483147812) (lf 4630618117)) (node (lf 100617059377319) (lf 105562780975168) (lf 100617059377319) (lf 100617059377319)) (node (lf 179227241136134) (lf 9298113881832055013440) (lf 179227241136134) (lf 179227241136134)) (node (lf 7449927719) (lf 6789068426640514777096) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 878307490923020316) (lf 1044936275599687736) (lf 86321394720907)) (node (lf 61026184060943) (lf 8265006121918684200988) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791060552) (lf 1130538755527983112) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896691) (lf 828739301008605196) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 95668786937902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729173) (lf 85222218137622) (lf 729173) (lf 729173)) (node (lf 2056427) (lf 8560027921910960783380) (lf 2056427) (lf 2056427))) (node (node (lf 85837127537679366701088780) (lf 138549404876924) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559221) (lf 819750798149206062) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 135250333057072) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 9076770944255903072278) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1062939679261327396) (lf 1006706695)) (node (lf 101716168335497) (lf 117657408880726) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 9298167929425630068808) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 972852292208558088) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046286980775231620) (lf 878296495940796446) (lf 8781623064364780814404) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1008892086894460956) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1062934733606715404) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 9003074034455920082956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 107214464335924) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 105564391587904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 10402529312) (lf 1007709) (lf 1007709)) (node (lf 1024097) (lf 9076626827968315326484) (lf 1024097) (lf 1024097))) (node (node (lf 86441664234464075638292494) (lf 783713206245113886) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 107762542051396) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391797) (lf 828753594659684384) (lf 3391797) (lf 3391797)))) (node (node (node (lf 747680011046158471) (lf 3383707) (lf 9002893904764476096550) (lf 747680011046158471)) (node (lf 15772000427) (lf 810740302372831260) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1135024762298269782) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944442740780) (lf 7969876220142187741192) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671497359) (lf 107212987940894) (lf 1108019656671526992) (lf 10671497359)) (node (lf 1482805) (lf 9297969747952281223198) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 81372115107860) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805189939383) (lf 6789140487533087719438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2214780937) (lf 963875884313002048) (lf 2214780937) (lf 2214780937)) (node (lf 101717040857256) (lf 783720901618548780) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 747680004065984534) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 11275468926) (lf 6509830173) (lf 6509830173)) (node (lf 96716463925156082222497824) (lf 8265105214304626065460) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 138005084799056) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 1044936275599491104) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 6789149506826970382372) (lf 1335435)) (node (lf 125905424130181) (lf 1135006071808557108) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111478853765) (lf 963870384271835190) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130537662727225452) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 10939924606) (lf 1099005860212703280) (lf 11476770955)) (node (lf 130303739125901) (lf 8264952078723155656732) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958123) (lf 828739301008474124) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9298077834343338311710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1130537656821645332) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 81369229426708) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330573028833030733832) (lf 1008922875703066708) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 2056363) (lf 954857687458938924) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 138001863180336) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 828744798566744086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1107975676205858852) (lf 9463472261)) (node (lf 127004935774343) (lf 1008916277358231624) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028805) (lf 963875881829974080) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 954852741669879836) (lf 8781623057767711047736) (lf 86321394720901)) (node (lf 61026049777679) (lf 7822320292945868685340) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580936) (lf 85221546655756) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056519836713138) (lf 828739302619283468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 1135002774548742190) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 954862088324022324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729161) (lf 1130531059885998102) (lf 729161) (lf 729161)) (node (lf 1139548161054703836) (lf 9002758786880050085908) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 103914386137229) (lf 774704907478728732) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 864786794422992942) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 101165472284728) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 9003083047152732979222) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 8560262117887677497380) (lf 1543626759)) (node (lf 128105521160357) (lf 756691609286066204) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 954875279644983372) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 738665108900970504) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 878301993499017246) (lf 9076843027138708570180) (lf 25840603750407)) (node (lf 167130062790700) (lf 864783498035593246) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762974726248130400632852) (lf 1098963530625744908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 9002677718788222386190) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 1008906378532012067) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 1008916278968844360) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 138004279394336) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 972858889278717972) (lf 3187075) (lf 3187075))) (node (node (lf 105014031999119) (lf 1008893187614048286) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 7527172400960118521908) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 1107976775717404704) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110510650499207) (lf 89620667826204) (lf 9076843010646034153510) (lf 110510650499207)) (node (lf 1417261) (lf 918826693429919772) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 972852292208951304) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745353871) (lf 98967322124340) (lf 9076897090125446414440) (lf 11745353871)) (node (lf 64325255864357) (lf 8264961087021922041886) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 85222083657748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 8560027918612425900046) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972877321) (lf 1135014321366990912) (lf 5972877321) (lf 5972877321)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 3457291) (lf 972859988789952534) (lf 3457291) (lf 3457291))) (node (node (lf 319523) (lf 864785696119324716) (lf 319523) (lf 319523)) (node (lf 12953567420) (lf 1135006070600597556) (lf 12953567420) (lf 12953567420)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 107757508788256) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p28935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93292ec031082d49262029248a4b718f48d252598f321e928d5d1ab0ffd495e0df8144a49f1ca4829522b839e3f2a127d05500ba48ac925807b0efa1dec3fa8839101e1ef4127832924aa408c9279043068e0d1482e92171f19493e82a924f02fa3e32924c04f2491493e02e924b00f61dec41c87bd049e0ca492a90230fa2493c82e8639234949560ff863d0465093e02e924b00f61dec41c87d10efa1fd4407824f24a945ce3219172a4ab46ec811525389a613cc20b904ca4a30fc47e5424f8c860814126824f04b20abc819924d2085493e321820522e60d34821824f055e40cc926c3f305b9492e0148031005a3ccc82684f3080a1874924c45d0855491e0c78fcaa48b0ac411852438fea203c8dd52418c72141421a51bfa37e219c423864ca47f002c00d862709e210aa91ec4f3027d48ee8a18808a4731c6482d451b8a361efa91bc7f5101d48d627a8317028548ce386905ca46320e43de450f8ebe1ff2286c50f0a1a160a917d193108d483e03a90230c7a01c477d800300020014158920f046207343df87f5101e10d4281850502d648b61a4905ca457414c0c88fcaa4530acc11852278bee1b6a912c61309aa105a28dc7f5101e10ca28cc5190ae2146a911c6b70c4e180a910c4d7082d487e0bc8fcaa43b189c2789196a237101488d521b82ee3f2a90cc02f00563aba90bc6390a1210d290ac8390ef50d5e036809086ab0d541c78356a42700fc08191daa423186c32e518183fa4602907c1ff056208c4070920d8f76482e4318788a413003c0058166a40f002c0b4432784c6118c0494323864e0e1c19152058b82144a901c59b240316ec2ea51ff8b7a17628fec16f1e36062c7fa416f83120654790416b82de005c0b54e4f9c62396c1808e4ea3f711cc25551f9822a04f2372c59b0a8e175236fc6e50bd21b7a8fbc01d017a447a8fac59f0bb11f1643087c4a3e71b243668c36814b12c425480a5020147c6315822c89d713ac2c151ef8b7e079a8f6c0fb004d47ae08a8168909f1fd442751e98ebe211a10ac1fd006a0a4c10a51e7822a050a8f2c13b0641478e35a91e18cc21a3a8efc09d020147762e08582a3b7027406947018d6e1b8237ec6fd0be21c028e8c3e507fd04d609a91d0a3b308148ebc649049d47562ce91848bbb159c2ee51d38b7a17542eec56b0951176e2ee85670bb51fce1c187fb0fe51f9643287e4a3a3169c0e340ff87d603fa0e4c1a90391473e04e80d0a39b06bc0d480d0a333466484b51cb840e09d401351a580ba46928e4d10d0279471e1968232a38b0f8c1fc51c380ba00bc8d251c18eea1d7e3af91bf900e10ca8dec0190c0546ee31e8432a37301a421a51b785d60e828dac04f027d1d9e10286470c0513463de8767101a10da08dc11b0a1a13428cfc447233d46ce2de84aaa363095c323806f049546be048809300d6042a8bfc06b22fd46b68d68a1f0d8e286a8d6c6c90d9a293a3d6c07b0f5a46ae43487768f9f218c3e7481b9072206a8d4c8670f95467e8ca919f00f5469e8c98814a34b10cc8d1c07b2343201c8cfc8670ee946763638d1ea33701ac255482590ca20928ccd09b0e0e42728cbc40508be0114215519583fe1edc40382330de210d28c9c867100d46460fe8214a31f2abc0f88a66a31b01b4046518b839e274a8c4c0730955460e39a9182a30f182c2288414a30b16f42ea51838d72160a8c0c2fd0c1a00e410b517f84e6028c080517d8db21d0a06cc115027d035606a800d01b145ee0d283d7029e07628bcc6d50da2180a0f2c1ab03c91d16285876d0f4d100e2d48744828f1ccc3a187450d6e188430141418282003c0a344018406010c314831504ba08aa04ac403070a1002049c0950016024a8bbc06d01251d8e02784268ec300243b187608f2721943c951758c3a10928b9c205068a096412651718c1a08528b7c4f50a9145b61a6915a85e30bc41d0516b809e050a8b4c11502d9459e202820300a2009a8b2c623092610928b1c5a30b05215e4338856a2c318ac0288428a2bf20e4401515d90d21eb28adc6b70dfd1ed608a804d0636050a3b5c76b0f69029e0d780a6a2b316748a8c47309351e8e8a887a2a2af19241265155840a093a8a9c11502cd454643b883a827304e409a8026a29f09cc16940ff8b8a06ac07f81e6a28306a48a0514d87760ffa8a5c59d09354526400878590c61e128a3c3bd07fd216e0d4913e8f1b216c3c6485390c6214a3efc6b70db51dc63b887dea28b1ccc3a2514390d21ffa415c877105520be3cc883c8f8721b43e1476d8eda20ba89bc1a9226d45062d5913f8776072289ec80310721eca3cfc5ab0f3d44ee3ec88650f3544de2d69136a2731ffc4348848a26f0f240e451358fb2219443751338bca1bea438c76f10e144c632286faa25f081c10483a0a25b09cc155512b8ff21e664368798a25308641df82a48faf21b43eb5127880e10242c151258a46131426f512385d609cc1df83a0a243068c2cc81b88ee71dcc415850aa23f07240e283c102854476171833aa237189c215511990ce1eda3e4c8610f911f1e43b87c6a22f045401351158356079a889c4cb09fd444643b87a2a21f21ec3d4c83f0f5121d643b8874a21b0dcc885c3b707f144261df82a68f3f06a406683c503911dbe3b7879e838f06a40e3447588ea1262883c4790951) (ReplayFast.packedGroup 6 0x704050850c8fff0d1403a87fe909f0174070844d0c620d1403a82051ae21ffc2818435100e219c3ba92651e66045403d80290062413420284f3084e009c2a780d90b3a47da3ffc16d022a499a3dbd21b1cc11e2642684e990721dec03d44b18efa213c3264419909e1df211ac4e90b05038620c805520aa1ffc730806d00de01ac7c690231df607fc31e80e10c7e190482c905d057e142419a84b081c340cc3ff8e610f6e41540708263087219742f4841900d63bec037902300da3e3402a823524e60cd482e4235856218f40ff82350f76218c3c4922a90a3073c0734437856218f40ff869910b2217c43187f510161eec3c58437046a055c07347b7a0661edc82146998cbe1a623dbc4190ffe398402a806d1f1a01bc811922d0f6e219c3e5806b241d1ffe0708441209a112c829924d20a9134643488508963134411a44ad895a15cc258441981c210e482a87ff0832414c225843d1cc24134131804501211e1e43387869007218c42c441981c210e482a8d712066493c1318327243e0244799800f008a00fc8268eaf083218b4321863f0c82408c82c905d03fe0acc91b80691f1a3f2c08581b3100608d43df87f510be1d2434e480386520ddc1bc8167076e03d40e186ed15291066070843920aa197490886050c32416c82b828f09121064401883910aa1cec33b524f9cc241540708441209a49368f79266a49346a416d47ff8ffe49a2923c1ff252d487e0208090a3df187490f44198c3a4134302927f007610623ffc7ff2046410c819863d00d207fc8f78efb0562492411851ef8ffe493473092472046410c81980e108724154927811523de49ec3db88670f96494293dc0692501494e2818436a49f3ccc9279042a45748ac07352478ffe408c034904320663e3491687b710ce1f2c923920f9df60ac4907524781c210e482a87ff204601a482190331f1a48b43db88670f964934730925123de491a928c1031f963abc1f882dd05be0acc14792a120b149368119043206601a4070843920aa01e42208265209a187432e863f0c82416482e82b3238e49263db88670f96483e92882dc8fff483c3ff9052a41f038482a844b087a398494a904c8fff410c3ff8f8d20aa410c0708439241e398412d80910082491e0ba8f32a41f05f482147ff8ffe483c82e521f89e64922907c71120851fa643b87e907051ffe82a8643040a038421c8511069a093412d8e61088241340c4854b09e63cca0f3c77b10721f4492640e183ce415490f920f00de408c035806d1f1a01547e580e102f6414a070d0331df63f2c7c681cf056218f40ff826308c605c479980e1046a0ca419a905d0c8219742f486fa81c31ee43df87bb10d21fd443187ff101e1e2421a80e10a06000c929854aa41f41540f3921f1cc249ec811863d248e483c819524b8a221bf2907c0711df6015492287b710ce1dd403d924b241e414a922c1ff2489491e9238e60a5571adc37c527f8c3a186c93f904ca4f7398403a9247a4363e3290fd24700da3e3490f9042a48f39849239042a4a749ec92952a78bbe10ca94fc77d0fea203c21852438c26136420b522d865649528f7c0410119285e0348a1724a944fe020808a942f490c3df424f87720a920f3c24f1cc2415450b8263253e3e348b99023254e118c2309053209a079c045804125563cca0f3c63d00d235c40428fcb030e3ccc08a922d086a202443487ff03ce3abc01b922520b60c5c8fc837b0286169c89f41e780d235c408190331df60ac48f7837903ce059a953d29f1f1a098c04880411e664a9c82992ab830e3f2a953d1732046098c048803f1d5e0104799800f0c7a01a46b88fcb03664a9c21a880d10721ef4954832906ee0de41db81c314f94aa60349254a54f140c2a6854b02d24a962cd92a38b7e176294fd29f08c6414c0bd8fcaa53f098c04880411e6648de0b88fcaa45b140c282922d02d9079e0b685c307ca079a8f7c63d03fe0ca41a4823520ba1efc91b9240885710142154a17a086285c8f7929ea5431aac82b529f81220104799924f830a3f2a50bd04304b6408c8198a1723df118c9274a17a08635c450b8083243e4a7c7c691ef1f9606140c98f3320a649ec08a854f01b2168488f4a17811a0d8c1b583690082285c512529f80d2487c7c691ef1d5e3f2c0c281931e66414c08a929f250349548e383292502417294fc63d00d21ee43df88690fea1ffc40784350a06152c92984f3006e41328f7c63d00d207fc6b881031f963bec0c2819305623ccc8298231022a1efc3fa880f086a140c2a691eb02da0fa48f7529d88664a6e072920b10154a169428434942f285c51782eb076e0c7294cc60304f61a8416952638ffe21a40349262a52f08c416e91a9a3521eda94ac64304b649ae230926aa5270cac1195283880a012c941527b89e613d493d904ca52314441a4816aa51f0c5c27a86e0a51b11cc25751c783fe471a945c65f0ce94a2628186fc8a2f133c28b5287866a485c942d255246348c44065283892e10a224ac4950922160a940c51102d949fe26c905aa4fb18d4219527b8c26416a93cc05d086549de02e9240a4eb177c8d2527386521bea938c59d093e49be2b985d8908321a442085e2a4db0814126526b8c3a1972934d24f2085499e799926583063f2a931c8092375498600e80d6a38f18ec8e3525f868e)) (q (ReplayFast.packedGroup 6 0x141c62852839f9e1cac7e3528189f2446a935c63f24d549fe2219044a4fb110c7c7527b8b8a078a93bc7151ded49ce7c281cf1f8549a67c481cf1f8d493e2428414a41f4a9c20a486380da218a427c06d109e003c4314edda2724992434d2650c1600ec4249143082d213e0368091109e21a4050825b04c6407c77b902f00c2467c221843b208a410430e842923f616f42a6484f90d2028476e8357241e213c12b8ef7249e411a427c0a10a9a171c25f88152326213c8b99026909f213c6b847b780c21eda933c63304614996305864ca41f0d5c43480a1241e095c2229046a41f0284933920f24ca48e2933c4451dfd4996222884f204e18f490682b103e2491a907c445206d3b76434806d1dba0242798c631223e10ca76ec0a1245201b443181151dba3f1c12b92549dbb3b7412b9045030e3cc276ec0a12452483c0c38edca41b01841588231241a039a926d231255148de242918690d30d5c4349237249a497e12d925486330c6427d52559dd23f0c9018fc4a2fb45f48b9524da46e21a4050924d24a33ba47e7924f80c621de3188876a49b21a47e6872b1f9d48de4339236a49715c42bc84aaa47311147e7523790d20284919c4431f9948b605b80269dbb213c7978edd233e3cb2915c5bf222907162d081c4a453110c222905e90d321a41ab52238c8e486e353824aa41f3bf481290352407018c8cfd1730c7a0ac48bec80f0f7e08c28b8d173223f202c3f884be908b110c4224f378c8e092a79ac4430876413a434c06d0142218c08a819310d2096c0c28f351dba3cdc0318631088a21de219880b0fe221b625f85c70a9921a642288678a961534432c59b23fd211642283f12069218e0b4816d07d221862e29114908b40d477e90250562018431e9246908746142de920e8c7718ec8cf443780c210da41fc1a9223d20e6303864c906f015c3db483380b64912418c4052445209e0349286903f01a4916481983fa45c20b7c18f02dd1fee399917c8373068c0dc41d5834a07520edc1a503b51cf6396873c842707f4109421183fa084210bc1fd042d06ee0d181ba837b068c0de41b5834606d20dbc1a3036d07760d281dc83b306940ec41d7834a075a118c1ff04611d2e397874a8f431fec3d047f5907e209a3cac83f0f291da63fa87688f171fd43c5477d8fea1df23b2c8390ec9203641c880c8137218404d481390c2204a3ecc8650fb11fae43687ea8ebb21b43ae481190da20423f6c8770fd91f8643b87e08fe3218c40c478390d21e0a004c8670011178e42285e28fdf210c2f14565906e15923f6c8310ac91fae41985648993207c26443838fe20e0a3e9c7ed07051dfe3f783828ebb1fac1c142e98fa60ba204dc77f013500263ae80088ecb1d9400447698ed200228f8c06324f947a62a09202a377112c93b51b1840647c28bac2052361085630882148237102408d517380d246ea201c73308051d8e2028762a2cb10148b25161880a45d208ec1ad02391afe39a86be84fb081c13e424b840a092a124c2050491070e0d481c2838b06a40e241cb8352072a116c203045908ae101822a844f080c1134229840608a2123c205048d109e2028426885b1014216466b8e6e19aa3a1c7330e851d0639987408e7f1ccc39f42f584120bd2112c2030449078e0d581e283d306ac0f441e1835607823a3c7330e8d10a62028428884b1014212505580ea4152826c07522e5408e2029160909f018c0348ef281c3009c2f9824a8143038482680692046213c05042ad81d2009a154c2a907120ab2821c56b095d20d62b2838323d220d2427c84f2086465491952198ace483e2b584aaa3ef188c941512387ce448a8f4c83f0fe1093612b806f040a46c432382c5059209328ebc2f702854656037825710a91efe3fa87bea2af0ca4281816ca2570104036808d20b7045406c8027018e16ac829c477093d0936126834107414136070872501420384829905b087e413490e9238a0bb11cc24f505ba0a6038491c80a1243a4134070860b0c62193482b80e0a0b3011422f83568a3718c428d50578c6247a282ac205069a455a819c5790a393f2e10283470c9209227c6c47309513cce2d591f690ab081442a4efb907a208e436882289ef44ac1fb44eb89ee13aa119c1ff04653abe0ff86332525398631891c09ae701d4102834d23ad028605090329ae318c421940a181421c94070485f8a0e10d2403c1ff24511ffe279854a8f6f18cc92241df8c1618bc32640a1a0a6398402e80e1089a18c405087ff2046213c82181df0a0610d440688071072219c3de877524aa0ca41bb921b1f1a144482e870720b60c5c799877b805a01ea0efce6124ce1edc7c6884f20861ffc8118e6101c20284325811503be11a4279804f02860c5c82d877b0e0e41723bdc3492495077e02e80e1089a152c27981df209a00c403d41df80ba038422686310ef61dd441c88670f7a465492a924520ba0ca477d929106ee0de40ef8859876e0ffa3ffce6100ba038422686310142081442790430ffe140c21a880d10721f443db8f8d00ea0d141bc824707de0abc16e48558c92497a3ffc84f208639843db87ff1f19213e39380e081430384325826d0f6e3e341348075040a39846b98d710c62113402e884f08d210143ff85030a8610d440388670eea49947998115009e0364013807b2432) (ReplayFast.packedGroup 6 0x187c820d26d049608ac891822882f73ef487d817b202d3f3e51e815113b53f3613190c89f9318ac1144fc380da022a7c8c72721f93e3e2e0928c9f171c648814f378b8a0792781c44f21e93bfe0228461011d3bf61ac835506562d2a77cc03d0c1a1934424914322ba10548c8847d04fe484a77bc72b21913bce01e8417042e134c8eb4ee98e3e440a771c75d09471f8c19d449d893a15ac2514edd8c7a01a4159917c90ef0b2c42fc64722a90ab608a82ad23d520561658f3689df3b74436423589de08d2332c06710bd0606324916c81cb03943328ee303023bf40bd8ee88303060477980e508c63bfc40a8ef7232a1c34781481581ca060423187271dfd19960728ef300de0604050866520aa3c0c40a8efd08c63bfc256864724da0d1493b48159dd210e482a8f030a0a173431c911f085d19960728ee91de6060421c825b04ae3bfc77b8ef50c620fc443b884b0f9e0b741578d730e2a3c0a14fc3a1013f0a7c332809e8e1f0f841fd46ef806e121425ec4bb102e20548a19193241d12e603191f1056e4a6a21bc11522d50d36175831c81cf0b4c1cb8279004e04742b88579095d0396779818101420d348ca80e51fa6039c231870f1f99039e0318439232a3f4c31c84331012450c7e78ef90e0e3f347e8845f1f92182c79885c70a92134c27a841700763c52072cef3069a465403180a1030210e40728463209a039c405843308621bbc95a850720c9039e03782570c86092c157920b0fe2411407340e581423bcc1a6919504ae018c0378181087210dc22f84ad0c8e45d493682af068a039421984310c621bbc83440e580c620244059143241621440728f911f16000c798860b246e105a21bc34d00c63bcc0c08439086e417c81a86310866202c90580e7055e0adc8ba906281cf21440738f8f039a0d140b5443781423bcc1a6919500c6060421c85cd1e6249421a6c181069a3f1c21b84630e523f3221bcfc70e4e3f3a1a6c0a11de601bc0c08439069a3f0c231864308c2092c157843720aa12b435584b9209e3e3c83088510906495225cc0630b9a1ca4820904924d2120c25e4437830210e47e1846308c2028403184ad0d5612e4827906520c218e42418437086512e635585cd0e52412c82090492482120c25c4fc3869a3bcc91490470e2241a482a8fc2a4530604050843924510d360508ef3030210e412d9229208e3f0c1a6871120d148a6031902b8ba23cc2814c5770b0212aa813d23b23e1409627c842c9f8705e47c8434d869a35cc07f816a813f027c13e485180be214277ccef91f9d3cb64368485233d3be69418713232a3f4a779cf2d1de606047e18efd0872118c77f845f1df2408631e88669f8702840c084391e5a3bcc95d8ee89e5b018c0508181087248a47e18f2d204e118c23090252042173425f8817102a450c8c9843323e210c42ef902b0a461aac208848320513cb67e18063087218c421988091016450c90587f1097e171c2e6902508be4084305854909a6105c001803b01c63cb40e68f8524e549f6355903aa453060421c9203030210e40508fc522e6202c3f89228a293183c04c8037051e02d48a48414a4bf0ac40308099090a039492ac787102a12ea430c3e510c149463879068a46f134c2e38548a30f120c8c352298ba212fa8cfd293097541162e684bea03f45cc25cd1a709713e1603691ea9d5f01947574f758b7a1b92628c729205d2b864238a25a32645ca433d173109f464c42392649087167424c450f8cc220c20c0c18110ce01bc4278ee30a1e095c42148778c9a4994304872b1df23c0490e8efc90873bdc0bc8ee88303219c037818104b6143a0c0c86700de0604287c093012200fc0854437a34e12ea0c0c0a1109e10dc433850f04ae028402f818124a205e443b9046830349ec0508ae110862c4c62881cf03023f32436c037246d143e037886d0122011401f850e90db3e4431880630866202c3f8825710da4ada433c8671de6213c771843722e6202c3f88ee9014205ec9144867909e219c7c28fc302f6409490c91ff0a99219e050884f086e219c80f8a2522e6202c3f8886d1ee9407e13192b3208a098c80f817924bd4116031919f255e40ba57dc15502a22bea433c437109e41147718a25208a219c7795233a2721042433ceff0142213c21b86331dc6219c04191731016464c3f8884709764994326847d25723be2914c86d1df9411642784372566289421b884f01424acc02f9255039e49ec1338b1302aa285c57d902706e218c4582843303f6447a570c0a1108641140bc8c50944b28949588b5d02a22b82512cb5d02aa2d1a433ca3d02aa0544512484587d207a240ec0450c3a10a221bc8670142207421b84431df9207679a804500de024412d92288f17190432e4437908a0284427922904c6024c79a861d24fa4a9c08591f708864094830843720c618fc32e44bd81ce12f43c5881c908b028493f8845246528964ed92b114494afe1dd81c6a57b1a9c2564f759eea3e3c7c292bb8b9a45c295cc60508514ade7c78f890e563e4295acf8f0a0a3e4a959cf8500c2467c7c352b187d20782957c32b142d4ab6176811ca54f110c81a52a184b601bc04752978c824aaa74cd23b0869143e74c8f911f1618c403180370a1e48da949c7f110014a1e2df81e2a08b3f342838f7498a33e247e390450b9a))) (q (q (ReplayFast.packedGroup 6 0x440415b80651d1e015c0f3923a8d371a6c2f0869ca4770194747807b032a062487d8f6f23de48de22090e0a453185c20a520f8c2a085a8eec617249d46be31a918b80564692895c191202d412e0328e8f031e405a7c8c72921f53bde30e845d0cb92e262cf91449667060c80b4a798c8619723c0c0651d1e12f622390f4854310e432e417b861e0a82032c4bd007e05ec03290c90f0218c431e90fd2102118c13189fd80de02423c0c4bd007e05ec03290c9214a1e0487e8463064e098c081809106ae3c2c80b806f1f7a073c90690808f034294895878100de01ac8408f0b0f6e446442389fc8f0312f401f8065219242943c08091011a095c081908121ea3c2c22292028f0344ac0bd843908be43d487083231dee477442344bd897a019486482572102429413190fd0c6609748358ed9006a0a2c40c915d109244ac4fe44bda1ea05ec25e804508be46ba25ed0a51db229e47de90e1006e121425e8b331e16026402f878100de420421d925e8f0329e47de8ed9214a487c0488f6f0086044c83581fd051600243c080b4966729e47de806b243e405c0b88f6e897b10e403384bc94f33b640bd8a7920b24384599843908c643d479690fc96673b640bd8a7920b243848528357008641ac154828b21ea121424e8b3494f3019486490a504ba098c12b906b21fa4204306863323ae457442489fda1ea0c8e222864c80cb05ec8528f9108c643d459980651db227f4130832320d60aa47de828b231a2804022843b21c127f6032904b17110c8e0a490a500ca3b645998f9106b2098412d906b055242041aa828b065627f2032cb3302f63e44231803f231a3ef403290e123de05d47b740659f2200fc53c826120d600f430b8b3302f6118c950908106460194886c7b922ba0da410b4a79966629e40bd8f9108c6023c1ab806b1f7a405c785928723152cce53c817b1f22118c1ac90a51666412c5c4803f02060d5c7859287202e02547de83f1039e2b7a825cf9102f647bc82c8f6f02ea3ef25c4ced921ea05ec7c8846321c21274242843b16b12cce87a8f91214a098412d906b21022ccc78581031db20aa480b828b07e2412c870849d090a2e241b1836916f62e0c1f0910ca0973e440bd91ef241d2cce19190a500c20ac480b83f1248d29e60bd8f9108c60c8c8528a791e162ccc8259016a44312145ac504ba0963e440bd846314f2042c01f835702f23ef2825cf9102f6118c0498f9102f6118c53c8f0b214a0c8c599c25b2102018492287bd101a494c2a64a7982f63e44231806b14f200fc081808c94f33b64035817b1f22118c85290172096487c7b78a79036641ac154828b05fa29cc59983c10385412e76c90f502f63e4423190a504c241ac2a7828b006a134c90791ef21c210ec825520fa02e06147b74a79a02e3b647b781b31f220d640bd8e271c46010c827861f22da08ac11490811f7a0d541df832b038629e2428d01710a23ef2823d0470829477651290809def11442778ed9007e4994423919300de10cc0318f0b02063bda191cf9121ea0c8c31e9080864705ec231862d06b2389c711806f252a096c82790e1243e48448358f6f06460bf421d8b3aa3af00d41459190a2eb00ec17e8216a2db118c021826106ad0196032832b046544ae0bd860b0c12438490e91029def3be4045825320d51156314822a82f7115487d8ef721ea388c713817b20d6413c84090fb2576405a827c261008601bc8224ee98c3e08a25c9cee921f5115687e817b20d643ec38f91030e561004864417b88aa43ec852817b209e040c87a8ed9006a0a2c2218b9308c243f43068819223f18c48244b93a1f6115482790f502f6040c10582a9214a3b641458443202e17340358045080a2e4c4918b951f7a061c7b782ad23d244ac213504fa1ea3c2c0bd90fb209e173480b504f80c6447c8b6904f21f945b687d84591e61413e02290fb214a187440e842b0b4646142219203209e2d7a8b5c4cb23b9447e21c84611e6243f25c9c14921f61464283844317253f362d1905c9e0715c42ea417b82f6438422a90fb1f9a3c0c76c81031e16405c88f81932191455e01e861724420bf4402876b042d447e87090fb21ea113c036911f2102413412b84650121447e90190a4a0c7098c0484f03a14a00f430b828b23221ecc8af8f03082a121487a4f039e0643ea7e6d0fb00823dbc0c3901688ab43ec852906320d611540148045008200fc8708f6f1db210f426b828b2095115687d84551def110c87a4455a1f605ec831845521fa41ac77b8617223e438277bc45521fa41ac0369157223e3bdc8708115007a3dbc91088050ed6085c17e8fcd0115455e22a90fd20d60bdc036808b011a096c230908121c200f410b9123944a1eaa77bc06d1dee1ee4404808b04b64204034863d2552455c21a4ef780da450c8918ef721c1448e01e841709a6135c0a18f6ea23f01b477bc461011911568358455223e3bda22ad0a500520114020803f21c23dbc76c84d70516115288fc60d089218c47e1825721024196570864ca08f450c823506382f643ec021906321fa1cac864825d1f85418e87d8261202e43d42e685db13e5115622a904aa0c301841588633248d0a861508224a0bf18343264a3d8a0e28f282ac507088610d2827c25b2101412e30b9191227a105a824d15d208f212432650458c86) (ReplayFast.packedGroup 6 0x43d618b86de945f41ac51785a1184d438656280c5094943260f589c703e628fc852c5a123fd28be840906b10ee28bc0f889daa1030ee41e2906ba31e07d40f58b04a0970ef47b7501fa3061b8280bc12703713ef689a83069f230e441534f8b8276071a290c40d0a42436a7b7c3e307fd139e27385829e17168495f4ed982aa0cea747c2e30fd1389e17d829a9c4316ec7104e25825e06f2711c59b0bad38862a085d6972703d41694b338086024243bc0c503911f260dc87c18f321e4232cc3e106da442a2efc04d0449129e11b82cc894b168442d42fd8b42072215cc61723ad070630f8043045102ce038911680cb19643e080b303ce01947478e271c46129c25281c1005200bc018802d20d643847b7861f09d610aa0e0c1c100ca3a3c87a84470f9201ea0e0c1e7016619640328e8f21ea111c25284a70f921f0415c8e271c461ddc3ba914322ba464c8b984332102177c102807304aa0964852906b2192475c017869d2322085c76c910304fe0bf404e8f6f008e4a04870841508fa035c0e091270b06046401346598f921f0415c80b300ca3a3c21c8659080a117487d88770eee1dd48ae919322e610cc21890810bbe141c102807304aa09647de90a520d643248eb802f042e3b6417e809d0096445c7b7487788721f240328e8f00f61f0432c845d21f60194747924f032a432241bc071022a459a32cc0651d1e438401887c10572196421c87c90166079c71184a7094a43d403d91a50eee177c31e914322ba105420b908108fa1214269825504b23b6483590c9013a464410b869d22ea09fc17b91031ede1b8402391830382035a419c7ad23ad1f26032805d1d1d1f060328e8f00ba019474787c9005200c4870802d1ede00ac76c87c120d618ac87e8837062620cc2798b92906f1f04835862b21fa43243909103063613e4419c2f9019b08b406681408f93019474790fd089a18c48e087c8902b01cc43b47c980ca01ec74747c180ca3a3c87e8781889a18c48e1477f8b860792160c63300b6499c11982e307aa0b043e4877e897b18cc82f42b9857241ac0f380b3057a420431e878100ca470c74742b980ca3a3c25e80651d1e1f047b7802d03ce02cc15e82b88f831f0487e804d2482412c86447d18a060ca494247c18f822ccc7b747c1858a3e2a15ec07310290a763f480e38faa0c1a059c0e300ca3a3c05990e100620a7415cd25b2101038e0328e8f246e02ce3e8829d210201947478f0b00ae388471280b31f2243ec8f790fd01c641ac01788330c1a00bc31980570eee1dd48ae91191032085c41b926704660b8c1d582b9057a1fa43e0829881c70a7484087d1009e3e4487d91ef21fa18cc27980651d1e3c2c02b862b05f210ac23e843921ea45cc40591a5203e482c00180e303e6405a7c8c06522563a3a059c7d1009e3e4487e921b2502440c059871f21f502ce7c890fd0fa2013c90d9281220618240328e8f1e160264015805709e610ac213862b08fa41ac0598777106502ce0328e8f00561e0c8ae80b3042e06c491dc2f70281486e14e908100ca3a3c785843924ee462e51287749f230194747802b0fa20a7484091ef21f618f422591a48fa31f447b74ef38c5649a2419d25f00f51f460328e8f005a0a748408f0b00ae18f485292450f7a485492844e98f7a10e427446bb809a49022b2c6171de512c62e1911489031aec17a4341808e495a162c04d0c520c6c11542b58096109a14ecf0b214a0a7416282b4861718348eb42f98c56014421642c58c961ad215ac0651d1e015c7108e2521fa196c32b825504b243d483590c9005e0fcc91d87770eea1de48a1915d23261f3c3f8869d05be0b74881828105160a2415a8ed9058a43842298617082e085c20a82f9090211fc3f98431097e16bc2628564858b012c21584f11f210a7678590a5053a43f487a82c521920194747805700ca3a3c223924f068201ea162c0651d1e015c1f982c506150d063bc87f1097e174480b430b80ca3a3c0f386471c4e388c12582af05ba1f4490a923b005200bc419429d83ce191c14e921b00ca3a3c162c07502fa3ef214ec0651d1e079c32380571c4e388c864829d049249b416482c5002e002c187906b06820e8418582f50bd208aa14ed0c903ce1a9c14e43438f9e0b6a1a0c0651d1e015c187906b02f6462c76c430f8c621134187429d86820d0c0f3864700ca3a3c02b824b002a002c2268631053a41ac187c02f0c1a12c214ece271c460c3c8c58ed902f60a728c5c63100ca3a3c226918a861f0894114830f0bce4a0e13e83a08cd319a413e527f8bee179c3705277805649ce02b807aa4d3014421544b1896201ea92fc45b21e92cce0328b331d1d079e0f386ae853b0a741d051db89e61d8a5c9c4f91725440631791be90a3185c20a919108fa09fc8ed41e78f02440485281e71dba42020f3c85121c2440431a80651d1e079c7138e2300e649548e1906aa4ab01444035045809e4a02428d1010c6a01947478031234920ce835880784aa41123c3c637100d079e852910100ca3a3c78582b703ce432492a91190f0e20cc840904d10a149560f390c9249e019474780570eea49463c0807aa49f01947478029005e00b48358f6f2483097c30f920f862608aa0f3c0651d1e079c018802d21c23dbc8f7819521f520ce31b88328d3b0bfc90741e7a14a)) (q (ReplayFast.packedGroup 6 0x2842438b3499d30a3c1c5839d055616040d6856f035e459c25092fd16690a86147807925ea0e2c1ce82ab05420af408489e485430a8410f8255261a1de43f880a1090e111c25d42a18542095412c8d6c85434bd431f828f043e0044009838b073a0aac1c982bd049633a430f82a10bee4a62674c2bd00f20e2c1ce82ab0b0215bc24f81090142121c50142a1857a18fc00981ad035e459c30f8767263233a46dd84890542452298cc3990afa215411386bea62f13641808b7ca62b45743e6531389124c4659a808314050d0e1a187aea61f332c30792fd08294c3601492f9031233e402784411add4c2e24380a0a5f7190c12551a985b646a411852f788b6375a20cc07b0832499210fc21f25eb16042bb84a8924f249c97a8cd6924f0a2c1478d76843f0e2c1ce82ab0b0215bc10f8dad198a4bdc24f8d690526249c2438da0a5ef33146d6838b073a0aac2c081ad0ade06bc10191671252009c2508d9d0912183c01b889325ee262420a8089100a32443be92f8a5ef10fc2208da904c2324210fc21f205124a60d681af1251087e97d838b073a0aac97b85810ade127c0d681af043e0a3c49392fd090e10148b38d85004e028431e80690bda085421487ab261310e43af421f835a06bc0d5930919820a3449392fd080a009c2ff85ed0bea17ec47c84290d4e087c0448100a613333c0d681af0356080c8b3802719964bf421d890913121a9c32d8101011211a2983c089260b196c23449298452080c2f58026924f06b40d789271252009a97ed2fd090e120c66552fd999e12246eb52fb87160e7415592f7035a06bc6c692fd004e4bec6f0863d19ae080c6bb828b11f200d42f69305085210e444291a5011232a2982c5810ade127a97dc38b073a0aac1018d7719ae0a2c2c0856f0816128497d8926a5ff022413452fd87160e7415592f719ae16042b784050942378497f92fd1aed4bfe6c6863d080a378401b85eb04524bfc7058261195211048d252ff9b1a01a431e84051bc210fc30592ff101a10ca97fc63d109a0c8c6f852f78b0206b42b781af040a009c20285eb09424bdc66b8de1006e4bfc6bb822904a6095465493039c16115c980c63123494bfe2028de125fb0a2c49492fb890a37c297cc05d00f54bde2b78581080a128497b856f0b021014250828d12524be46658483199d4be620292f8a5ef17ac20292f7051e24a497cc489090e375a97bc1ad0352332c660860f045209441298255198e31f4669803108ae18c432688492286105c2698189027e32e297ac28d1981075e0a881d68ff716941e187fa844f0c5411352f3816206ea10fc65b04d2080c013821f0c0519ee33d86810c05199e39b86670b054bc6103820505994bbe2c69016a5db44dc02392c8a5d7056c0b08026a5d3132c2a184fca5cf0c6c23f52e584f20b4a971c405080e1262970c67f0cf2180a96fc6d30dae180a96ec3e90b86058c0f252db8be2179437052d987d2057c0f050338b8240cc25952d78b6216cc5874e81a19a11047404237846e0b42835c0f3095907e60fc8b1503e64b5c852906aa5af07c461352c98b5a4b2296ac38925a14b3e1d382d7259d4b4e2d683c90e854a062d6928088ff18a411642d58abe11fc26e42d185aa0e4416852d181f21a9c16952cf84de0a62966c68509314b2e2d085d8a5930f240e352c78ea6316a962c6c90d9a313262bd2c318ae1d3462c52c38ea21d5c62d42498c9209225afcb5f0ea22d8a960c4cf02394aee1de9144a4af16e41ef86f324ad4ae60398246a56f18941144ee385020c0a5cac34500ea454a0fccb151dc607e40f58ac483f32c5477181f9172a4adc2cf81eb0e9a2b0a95bc1f9162a47fc5ca525782ae443e3a5910f03b93b8e0fc8b15214a2e525e0c6f11f812e560f99257172a31645e0874d18ad2f061dd8c5907be1cbc0d285ad0e863dbc04a83ff038e2f041ac831707c209bc5f18c0b07561bb40a782e31dc5495e0f581f3158144d63f287d2860b44d41824b15962a495c58b4871a50a21c40de43fd87760ff295ac37301294ace31486250e8d4abe1de92a18d0a100a8a0c0c722812c569508b15254f167c8ff4563860e1f543ee87e90fea158c26f52a18ea22c62943c52f09bd4a1633885950e794a061e49144960b11cc24c4aa58cda4512533c6a701f212ba517c4c50a46142a4edc5bb0bb103b623d80ec83f328bc58281f90eb22c5a0fccb05145e0f1c5528b1503f2299c87089da8cfb1a0c33e8602960b28bc58c8b050ea22c52582ca2f160a0ee49408aa5162d4a065179256a4d30dc41fc52678b5a497e1dc8a7ca4af1d3458c521ba43630a2928c3c71549493e06080b9004d03b607680a6a10f15cc24f50858c4610aa75bd0851d6e121484352418192043a91bc0a9021d486e3a68c2aa4171f943d351c38c8e09228c1c3c52305470635382cea31f1e8441451838b4221da8bac625045544ae1dc83fea22f086418f510387723dba870c0c5226d43263a68a4098131bb460450818d8e1b245f04aa58b3e29f63439144945f07c40f581f3210243245178a7d1582031404a83ff0722440a53ed0e1012a0ffc1c883e12206031404a85b907be2a940a78a7d0fce1ea40ee80db221748648ff4a7d86b229f41b98a990dda4472881c10b021e0a940358b3384ba2cca87ec68901920aaa87dc6ed0675) (ReplayFast.packedGroup 6 0x2846df804304ba24a2209c261011237b421f81f8824706bc0d592f50246088635381008247361466780ab00a60e740d6838b072606bc1668ceb0562222c444802700860a94050828b13f102d612a82bc800f10ec01b84bb0dde205c0038783016902ae02980090d3a17bc2c081ad035215bc0d78cd3194a37b4015844700ba3314110828b1aea080c8b3849b08d2377455e8987131202ac013804d1a26048c3bb807a8247450c3b08123082508866698ca51bda33142238581035a06a42b781af18f635d41019167093611a455e8b911312009c02682211a26049c5ef4c7b80ba111c0158c7a998b0174223802b035a06bc2428ddd22ce35d463dd27510652e660fc8d52970707e465f4b7b81f227aa59ac6ab00112a2e0d681a9009a0c4c09e4a898c6a469253fc02f005633024dfc04d25cd249e0fc8d5c8d3b1a7449384451939249e226869c900b1e1422b92f68f0b32742288c988ed713c438c8cb08d3b1a743c2876a8f670d14136478580564c022fbc5f70d1d1dae0d681af0ed618c402e91671996106601884188ed71e04660469d8d3a326463e8f2d193912e60fc8c888133026425c470180c64a7234ecc7d00a606b40d79167191619de306911f06150b0602791f885230a4432386451b290a4671586491b21089e02e843483df06b40d4804d027d0686330876680a7014c33b87251b51014e33b8da90342014c0f78c9108b636820f7c0451b3a11446d040538cee36a40d08227005233142c081a90ade014c0228043008236746b48cff1b42126c4368485100a1dac10b812714fe021c55e40538cee36a40d0822703de00a46d28c9100ba01ec39380531b31089e305860d1b3a01446b440538eee45748a180290e1a36dc11382911b3a014c0268cff248636c435b83150dc1014e01481a91ad20b040294291805201440278d6919fe085c17b83010e0236c2113d15d228600a426984171b3a01446b48927042d07be0d080290cee36a466280090356181431186250c4236746b48db103de324402984570522134c20b88050efa1dac34e8d9900f6016c02c8226852336a464884571ad206a414887b3058348ec10b4291a2be47746d041ef9b6235a46ce838b0ade0e642be804119fe140419284d906022cfc0418a1a8343369433b8da918f633140d681a1035e36840f78027040608142f68d691af600d430686330f0a11143268849108e21348ae9119242a464410b8291050e249c8cb8c91235e49dc160492789e613c467f83011b611e166d08cc51b3a130622884ee83df368433b8da9198a16040d4856f035610146ce849b090a22f4474886d10021fc424284511a9a07bc2604677801217be2c0857709431aac254430f8bde1a3a113cd2b172a35ea10fc63d088e469210ec61d08ba29e2004c21f001236b4662821d1b3a089c0288d69052601146488029042a1ebc3d98785242a0c3c6d48da1090e116c05a800700f50c3e028804f08ba33146d68d69052633fc1c5839d055616042b78399093e36848b0848709e236c4192830116f5089e0228c91009e33fc0c58da4843b00246628dad043e08741498d69009a33fc0218c910306353210ec56f0b02102c2508009198a36b4244821f07160e741558227009a0c3c5bd821d16690c3e6828cfe844f15bc2c0840b094200246628dad0912087c014838b073a0aac1138c911ad2122430782150f66457c20a84531b41089e0d48a8b008233fc0d98d4c801300241c5839d0556087c1878de1044e32a402189270ade16042508cd71be21214988422780120e2c1ce82ab043e0c3c6f08cd7005226fc6bb804d2606378433b8de1137e35dc30f8d1725f21ddc3ba91432326490c70e91731b1a095411381891b9526fe15c87b322be19dc8ee8df08cef114c6f8430f808a013c6548d1703063582004c38b073a0aac10f92f500120c3c14785810ade19dc24f8c9d0543121c1504677861e0a3c0d48045008219dc6848d53036626fc0418a728cef15bc2c0804509420a3c989430f805216041c5856f073231f4022804300821284665892719820c3c669863f0cee4bf454484632422098c663831d06d22dea544ccb9199615bc2be8cd109fa135c5cc467799723304665838b0ade0e642be8cdf064a140498b430f90321ecc8af9187199d04868cf84148013002410f8121088e333a090c02900ba01ec3bb914322ba0c3c660861102410c3e01481ad035e459c9874121924e464466040098b0215bc24f8009051e01e410f838b073a0aac09082a1821e280a090c05d090e4bf46f68051061e0282004c28f043e00a41c5839d055616040d4856f07320a8410581fd0c22475c3d58677093e01744198441088e375c6fa804f064a34341808a8916f602b409080088cef18448eb87af0f9e214c5c1828f0cee1d6416f4b838c2200a497e804f170610e402e88329707121c23e916109e234340c58de885430a3c10f838b073a0aac2c081ad0ade06bc1508ce92292459c026861f043a097c250929925fa0e2c2b79145170534160d4812715152e0e0d48a8b16f6049c5bd83930732341436e835f0d6e0d445c152998ade1604250838b035215f43a3850125fa2dec5458b9b17321b3c0978d1ca2930a3c1c5839d055616042b7930b093e028432d8447172135b68d5807a99d30a3c1c5839d055616042b78ce9093e)))) (q (q (q (ReplayFast.packedGroup 6 0x234e2348b989117014c8148071111600ac0168a7f197a32e40be8a8b198d222e029902900e6234c445925b1b11234e318844d2349143e2878e129117111c6f648559b0a0ac467547ad80921eb2147c04f051d041e0238106906b222c6f647ad8c4a0a8c114421f8206014a0f7c00b007e014a043c1ad035e021a0e9c06b205107460e881d3106900260048df083cf110421940098b0215dc00484aa816b1eb48c84009816a35dc0048cd7073a0e2c15388d3020632a40178d6103de06b40d781ab088e07e410f805d00f636343ba820500e6464c013804b008e11a468b81891b96413412c8d41057a215490b81e6843f002466b839d016a0e2c153821f11a716040d4856f035e0354067804b0931087e05a8d770012335c0818ca9005e087a0f7c1a90ade06bc00992e301ad02d60048cd70b0206b42b781af009202d46c681ef11a6459c6f08499239a40a40818ca90062496a469c9231a82234c6d649238b0215dc255806b195205dc6b048d383de02d46c68071240633ba0f7c92303de10e40048cd700920e2c1cc84450876110c7058de11c02098430f8ee9103a47bc91f822b01920c9c19041ef835a06bc46940b5835a06bc05a81ef195201bc469d167087637820f7c447016b16042bb91890b0215dc255800919ae06bc024856f0b0206b48b38499239a15dc0d581031ac207e423480b5095100260f78cef015200246c6807300a5002646980091247111c65448d3801232a402d802b231601ea004c1ef19de02a400448a98b72076a004c06b0011207e0d481ab16a62a0c0f68ae48f07277c0f589cc8ddf2d4c34ec75316e519de2958a330ea6296a295c7510eb628da277c1eb11c10b6629581511a750a862228f30851f06b40d4923c84630e2c1c9823113e60ffc3ad89e8846315dc2b785d8842b111c8d7412380a60e741c58c9103de32040398071191a321c091823105560a8410a825f192a207c14787ba842b32441c5839d04620aac6548c7d191608543d7828f8f9e31f4654828f0b020e2c2b782df193a127c8a284870eb22e6a150cc9107160e7411882ab195231f4147810f13c908c62f7812284430acc92487868247014c0f78c8100e6323431e8071190e31f46488019194a048c1598cad193a111441384ef196a326432282210cc220c4658860920c9088664e8c9118fa16041ce838b0ade0aac654849f051e0a82091cc8100e63244652812304d632040398c8d00aa18f411887bb0f9e088465487b922ba0c2c645862500e2321c00582d904fe08b41898c8302e2322216ccc8100e6323402a863d2351048e0398c8d00aa18f411887bb0f9e0884654800b035206ac09182d90d3a03c44e9867713791a760d481ab15ba29d433bc1ed1911088614782da824709fc09141ef81b640a2091c28b256e322a055c03d0c2e1bbc15c40878bd617b4013405380124bd404380530d5637b2029c0ab0246081411080871bae06b40d7864b0cee014c0218027087e06b40d481ab1152234c482846503de242c2a18169121a054469b41ef89a604a40f78d0c80a7021c667805302464bd433b864704960abc05580a106161ebc3e7869c8cef02ac09182050442021c6eb860b199e014c12980a123ae4574424843f028b18c493240878156048c102822100a6021c0a2825b04a619dc6ee8d75090a00dc1458617232210ec377d13d082919de2228f2d0cee35ba250c30b0c1a41220a2c12324464bd2043c12325ea021c15e9028810f02ac09182050442332c0d5825b04ae094c6698cc7198211440a280871705051601e860b08a206b40d48631064621248a1915d082e085c8c084d305ee051465c4007890a001a209cced05623622110c1ad035e10140228026824716042bb84ab08260e2c1ce86ef054a048c0558053001216042b784a125ea2cd43c1849b04421114445c43b1bb908860d481ab0442222c0fc88d7010648846a948d79472271c0588a009117021c04289bd13da02c44f24221835a06bc11080268f0706b40d78045004e222c110c8d704420a2c3c18089110908860d781ab044206a40d580891a92229c0f588d091af06ac0fc892305163522445c38b073210e42228443210a35d46fd84f109e60a2c7098d13064a0c0448e44a18b0215dc6618cc111161284669488b888a12f657084bc8827048c0298009080a104c6658cc3087618f476e8cdb0d56219c6694413a0520e7400485810ade101424d812301560e4c8e084050b0215dc0d781ab020212a435584131b0237746a98069088a40aa209c4850876104a377c5810aee12ac09181af035a459c2c0856f0936080c0558043004e014c00481a903561bbc6658cc30876235c65f81f90112222a478c8c703d623c246bc63d00d206bc0d58101055e45f2377c1af035a080c021802722ce189437788d691f71a9c25448d7808606a46a988d704ba08ac1898d09036622a246bcd53071606a41c981ab07f236ec1f888e3115b07ac45b46ef890a10ec4498413931202244844123824602ac0d681a9035e06ac6ab86ef0406459c02180271bae104c445c8a903d6234a209c1ab08251bbe66780ab00a60e740d6838b035206bc0d582a501420a2c377888b004e235c0f588ac911706a40d588d503d622aa3c1c1ad035e23e447d80268ddf06a402080831a1a06cc539469d85b60b7413f828b07e6) (ReplayFast.packedGroup 6 0x3242634c53718d1363632d86b2941f1d345074d898d6e44cc36d4d858de23b626c0c4cb0a0213fc2a191f69af7133c2c14d7786c61bc48614b898db22e226bac7a71adf1e4c0cc4ccf863a18a41904a3385d628ca648cc911881157e08f92c889b716dc2928cce891714d420684db0abe122a6b0c26704da01bc8aa4d5d808204fa6abc5a90d0a1d1a5cccb9905313506035808a9a7b170c0f44d3b956e34de3a98ad69a4f1d4c5974d1797161d4c5d24d138ea62f32684c5931a113436241888a9a1304a429b84e29a0b168c24c419780f2065a677c3d507ba308a14acb990529330e3d08cc299db0f6c1ee8b2e89fb15ec2b684fc99d705240cc45778de213142db85768f831f040cf4cdb8b26336a674d1df0016473a672d2c9062e4b4a66fc5930752336e09481b88d531aa493682cc99af04a48924cd38026009409f43bf877e1b5c3458740998b33143d34cd1876a4482335c67d0cd6180a667c4c50aed332e3758c1c998f0bac1a74cc58f260672661c8730e7933063a68bcc8bdf17bc1524cbf9faa3bac15f8fea997b00fc0454cb980da059a65ac6db064932c632086fa995b463c8924ca98fc21e5a652c06d02d93286373874a993b208c3c84c9980de49b242fc06f10bd325618982a499231d4c63c4c8d829e0cea51cc5a71471322e2dc917a991301d48194c87a4961452641c2190551320634482a898fb449c0a341d58f4a075263dc48921512f7e2b3908697370e3c18e437f81fa47b215dc37f05760ce25ccc7c50f392e460998137004d2e261e091e4970713644344b3582aa066256ecc1d02a22bfa335c4790cd50bb61768026957b1eb41924a8b87a20f3457f4a7f843209a253ac4070951088e11182a894e7012c2164a3d814609f251cc13b039517562d385d494670fa41d04a0f8eb2310a41ac3c1106921060ab85b703b11b163628840941b1a7c35186029403082c13649f98782071a4f8c5c1095d27b613982a693cf1a843528602819b011c066433f887e0cfa2aac63310710b562aa82d493af161c9434987888a4402191c631064518560068f328247185409141e780ba079a493c1f725dd075e2db81d691f70eb480b42e9877e445a100c03523b901860309244834f0804174409b834e026a3a2c3b10e89123e1da848e911700f491448778076490a42ac3b32509213e1e28876906b169c7c541818a2206020bdc04902f5207e03392168d3318d415b8698889f18942274291861a0a4210fc627043d20760288fc8900b0ef45c441c184c207023dfc46110391e1602891b08e8b165c97944f78b2e13dc979471b83924bb406945d5838e072404e81388b23164409483b50371173624c849d0af202a4280811f036916ae11c826704ca1aac03582d08afb058c95845778e8a07622b2c391070a0a9a25cc5b702a20762259c5c5094f03dc88a449387ce129a247c5990375120603991d888b316ac0e4444f80920a8c1164413891e124c2c143418c42068219fc6310062182c29b852d1d32105a19ec33f06fa0cf216cc047037e49841a04291822e1202118d14322ba159210fc04f2049085e2d1847322d507be036916883a707ac0f989cc82470c0410b408180e20402004c88b01020a4464e81ef1902074c65081230012329422c846b00c618c48fb8433109e32620f7c291010207bc0e98ca100e2321c0398c8d0c7a15dc2be851500aa324464e84431dba41544138cad101e32d43df864525520ca48ad871b196107be0e982910102328409185770ade06ac64e8c890baa17340f78c99089e07e4236821f01020a44644838b07260ffc40f421f8356328464c844f0cb607e20f7c1ad035206bc0d584050096009c46281eb11dd0206040902900d6087a040c00903de02044c38052810308c40e985770afa01bc040806b00da14541c9839d059a06ac4f389d313e205443c28d2a8463074c1ce8577072615f4118805300de01ac03682cd0a2a12cc16c84131b5234ac6d284b91479104e0e9823100a60e4c037839d00d60b3416c84b30aee15f403685150356104c25c8fcf0f0b349c1588ce48973111442a42d98aee15f403685150356283450782d913ad12ce118805300121aac259423183de261c00441d3852200240d58231100a074c09191f70f0a12e20e9c1d3106a16042bb88fa906b06ac2c08577035e12ac10f8100900b222c1488ca5046200242c08577233606ac02991f7106a249a3b5c069100908c6148823111163294091800908d2188c02584970ed610b2118c9ed00a601fc040823093db00242c08577007e261c4e3c1030955215642a8da0938300f430b9190896716042bb806b0965261e0d481af019e17be34480d0852300242f7829091a7006c8de488b8b0215dc25486ab0011201631e917c8a1f04b409489c0852301e4004888b052210e48fb88050522222c004843923ee37742298dec8523234c445829100f206ac2348926852300240d681a9035e1014311804b092e47dc21680d704fe0a8c6ba802f130e3624102802700aa01cc03a807b19da34f43bb877522ba464c8c891f1242e18547078e170522143a4c3c02f00f2016c03d877722ba464430a8e1309e211aa494c12d042d248e319864c91a7222c03c800903564c040148031005e00b4491849711a5248e0d481af01ae0a8c6b78cf90c4647dc21684f308d5)) (q (ReplayFast.packedGroup 6 0x1c9c6de860b0646370a6c3c7370e6a080c202862b0c0619146c3534d8e2a365a6c3cd870e561c4c6ea4d879b0e371c6ea921d0e0e37426c3c7211b0e1c547044d87a43a1c5471741df83be1c9c6e741df8c62077c32686091b0e3b746c14d879dba35fc6c9872b243a361a9a5cddf0882329a9a4c60b0c1237929a3c3bd0e854d161469190a68701bc0218253011d4c568c8931505bd4d061dd81c2a67f18fc3238268a67b10ec241860f0866000420a41078082041a99dc129058e336a99cc59d23fd4cde0f281f8a66b16fc1f281e4a667053c8bd835d1ae9458e23991629beb0c546fa533180da487a997c3292551031e063849ca65b01ac046532b805601ea994c05b00f546e631e91b8a64f10f485451e5877647926eec0171bb94c960db9323905e174a990c3bd0e813bee2c385af224a3bec2e951138b361504889525991f6496425c46af8ca21aba98fc07325f54c2e1ef81dc867f017419f42a180c60a8230ac1a90c294bc60f8930a824700e40914927875a249a1cec39d001219b41c582aa81cf4bc407341d1834a0742428c03d10a13bf60a48efc855b01c4156463b80d218ea27bc3b109ed4c762f5865ca63711a42a742f3835a0bca934d2690f494c6607b810ca62f07cc0fb88a4a627035c00e813ea6230ec40dd4015802a002c06b40e1840a03822d8c5b10b6616bc595530f8c4e10b2986c5b10b66278a985c3d109714c0e2e0851493eb27d43a689f694e7012c214466b892e29ca13bc60304ee19aa980c47b09554bf61c78385063d4be600e800f01a512262448ea2a5cf080c97352f78b5a1d1a97ac5750afe12a251cc3c11471074e2e381d2946706ac5194891912612d444852f39722071a946c2b325194bbe20485fd0be61bec28e52e7840e0a9a971c75118554ac6779849ca53b292c25a8a42a53316b489b809d0e35489e31092270d1d4a3631b9246a50f1874215528582aa1bc47db5277825206620e9c1d303ee26ea553c6ed154d49d60f989e29ae70f0c96f87468bef17a42fb41218906183c09045139ae6144a924c2032491030e061802689db17b42fd868e861f1794187400d801a002c08044e789da139a63dcc7b217149a63cc81baa4c30e3c08e5249840a0992532c1f303f607dc53250bf8c461092539c62314e540461c7838506493f767f390111dba3f6a3d1c7a303b128ee0fd81f713890bb689782ed074114e615b82b11fb914be2978539147517c62f885e50db511660638458a0e7422483982b3217d49160f981fb13b1213e2d3884e8d7f15a435f52438bfa17ac370523f87d212ca1e9c3d307a22cba7e7c1a3025e3f3c70b523d87b612e28bac2ab009a45d291dc377012948a60f58ae8a44716948bc8742a2bf1b348af52218a5a05446ba84b8a42f2cbc0f58ad6a37b0f648de44a78b8a0f94253520b85c646a2284c5091f0d33160d4920a965305446624add96522b72905c5ad18f947061eb91c0a39f18a436e513da39e44f45fd51cf8d92473a8f2c5a70391456e8ad91e50c05405e1b4901685eb08ac00b85e905e947e67008ca4a3db007400b8100a3cb234c0108100a3bf04a45f84bf797e214945fb46bd8d7a0bd2707c3d71c1d091612283549c4b0eb42c98e24a3bb068c0d28a6ca3b30f9479b4d9187b23642566c1271599473e3638bf09f7b3ef48cd423b847611fa8e6c12d224946f68de8c8aa3831e9c3f28c8ca37b1e9c3f291b18dda32328d7c3d707be308a8d4c26f07561d728cfc3bb23a13236171835d1919466e1d7873ca3171f5c183518986ba0c1a8c0d2c925da050a17dc3c923a10a5e3e1875d05f60a5a8bec3c70741457e1d68e0b1c2d456e00f8019020145261ae833aa27b1b34636512787aa3a3a59ac52d166944861d681a30faa1f743f4876f0aae23ea88fd13b11f5384e1d681271c2623ea6f0c6871bf61d021b3cab71bc2049c7bd911f1e350d861b3836117b10d9e1b3835f1805447e90491f8a087159c8214ccb8dda332a179c73505e60e826c8c5b51b21445e96e8c3a959b04b45664e0b825e382a068c03f01a144061f2912a99d7147c67550c3879a0f4c611508782a20662832c21718dd415632d86b488ff099c23f826a9fd71b047f550498b4a1d0a819cbd90ea62ff2365c3e124d1178e36186cb0bc540ae09790258d9a0c1a80bc36b17b10d861b08bd29fd719b439f4fd58d6e4b6c37d4d6f8fb21f4a11bc6a7046d0b1e6b7879a81470b1c0514fcf8f2e1e6c3f487d91dc53f261b880949f170e241fc447f808611fa799c74d17f93cc60968f548f2b1e543ee4eeb85020e0a76cc2ef07413a661538e2b8092187c1154e1d8c3e0aa270bc3ad0b2604bc0dc484187ae2102709c79b0fb20c0a707c1570b6e0cec90581d89c1744ec1834e01801e005c0454cc38b320ed4661848e9bf70aac1538df5809211526f8c6ed0de231d26f6cc8b1bd349643a24de19616053c6014ddd801604fa6cec0d91b39375e2dc83df03b1372e1e186d90b4a1d1a454c3df115136fe32784689b5b0d8c6d64dbb8872222a6dbc53f0a6e312a6d6c36b180536a61db91c49b4b1a9c9464c878b82321a594c155029e2ca26d0c47922d5367618e8ccf0451365611d82d09b231bcc3a541d58eba0752354c15f02b2009a169c6a905a532462d4868520b919a61e192a08147028c3344a0f941e) (ReplayFast.packedGroup 6 0x7bc0168d150e0e1c5c6ff470789e637bc17c847d09751c0e20c93510c5a49e220cc1df04aa060402e8ddf006210640f7c1df04aa09440f78dc8883301743ba91930832386431c84328833017431b8503086106060ef818126a2192420c87210e561c5470487031c5d10660ef818126a2192412887131ba90606226863100ba077c1288181083236f20c0c71903be1c1c19f81811c0a05f46a287151c5e144431b418183be1c9418d833f031205f46888cf503021c5469047258e6a1ccc8e747078e3237940ca818902fa376c6858d3509ea1ed231bc7350a37192437c41df83be18dc28d86e30e32364a2aac44f021d146e0ba851b0c6e155438c8cb28aab1b8c0ef451b8c6e1554226805b0a351a6e4068d7088af182c22b925c8aab18dc22681df0e6a1ccc34d86370aaa2b849a489228dc71cd4399869a8aab18dc0ef85550e3236cc31587350e660c5437184f909e2340c0c58da68aab016c31b863303be1e1c3aa8555062a0c4c7148d1b0c1200b43c4864c8aab016c3c387b719e218cc11983290e0e38b4392932b19ba113c70d8555108e464c8dc81551a8601c43bd47258eea464c94491b88e0f016c3c387350e661c1c392477b80b6113c04e8e1b22ce155408a884d1a3648543bd47558c6e1edc9a8863300b608cc0ef87350e661914730932b0eaa1eec2aa8707106e25b422791cf19c125b639a8733239e387a41bc62b0e6e1ccc18a82191c3e338424b868e8f7718dc02d90568eab016c995832919e6338c03d802d1a420c4c22780650aaa211c8c991b90a0605546a3807122d11c968e78e288d370c548e746378e4a077c12f8175194e362c02d8dab0e6a37bc3e886371c22285c92d8329006200ac01691311bbe335468a8e19013a0cd441b8d3e8c6f18dc1598787248e1eec3f88803097e1d5434d47d18afe15d4255472583be097c0ba8653994e10a62238dee859f3b7470841df83be05d413541ef82ea01ec21c934b0896062477984291bfd077e32882030c3e0b3c32981df02ea1cdc39a93510c0607bc220896c869f1bb44ac41ef8e6a360c31e87111bce1be437d85030a220ca40f792a92462089a167c7250ca6077c0ba8ca7059e4d443e842cf991e18f40348c93073e0e541cd86410c7e0d4465b82cf195e471c19682b30f7a0d3c40692528fa3323c39a8711196e1f440f785110df11f4631e80690e6a1be43e886fa93171cd439986da8e0718ac39a87330e051c9639386528e271ccc38387131ba213c42f84653931636f49a88175192e1c946e486410ca618fc6cd8dd51de6339c3de880d2376371c27887051ba11c964c58dbd02ea325c6bf805b089a415c9a8862d0e6619343048dd10be213c43928dc6931735fc4c58dc90c1605d464b84410c7a016c8df498b82ea325c2208d7f0406187c6cd898f0c7e262a4c7c7370e6a25b4301498b9dba373a4b6c7330cb6263c3a689928f13016c3c4470389e21b6a214c4f31a29077e0ba826b0ca2077a1a7cbb10dd62eda0efc20307360e541a7817504d6187c0ef87370e6a4d44301826b0aea15ec28e839b072a0d3c32d84290e0625b465b84411bcd25b628a832d066a34ca381cc8f0882360a28ac9690dd62572214c5750af614741cd8395069e25644c589930de637546cb832b1a8d07be0f78ca30882376a0f7c43d0896326a0efc735196105d6129825d03be07bc214870302ea0e6c1ca834f0aea15ec28a86fc82eb10e44b68ef312da13cc90e84451b861c8468f81751a89339e6bf8dcf1a5e1e1a4b6c39b072a0d3c21f8d351b7a1cd439987210df637942f286db02ea13d4685476b94ca1d7e3af81f103d62ada3afcb0b03ea29b2381c25d03de1c9c3868dd4885307bc0ef825d0e0610e4021875f1de6463427984288ebf111421f8dd8885310e4021839f071a0e6c3158429243a0c8487e822c8e0711242228dea83df077c12e825304c237246c58dab00d218f40f7876b06520cb470c87030c8a38443c387bd101a494c37e47038e6a4d443af87028ed736ac6e4838d072a1ccc3b583f91abe0fc4602874d180d209e31486da8ed7362c31e8069072a0e6c1a8876b0c8a38446d58dc91abe0fc41bf476b8e6a4d4437c875f9bbe144421e8dfe86ff0acc92341ef84c2097469f8dc902f2357a0efc1df04c21dac1298a251b15077e3b5919322e6094c0ef876b232634a431880670865077e31881df0ebe1daa0efc06904a609746978cfd0ed6209c0ef884b0f9e464c021820303de0abc6a583f105b907be0f7806319ce34bc036838d072a0fe46a583f106fe07e44b6808d01d21aa21bfc06319ce01b4044837f23da35f40b4437f80c6339c39a92dd02b20dfc2f986f883df34bc0f78d4a99fb094c12e8d2f00d24d320f7c18519fa07bc6bec503085d352e0348d4a9a5f01a46bf47138e2a1c4c6e34827a23235f46cd8eaf1a5e1c546dc872b1b4e144499786fc8ed7097413087330ffa1dac6d58d9b0e4236cc31487151b721cac6d3921d1b3e1f7c30584d3082e13d401d8d028ed7211c12e825304c20e541cd81df1b92362c034876b0dce209c8e383511a7e1ef440691b90a0607bc68a8dc9030a357a3b5c26104a6097442381df26a61dac6c5535384c238641298d8b0e6a0acc7088a17065244c29a8c7370e6a080c202862b0c054d3e41c8d878e42387a0efc1df1b0e))) (q (q (ReplayFast.packedGroup 6 0x152114c5750ada17620efc62b080a1cd41018a0c82eb150c17c405589360e7c0ba8229059e342c162822b1bbe18c49a481df199a1eb46f1864d108e212c8c987cf1b3e0c8432983130bca177c13f82db055e45cc6b88d8300aa092a190cd551b3e0e341ca87331b7a0fe41f8422580c635c20efc0a9045605d411482cf1a160b1402682250626077a167c22902ea0e342b6811f059e378c3d68ccd03961ccc20c874d06422a1220cca87064306cc6aa42cf83de08ae1cf81750406187c20c422989360e7c0ba87370e6a080c16782290c3e08ac2418b5912120c82115c2290c3e0b3c307822b0076047c1cf8175040613544c584d309fa105c37187fd1b86464c0c48c9f0086118c1ab878b1a72207c6fc44d5823e1cdc39a856d0af614046fb875509b2242c1904229859e08ac01d811f09360e7c0ba856d0af608a4314850109aa18c426b8b831bed135e8c39139028913566f78e15090613645b24229859e183c115803b073e1cd439982290c621934434884909a613648a1918709a908a6167860f045600ec24d839f02ea1cd41018def09062d64484841508d220040218853045209fc9458a0d1c210b3e115839f02ea1cd43998203059e37cc31284191bde18c443484d309b2135636d8df688331cdc39a873307371924327860306a324543a68918859f0b3c20c822b023e0b3c27e839f02ea0d44325846516b6135c26c8e0486a308ac08f82cf09fa126c1cf81750afe1c9426c8b5b1216119c232863709a90b3e115849b073e05d41678351073615fc392861309b22d6c48586371c1a1354391463782ea1cdc39a82030f5a18941908cd48aff05d42428b6509b2387c97a86ab1c290e6e31884c104560b3c1a88631073e2e0c39243518e6a1ccc41342cf8456047c24d839f0ada15ec2808641040615d439a857f0e6e05d41cf8629059e150c48286030d4612a2167c6e30c5205d439b857f0e6a15d41ca839b059e1b9c31b890d16de1bb45a583510ece12a231bc6e70e6e1cd41ca839b0dd61bc448c8b4f06a21d9c97a42cf8c520e7c0ba87370e661b143d6868f04fe0b3c0038ce2859f1cd494b86370df236ac6c58645059d1b16706929700c91906269863110d108ae24d81750e661b1411584850e290c86327860284571b140ba822b058a15ec2b6832109f6126c399864109061c52320c175058a190438b84d3073e1c0c32986251c1a1c4c191470382ea0b1439286410ef61eb43818cc88ef737343908e0c8e4b05d470f87ad19c11c5e30586131c2919062698175058a1aec32087250e2e1c8c3d686131c3d1c9635d861f073e05d42ba8395073615ec231916d16c6487c3c5851d00d60d4c5ae81e9168e2bec3798d468e470e7c0ba87170f5a32ac02e80311ada4972320c1750e66120c5b4873b0c811b160ba822b058a37dc39186c51bdd1c8e115832109a618c40ba82c51bee184c1cf864d0e272124423914323261c4a190c17504560b141cf8733064237dc391877b08d21c923bdc175058a37dc362c6bb0d891d56399872596b61b1c5b04723864208ac6d1804d02ea1c8c18985df0eaa0892391c49b02ea0b146fb8dc30e4a1c8c6f547258e4a05d4162839f0aea0e543bd8def08c645b499b8d588ef7370c6f9838d072a1ccc318934f10961f3c1fc8d5907e30fc45aa8b510ce20b7a3aac14102860314700472582ea0b146fb86250ca61b1638e8dc2864305d411582c50642120c24286c50e4a135435592f489ab187c1cf81750e6e1cd41018e1f1b5e135430186430c7e363c76e8e1a89ab2414485846309aa380a392c1750c3e0b141cf87370e6a1ccc10187170f5a387c655861300ba00c403d87772286105c5448e1b0c7e180c36389148e2f0e7c63f8cd900621aac5448cdc8d8b12142418175058a1b1438b8175058a1eb46e68d871c191c5e6648ce10e071c8466a46c582ea0b141cf87330ca60c4c31285df1c3e336438184690d8a03140a046419ba205d448487370e6a0e541cd82030c3e180c321864106a2364c717832d16910c860ba849b0e661c52115c49b02ea343c392832104562d940ba873316d21b8c8ce43219a1e1c9424d839f02ea15b42bd84d30a0213f438b83211a291c960ba8483090a34643d68cba8e2f2d645b5854316ce4a5c3758d20864318c419084c119750c86305839f02ea1eb468c8483246620e2115c49b1a1e1c5c39a87330db6343c1cf81750e6e1cd41c687330736080c68f83210e0608ac00980430092180c64284691976085431f8d1a8e2f05d41c6856d0e660e6c2bd86250c52333c68c8d1f0a02120c5b28b690d9e2cf238acb6b0e9a2da2389c417000235c2383d26310ed1c0e5b08b5b0d9e2cea362c043062638040a144198c521062329c04d241d10660ba87350e660b1420c464996c61d345b0441989fa1b6a1cfc39f087210648118649088e11046ec4649993e10ec64d4419883215d424d93510c7e3e3224dc1750afe15b424d87ad0931106620c839f0ca510661cf84188853074c3c14419888a113464f439f873e01ac3e8439f808610e40ba8090844b05d41cf838d044a08ac31282aa83df19b435a41df9b7a377c3908de483031344362867282eb06040ba81df04aa329c1288727192d06060ef8255030210a40ef8255030209446e4805d08324d443248e190e06202c40787f10efa) (ReplayFast.packedGroup 6 0x139c881912b07ca17cc45b8101020602542f580af08722414355890d04be1972057c01b004215d406984e7220644ac1f288b70202040c04a80af0d56243412f85eb0e3617f430085f9073502be20286b508d20a8c0fc80a120121e0472a40ad803600842ba80d3220644ac1f285f3116e04041f09155072202541dc85db0bd600940098405054a0aac087825d0802194c355809102ce10e42a28887015a3a4c7518ec91d9e13643aa40ad815e02b40898fd903663cf2089c1ff22e601a440487610a2a06cc0898f7c8a2b17cc2fe86fb1e1a14547b248878aea221c2429171080a41d438c9076910f221c75987191d69221e2ba91708a2b0cd428a46db8aea034c450877d0b361c6c27385f90bd6004c01080d70d1e1c0c2f585fd0db6226c4438895016219c4465c6c71dad1c0e2ba80d30bb617cc2f5810f012a1ad4231870291431c6c467874d1195223e0b392ee8efb15d48ff80d289cf2284447856d09ce22842b688e3130a1df42ba80d30f2e444445480db116d1df62ba80d30efa49443a6897e916f101c8d948a18ea61d644dc871b8aea4a9c069471387ca451a2bac751114215d438985d10b9615b447b890b11be4a0499092bb0b4a490c32c871b12d11c4e48588df25024aec46785a51352334c0fb81291e3d15d648588a10e26267445b84b5132615d448c48b78e262454467899d124202c445b893292431c4c0098021119e248406b88b78d0e22da490c1f71d45245614e88b692230edc8e8490d87723e4489547178a621c5a485c75b0ea22612389c71311bd190607a864091bf1d4445bc7571371229624284831d511eee78e84831e491df645b89210e8a25c22bdd2d309ea4b22273c57b0efa2292244cfff0912402a204c407080a102411a84e70f751f462c687d08dc71b8c4ae815111bd24261d6933a920b1014478ce81087e113473a47c199b604a43e048eb8872153c1bf47d183ee1f42463c685250120be09693328fa3174c417892686930d2404a478387b64962391c12703311c6e3ab85b31372233c0a7836322f61e943d387990f26249c0cc895702521fec4d4464997360fea14ed2d30d824a0434392af0b5a0f242f585fd00424b2424d871b023e451c04a919f07960f841ac8ce5251e0dfc32489251276264c4ac894711ca0eac137872f05c6069414e46498aea0dda069c78312f61c8c46383bb0bd617f432492c9226e4b4c069809507fe339494783e106fe1f441bb48c180aa4102456c0c50215225e130865c906f16b41e49281254220da437c3c70d0e1d0241cc3c714f91c4e2d48712906f1a1c38d481f9c2e463c26f47d18aea2632391c7d103620094009813d012a1f444a8881f12c60b8c391481f86e224423bdc5a524bd1c8e04a83590fa225441d687230ef620e4183477b8fb221bc3ee876f103e1f444a881b10e4620e441b877b19a223ec4d88585257520de40f87d112a20eb433686871362166439e481f812a0d6440f893d0fa225441d681b103461c8c2f58025002624b4116826f12220dc409e896305c60f5441b8839060e1f543ee87e90ede155c680828b037920e620284090d821b2436689b10f76268241bccfb1ade0c0a40fc9b520961d344d8481d8d0e27b23e8d2b512211c8e44b87d1118e047c39147d18fa220dc08f89a1025a25441e0840713f2070c2b389c68fa3047c40e88c70e471c8c09389510fa2192240ec11f0bd617f42028409103a26842d3881f0a0120de08f8409080a169c28085eb0bfa207e41a881e903b2074202883708d2244440e865b106f134c2a7481d880a2072069c01300424abc06988278d0e4a0240fd2c90db920761bf84671319072e1e481ca8e1f0db438747d1880a102436c87bb8b4a14023dac2e306be1bc470747838ea626d23bec57b03ea238a3bdc77b03ee07d4880897a8eab23040fa81eb12ea440447547238252268238bc1f702524c92389c407080a4b322bdc1f1115912c61f284b088930e44152437f86fe15ec21e84488af70dfc20284430af61c4c1318729264d1c0e131865c88931014224844321990dfe2bd84050e461c5c13187550f060fcc20287170e460dfc2bd82630f061c0c3be85f30bfa261437c874d0ea225fc4bd87898b3e48023bec7230af6101438b826301291c961458cc28e07101438890da86ff10ec39290e50af61c8c202871704b641e431e806904c61e0c3aa86ab0e060fcc1bf47258af61c8c202871704b610ec83c806904c61e0c13087250eaa17cc2fe877d0f56446495491c706521bec8754783a15610ec85a477d851a27023bdd31711e11d5684a843b211d1c8e21c85f30bd619743914725880a3cd40504723880a1c5e38b90cb087e438a38bc44508764352389c4390be64c72381d0e70876435a371c14f02aa23b2324c9b10e9a26d22bdc57b0c911b1680084411cad192620286491cee10ec73f4649888e101422090ca8c830fac88a46378b7a29d22efc5bd0b0515fe0948f208af7112c202843d088639d22bac405260d15b620385c501ee12aa283c4872009141603085e10ce913f609681271501135e59f812914ed1356037921e80af015c22d807a816b017401780b489370eec7b740ab890a02aa20cc5070a0a3e0a1f8c61126890e7e81180c910390c8621d92631a190b3e3068322845700f420b41df8b3e4d1a02ad2f503be)) (q (ReplayFast.packedGroup 6 0x23fc48988f90dba1b2439248f78776025448a807907760edc1d183ef0bda004401185ff04060d64131837123921b7447b888d12a624744a18089128a14fc3e0894b0e4a2464247879b0f2606740aa87570e3225344a78541201d2466101891905163f942228fe8923348e405047259fda1c947e848f78bda17fc36e88f71232049c7944919840a080c29881271e323c5c78a8f2305163a4483081031db523de45e8f290e323c8a0ddc3bb076e17b41028011004617fc10181bb04d2472436e88f7122b2324485c74d119923de1f7890b11ee254a485c3ef11ee24163a6895491ef08141018e4f024e3c6478b8f2500b61aac9468f2683770eec1db83a31106229c47f89130b3206ec3d088730d92466a0ddc9130b3248dc0dd48eda67213b244cc6c9119115fe4a786c9135d14c644c86c91119064e298857e830f061c0fd81f71169061e46281f512f105be0b781870322064c71b416f82de39bc0c28e3a82df05bc0c18f508bdf0ee400882070406007c2f792e68d8b049c45f444b88961b12379c6f3112923ae360830691d304a409688b087a316dc0a883d091cb0acc3a548e383521ccc1e4912e91bf25f43a989b6919f2474364892e917b247409388aa91771d4c48b48b791fe1b2448948a192a61b344d1489b8d8e252a44ac2e32291224e52d86ed145122462e091fa911f0b1c668457782ae0d7c37883d72239148e2918576910f16fc3b3487181ee49ea3efc3eb01ea0782299c533081a163c271448b8b1e122a30dc61b0fbd216e36684de900f449440384b8834309cc8a782cd225a068415242c189fe0b0427d43d183e20f44419cd7503b1207e2c9812f103d136e0a884da900f20943d3420188a608023ddc63d044e4684994432f865e0cac838432d9f460cb47ca47b9a4964812009c09d008e004a3d1d1150f0f0e140e4477d928a049c45c41478c8a4514330814686830d0433086d10d1d08ae01c914322ba24a4115457f83ee15fa3b3c59d0bb1189e2d987a30ba502ce025866b085a189c3a34013802602ca3b0c01325e509de00982768eab004c6b942ed80260bb238dc01324451c0e0098b908d53004c3544701802628322eac0130ba90d0600983408cfb004c33e46e38026279a36dc01325d519ee00992e08c93004c33d464180264b7a09cc013027118de009924e81cf004c07342ad80260ab2301c01320b5180600991ca8bfb004c3b345f9802645e20a3c013028d17ce0098602804f004c01345eb88a634322bdc63300b615ec1b182328af71834017910c8aeb0edc324456d809a201a225c44b087a394a29cc753128114562bd85da886f13cc21b44fda10a127c21344e7808a109a26cc06f04b6487a100c20123564caa089c11324522a3226bc63120bd02d622380b48813179437c4407a58a42045f244058996150427d43f9825206da1cbc3b5016221c2061c39707120c7205dc0130176030a1cdc013017e48b2083c013020e009c05b813c871b0da41b58b3886ff13f426b41a1802618940d040038e02000c8d24351801e481a1a7c7510eb630ca089c1f303ee2982069c0b11d41004e009811301a50a761f58b9283ff170c32040d39216034a056c0db0159038688290830566429a056c539197d009606282a48027044c06988df002602b434386b080430ec466d401b87be12e2009c0130226034c95788de8027044c06980ad0bf217ac203801b0026224425484ad0ada170406d83510d1e0a742a6837f124a26244c981f911ca22ec6f488a88027006c2f985eb01c21974202838d03fe433c070801b0be617f4009826306e23a0c37d844113260d3c0324013880a0e340ff90cf0736028401e861701c2006c0098021004a096c7419099088201744198ecd01ae0eec80583f907ca07e2012c38d03fe1014867839b0142185c05690f320f601a420490990f0e1ee48ae91d7004a3b32204c265073702b41c681ff21e6101486780e1003617ac009822d04be09540e09099076e41ec74182b30882471449d41ff8226034c2fc85eb0d1e006c1cd837f071a00240ff88eb0a9a1704204439b8ea2264a1c6c66d06a302b43584025a42612b200dc01b053a009200dc0130042035c1a8801b01c2118c0874351815a12b420384a90b8a17e42f985eb0bfa456c08980d32096237a070c0ad0d65006e012840508ce02b42fc85f30bd6101c2fe84a9095a1714909801b2096456a012c0ad0bf217ac34786b0803702b420384a90b8a12b42ee840508ce10e408980d3004a006c009802101f20224070885b262e14f47ee41ff8e66044c46f80d2822702b431b41018b7e0fa40f240ad8aea034c852857501a64ce427380ad117a1c6c2ba80d30d22009400d8013004204043be85670b36265408980d7225644041f0899d11d222dc4ad80db24ae223c4cb41138aea034c04a835913320ed42ed851f0bf217ac087870300f21a3c88087c103d623a2080c0ad112502be1c683fe815b228438d857501a6139c2f9801b00421df42cd86db220644ac1f283e122aa22dc08080ad020602bc35a82a304d20d42057c8a10db6139c2ba80d30efa166c05680af22560f841f280950e36176c2f985eb080a1aac486825f0ca619742a281130f7604a44d2874d1351044e00d802502ce17cc2fe86fb0eaa07ac09486e311ee23b43758f12815f006c010857501a6) (ReplayFast.packedGroup 6 0x4fc00f83e307c20f941e588d511b623d446e88d903aa237447a85f50bda17fc37d86dd0dda429a0eac2e304de0ecc440835d03aa1bb40f741d587661f54435830710aa049c47391411145038e09f801f07c60f841f283cb0032008c0ea88d511e6236c47a88dd11b209bc17183ab02ce0d7407186ed03de1f54183811f024e4b2445141ef8e5e21d43f087e90672157447240e387ca0f8446e835d11ea1cbc17183cb0bea17fc37d86ed1b6a3fbc7d187e902e2038a0eac1ef136e007c1f18941126209bc4aa83ab07c2259c17181a5027e0f941e580190046059c0a78393080a036c1ca8d2303a910161f1894107c2259c0a7802300320f940b38205072a3ddc1588ee0872b008c0f981eb1366233428a918087270f844b3835d029e008c00c83e502ce0b8c0d283cb1a5a1fa43ea8f79060e07ac08f92c9119907be09f801f07c607bc48d893f07c20f8c49b893505c60f2c0a7835d07261f8c87d439387c20f8c49b835d05c60eac3eb8307023e049c96488ae83df1cbc0d2801f07c20f2c0f78393072a101401183e100320f940b385ff0bea1bec376814f1f050e561ca8964880b4a9c24c4395925e482c4a94393880a007c0f787a507c20e4c64584988727007c1e583e1072a47fc2cf896483df0e4c39781a5003e0f841e581ef09ca4a9c20944e5a54e254a0f7c1ef03e6253a0f7c72f034a007c1f083cb09320b8c8d481ee89331d444b04413925e482c4b24393872610164a98751254e253a1c9c01f07c20f2c2f685ff07260e544b281df03d61b8428a88b2872b1f8c8d843938fc646c40f9896083df1d44495413f827e007c36081df070a07bc3a185a50ea2255436689a683df1b044a786cd2092267a09fc6c1003e0f8c1f083e50796233c0dd813f09da0e4c4db895311e6259449f872f05c606948d487e30ea215dc2bf81ef13550e4e364890483df168c1ca8393099610142dd8412827f0f941f083e3093206ec1e58395072607bc09f84e50afe1d44364895489cb47549388b050b7a139424a45818ea215fa0f7c1ef027d12660dd85a30b3615fc0f784038ea226da0f7c5ff0bea1bec0f7867100ca083e36489550dda250a0f7c6c9129104fe4db895311e6259449f872f075606942dc82e30dda09bc3f9887d0e961a4435840cf8e9a26ca057c6ed12c9007e0578011040e0064104801f019e0ef447183a10012014c336840301ad033e0678725012a223409f83b7077617d42f681ef04c6197423185db0dfd04fe44680950e4a033c3368011040e0064104801f074215bc0d4858100a6035c24c813f0406226c2f685ff0dba06a444180190356008c10788a102ce2262450c371116d226e6a4828d1a99226644c828d19f205c4692489999fe05c4695413f8bda004400c80230bfe082410183730122106c09f8cb4911b24bc3a6893091070044011813c8e4b033c1ff809507760edc39288848dff008c008813d0406229c47f890f024e220c37f488592261d3448b47258bda004401185ff06e2472436e83ef04061c9444288bd111a3fb41468fd0911b080c44681831cc5223614681831cd1221679d8f4b1c821844146802f26291c9600c80230406233c39d895311921b3409389a30dfe1c940f589af11e647a40b693348dff3c641468f14841f008c0d48011027a080c6d88d1d1af20a3445e41bb91421b2444d40cf801244bc06781bb012a0eec1db85fb0bda004401185ff027a083c36e86ff116222644538371110a221c3478f6d03063a32442c8b30032008c0b388a3029e392c0c18f108dff0edc10780230776004409e81bb012a0d641d188ab06e222e445f86ff11da049c2f685ff0dba004400f8f6d1e922214145888c917f17b42ff86dd0046004409e85fb0032007c4a9891d03d6236c99a888702da1a3c06b8949222602c4465894a9173008c008813d0bf617b4101801f03d622e446d891d110e1a3c06b894901623ac245cc5ed0bfe1b7410181271e763ce444284ec91570edc47f8913115623e2107c1bb012a0d641dd83b7074622e41b8820f129e15fc46289af12c2049c2cc82e31f7922e61dd8883121d1c960fb8898819f002489781bb077617d42f68095019e098c32e84630bb6243c107c1f70eae2322067c009225e0edc1dd81bb019e083c39288f91106229c489890f115707ac09385990d9223441cb8887120d220e0fb88a68e4b0edc1dd8724841f002489783b7077606ec04a80cf06b20fbc008802301120dc48e4820f0e4b22c40f584a711b5083e2f685ff0dba002489783a30bf6080c37f820f0e4a226444281270d1e3ce2392c2050406419c81e8f3b205a418478080a10206220c39246ff915624bc45e891f0b320b8c3648fbc841f17ec2f68011003e083c18086ff05162264442868f111b035c74a488583d607dc2bf88870d9223ca37fc7191e8d083e106820f0bda17fc36e82050dfe3d2c851906f213e13b4319847d213621fc84991f71d76220e22281b3117121fe22890468dff17b42ff86dd040a004400f828b0e4a040c06b86ff0efb3da479f90611dbd1bfe2fa8019004617fc093812d02e222cc45f85a30d6a36040b688c30dfe2f02392ce971da63b3c222877c819f17b400880230bfe080c00f80cf10fe2234442888323921b7429881271d2e3cec1458f4a83770eec1db85ed0bfe080c0dd88f7114e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c215908516b617942f3854f0b3a1b1c3668b610eaa2cea0c5c001208a406c047c71f2025015e00084d500a319cc7ef400180023fba016c04508be27f2000c08f202a4034222808f202a00b40c5921d20361824318864d00ae3f4c016818b08be0004778806b00a2211c048802d00ae0c2c7e9418b811e4054016901300ae3f4c0c5840104410c8e8b98fde8317062c80a430b84a628947ef42218e3e406a016ce5d04423f7c04790151e5600b4226925a8443015c7e980011de2023c80a822120320af412882cf8e4e3ff2110c08f202a3cac806802d0821015e0008ef1011e40547958039006a3f7c02b8e5d0442019431182cf10924574185881902463aac13f901b092e19ac1a0900d08224062167ce5d016a4052110ce5d006a3f7c80a803904160fc48ae8849043a417c0b9862f1f06406415e87b31029087622d900c816b113426b4057a02a015c8ae884901330b3c8064057861620641f88eab04fe019424b92128003023c80a80011fa618348068225245e0c8a019c7811fa5000e1f8828d0685000604790151e56000c0008033005a3aac72e80570c56014406d8d6504a601bc3d688c100ca191c80c8699043a217421c869a800718ac02880db011e40546b280031cba02d4129806f1182191c0319019043a10e46b8809910163aac40187ad0d32019210ec25326860e7c08540b5811e405402bcfdf0f6e1ef440680b48007023c80a8f2b031205cc7fe8f8300063f7c3db87bd242a015c8064003868a094403a824724da0abc316844d0005062e3959012816b0894806408fa01a3fbc30e8f2b011e18fc11080b503163f7c01a88971fa5062e30e821c816b3cac047863f1cba00b4223925b1fbe062c05a82591ded062e72e818b1e550886230845d1cba062e0c59012811f023c256421d84b629e2047cf2b011e01c40358f8302e63972047c08f1fa60874809845d1de613c480d822104be1c747fe4221811e3f4c028821d202635944578ee90d2e3f7c7f7901904fe01a411046978c7e3bda10ec08f1fa6087472e818b1e5508766b288af1fbe09847f7900d08863b749359018811f40343398fdf011e404c94a8e5d043a096405ac6971ff9023e79586731fbe02d43fe818b1cba096c022808e8ffb3cac230818b1cb902d605a90130316397412d80f9263d02d67f7845d252a397408791f700ca184414680b48d2f06540c4901323de3caa339c0351fdd12f6390901a80c3114c8064035806a018472e82ff888e4032030c03500c2084e803843b2019018601a8439042618f40348045201a110c809921d23de406c79581230f56446403082331de201ac048826306c63ff201ac2ff006a397217fc02f24b5084e80a84bd202a11148064035806a12f480a4035a4063bc403580351d5600fc51281030f561ff4428900708c247dc77f806504c618441f8828d1ffa00e41098f2b05fe411480d40359dba4064891803507e21aac032465f805e3bc404e820500e604e4335900708a62a22208c45b151106063908ffc800b120c32f862f08a2182c339933d230e222c2088809000a00ec7e981811e560b1480d46738cbe1ff4400885710a61a5c3a686728e571cac7fe412f8b2604bc26f44cd899a458a45ac3c925ed1e1e0f181e10ace1e1a459c2570121115618a84548adb003c005816c873b06b431b839c8483090452f81f515bd09060f581f114f506861f38273059a090439983c7034218dc0d68ed883430f1c39983e704e60e7417881a0818f1a14063415787ae055a1fcc59307f10e5e2cb839680ab01542b648b180b64caa457c05524a922ae0208fc2914f07d466f44d988c6136226ac25709a908962228224914716e498548a180aa413a44dc0551ad522661d88fce852f0eac14b488d8e6631f22e6c5a30b99220e3998cc4845f08bc77e476187821d8213bc70104ed22061b18d8490ab0d8c59a42bb87aa0aea40ec3d719191fce81482168fa70f848a347258996150c98146ff8b823692362cf6f12821d3449f4577878e15da2f7c0c919010f16399917c804b0f1401244ef89de07d40f888a289df13bc45a457f91ea07ac46645778d0e4b9a2aec3c71039148e2f7801e89db15148c244e5862e0dd224cc7531199104e3939014880b0ea42cb81b887a31d4c47a43958ea61d644db43938a8a176a199c5b322f50cbe16b83f682af055c291432d8ea2260a18ec14f03a90a2629683d083ab14dc99d41cb91d21b144a540e38b5a072a00fc1d501c6007c1f183e107ca0f2c1c285f50032008c2ff86fb065e24c44a0828902ce08141968373122d0a2647a81a504de08141048203122e227c1b9924901120c7403c83931322047c0a783630a7e3e5c7c48fa91a62066c19982890f261f4a197c5ff003e0f842fa86fb03aa038c1f183e50796081400c8023012a0dcc0b3832f11a216e447e86ed029e3e7415882b3221d0cbe46886ed029e3e8a196c395065e0cb47cf432f866a0cbc8364395a1160cbc7d143938032008c0b341d581c6007c1f092b5120104fe3a6849903be2592071c01f07c204fc0718966827f04fc071c74d01c504fe0ea81a501c61cb409f801f07c60f2c4aa893112820ebc171826f06be1fcc3e9889f10e61f6442a83071336049c8a088cc867317d42f685ff0df61b74853820520de0064011833502ce3e820eac0e30e72) (ReplayFast.packedGroup 6 0xf44073808e820f166c2a540e78b7e47d2067c8851176240c2bb801e819b081c101824f003d02be0fd80af11dd015602a88de815f07c404540ab8782116204cc08f065a25e204bc8a51d41023e3ad87531365022e47081f312f101d624488a50a0d018e3ab80ce80ab0e5402a406185c61d7202cc9b70bea17fc37d80af0001015e37c86eb000101563a68982806b0fac1e24033843627b2003c5a90e8d001635986610d69000600390150002401c00284512019001600280010066001c2344005800e40540028fdf0c6600044339006800b001c80a8631000a00048038007202a182c3269047108e11f48c9900d090613040328eab044a3bc477c921305463f4a002c007202a00048038037007600f47558f2b1fa6094c16287ad203601940c08d651ace05ec1269019201a001c80a8001000a401a019c007202a18c400090070066397401a914308ae134c19f901324ca18c44239193044e140c2a54035909200048038007028a4052019c001200e001c80a86310066212493240338002401c01a8fdf00de015490f8f2b000e4054305914310ee406c0198ffd080208ac7e94055806a3f7c003901504ae0b3a028c2ef258100d60009007000e408480a40338826001e0038fdf019a00d402880331cba0004803861f00860154809846300b23cac02b84010122197480d806b0c7e21dc77890272031015e0198e5d00aa404c8b68f8308c600d4028800700ae3f7a02cc0331cba0154809916d1f06118c01a8051000e3f7c35d80579ffa0d541958b4680ab00cc72e8035000e3f7c000900700ae1aec20080551e55015e3948ffc80ab1c1c80d40518066397400380571fbd00d6000821280670bfc0038fdf00b60004803803123460c8c003c001200e001c12d8e5d00c20004803800704b6397401882591ffa3fbc12a8fd3006a1ddc3bc914322ba1f3c1f880650d5640641f980071fde09547e98001200e0ae475580331e56096c72e900d00aa0adc16e403580663cac0009007000e096c72e803104b23ff47f782551fa60814939817d1de23e0c0098051201900ce003825b1cba09640c48ffc800f001c72e80331e5606240b98ffd209a3e0a003c0351d5635944508fd31fde40341458001000e401a01ac06f007e00d4081808a806b00fc03792fb0c8632641f38033201a00d435380e6806b00048038d6511423f4c03780331e5641347fe843b007e0004803809108c6455c80940338c8608140008d651ace00cc28180351cba13640378c990082404c97d83e7083204544558f850696009c156911504f215c42b385730742029c0df81070632036201ac0351f0601647e986bb02fa3ff202cd00d006a3e0c02c8001200e114c01880631de20af4544901880c700048038453006201ec3bb87752286464c2f580650d5647c480c40558002401c0188617232209fc229841508fa17ac03286ab2032011c778809d0cbe035a01acd6500ea01547e981150002401c8068453006201741008eab008e01ec118877680670004803803325f601bc72e844100c500ce000900700661aec7e98617007a41347c180351cba136426a90130872019c21888092286105c91284d320360c5c1bd849b028100d60009007201a114c01a40338002401c0198e5d011e025c8068453021a27aa04bc08f0066397498f900d0002401c2298b7a811f00cc21c80639cba00d602e8001200e00c494f807a80670814037804125f60abc0199331022a22ac21c802701d6025c7788063006900ce03792fb055e190c64c83e71aca22847e98041040a00048038f8306a60bbc0138097006610e48068067006a3bc404e8fef00a302ac7554035a53610c2019c4d920260004803843d0a322d72000c0331cba014480a8001252a3f7a000cfef0002014480a91ef202600cc72e8461011e4cc420c85191f0600d47e986bb045e3ff2047c051202a00cc72e805784c20332028c0511fa600cc72e8057201a117c80984390c6200040478847232619941128f831de219cc7ef820500263fbc2508eaa811f014404c8fd280a30004028901b09f2087c4df831b0f3e0502028c0570066397422f808e80670004019901523de404c0288fd30d7606547fe405180a20004019901523de404c0ca8ffd209a05fa019c03300ae192c03c800108d61e0427982f91fa500ce0198fdf00ae000420e87811fa608740c5807504423ff2019c05702da11f401987790fe210e425d900c82db000410f901b0e3e404c27982f9019900ce01980cd8ce63f4a019c03300ae10e4000862b062622c4755816d083603320b6c001043e0be40b6901a80670004019864b00f23ff47ef826b0af63f4c16284bc80673ff4019821d00ea088210ec205000218ac0c58ffd043a08860be8f82843b00040278115004e088480984f3043a0be2110c07900ae192c28f846a8317094432940578002411480d87210002411480d80571fa63bcc0b6c4f3011d015e7fe8001208a406c304804f00ae062c3398fdf04ae3fbc72e802f02da13cc3b1908508fa01941f8828d0f5e457442988490cea1784326416d80ae095c72e80011aca359c809816d02ff05fc7c1416d840a013c08a8b9500ea0d140b680270b86088423d84ea8443013c3b1821d8c2a03620c5c05700a2095c10e8e5c80af015c72e821d0ce63f7c1028001208a406c027818b09e6)) (q (ReplayFast.packedGroup 6 0x2c4094879d0f361c5c40988250ab615644eb848d24323faa2eac52b01ee161e90c8838849f1d1447d8b78843702c438b41e382522f5a0e1c75b038504de06681e4817f022c08540a78b86086c05380bf016e03bc06681e2814f170c10d8137049e033407780a687a31d4458741c38b8e08043a883d103ee07cc55d8277161d04de1e08137038515ee0f98b06814f44541c880a70f450136116804d0092038a17ac5c10a46407a169c2f505a5146628c86b48a271704289930283a714ac0e9877b0821133e5288a2113a20d0451641d38a560ee489580950722074c95a84110d0e15ec15541d38a5644ac1c883b903a6104493386871bc24154267458193c62944510882f1459091e12385c11f960d1428e457f8e6e36822bdc68710de37d488445778ea21d5c5ba45738c020a922b8d17b176d14ee3ab8c668a73196c0bac46b08d205d413442f187c20bc2298c58b0b121d44633452f8d9a2c92291c7330b4a45aa28cc6191c390ab62f49132843311cc34682ac81870864061912880a30574028451584d24cfc8aa450fa2fe0a92232ce9905550926232846b008a4c3a0c6d1fd1c6239440c68e56848f4ae48e1824704923222283cc3917ba0d0460345018b8e080227fc75717790c16182919a89f30b8c093918889df14ec31344eb827a3e32271c75118e104e60948c5e8197032c09c44e198722f7470b8aba806b09cc01a44cf8b8e133a0d6c1ad1af5133e2a784ce89af1ae428e44cf8282133a26ac56920b9133e2978f21097b143c4e58127143512ee1ba84571fe91286925851c893301e40cf4497a4fe22d222bc36b08ad12260b2815d0045115e1b1836917a110768f98bdb0d8e2f5a20cc65b14fd0fce37b86f511a5029e2b580a687e31a1c89643c58b0e0fc2177c2ef07890fc62c48c5e83a70fc41f981d2882f1d444f144138ea229c21f9c3f324ce10463a8875714b9100e3a8875716610fce3ad8757104e28d21f8d1010a550f463a88a36873f1d4455d439d87c244aa08bc75117f1002e00b800b0285007600e811725050e6e29e8c68872b1b4c056813d1b7e12b4909806b0952038c23d816686ab1d4461f434b95a6385c63542c58a6e0b121a1cc3f0dda30021a0c2e306be457a19fcb4b0dda2dba19cc1c718e50cb63b287ee86572a9c56943238ea631da178c73505e10c7e6048c54863749c4842915886330edc7b7407580ea1222189c59911f50c2e60e86fd1be2000217ec757038f1d4463b41a18b420bf40e3804707d2068404e922a85ff339404a42dd94ae1d3452a92a714ae1d4452942cfa38245ea162c12d10b50ae64378687077e1b4c09e817b0c9e1ab2156c5a9093d0a8e0548c9084f303bc88a40cb8cc6451205ec0bd0196008a13bc5c304a5095626585a704aa1b646e5813b147247dc28042678292147212cc5c309620f9489b92c90026079212ac5ad09961b6409d854309fd094e2d680f703c61e8c97680b70199086e267815b02664ab20d7c2170fe606bc0d68d5301e6086a127c78701df03bc0748022849b03bc96c423187d23cda117c3c90b5a02cc071804f043e10b431188b4840704b4101422b87be089e0f584b8844316744ed421d8b7647d2101c6cd0405086e21180228427012c88d420f883e4ba2104c6cd103d081e09484dc840b0edc8db420389c2154c2714201941e1d6c50787570ea231120e5cdcb0db22af20dfc8fb1952225204bd2fd198d01d603a809683770114230861d0f7e085c21541a18b7e04fc0f2419587924a620c5c18b024e04b455f418b953204a45f04187820632f2008c01103410606008839c8027004400941478022051a0bfc011073502ee00880ba82fb00443b0417b802209da0b6c0110e35059e0088702828b0044441413f80221aa209ec0110e0104e6008888c81cf00442ea40e1802219f2067c0110dc5033600886da818f004433d40af80221922056c0110c81026600881388117004431b406380220ab202cc0110c05015e008883080ab00442fc4027802217ca011c011004d007e32d92fe8023004402a40198b7e4b2a008c0cf00ae004400f80e70131004606780570022007c85280af0115004602a8057019e004400f8515013100461028023040646040088ce504c900460119181259244dc1e4801f040a004400c820904063394133831f0cb6411404680c702064a0435582d100b214e410280ad197e0fcc7764059840a25cc4b7896b127210340568eee80ab033c02b8055003f17b42ff801f0aee02541b883730dba467c88180590032008c0b385ff0bda081c101801f004a17ec2fa915b0dba081444485310672033444f814f00c5033677282b11f35018e3a688f280b304fc4b34057819e018c02b801f07724b9c33680cd015215dc2fa85ff0d9602541b980590df60004485820f1985015e031809901c201542fa85ff23ea16ec4c1805712ed03869538394811f1bc4000406380c615dc00f818701ce13ba031c0630a460152031c14509de0254067801f07721b141018207054e0514047820500220064011837106e6059c09e857f00c609a435585ed0bfe1b742fa86fb040a05b407087491ee205c47df40638bda17fc1b986dd0022008c09e8371019a08141318103027e05b419c877d039621940318403135d05b60dd88650b01051602a9101003d023e1ca849903da) (ReplayFast.packedGroup 6 0x14f40e8917b029e0d8c3d288330f3204a43a28b9e83a306c42d981d1083d00be2d983bd005e07645c082a517a907661ed85b311f607463cb9111033f076c26381d8805f0ef43658b45077a0f841fd835907b616cc3998503024e23ec1d687970f3644443c987d903b6076406d80dd01be052c29e819f00f204241fc866d013e002417883a1018e0b84316915f1c260c1c0fe802f0d861da42f184c90e6211c413881d087f34aec99085a507f114ee0a380510ea21dec92f886f0d0e14f41fc83bf877e1b4c27dc13d0d610fe636083db0b6614ec5fa84fb0f4a44443cc882310760fe468484850ba513ee1ed84fa8a7716cc47d8797222213ee27d81da80a3014429cc7510a75144e3a280b117310ece1d986710e5a1d1405887970f3a330c3f487c51c4d01460a38051094e100a03bc757160101460a3875100a201dc20cd2b50aed0e0e2d984ef0a2e0a966f4917a80ef0a9413783db0b6606942f384ef00ee0eac8bd82e30a7a1ea41c1882f0e5a138a03bc2a504de0f6c2d981a5039a179c2778077075645ec0a782e30776169c3d48317070604d404a92bf2586348c1bb8b95197214e2152c3db0b66171c1f08659229a179c28b80770e8a14f43cb87d1222212d40ed81d92586036c0a484ad190e065437a813d0caa1ad4311931b011215da028c1470ea2014415283b70bd61064289914d018a0e4404a8c952681144e2d9851709de14f48bd814f0f4e1e4c3ab836324ee31c2265c7571555106626583db0b6613bc8bd814f0f4e0c5c3c992c30a8614f41b1819d00f2144c20c8576854b01442f385eb077214f42f68517229a03141c88095032e0a9412e810e8bdb16cc093933309df1d5c61240778a2e13bc2f3405187b616cc1f08659229a145c2f384ef11f6049c29e81410f2e1e6c02891110f26076c0ec80db0292065403b85eb8eae2e9a03bc3e107720fec1ac819f00f20d1c03b45e78eae2ffa28bc75715b113be1ed85b311f61e5c88881d902921c9429e92c3096a1f4218bc4b509dd065e1dd80c5004a45d49a04143a5a616b42e0914d032e039c95f83e1012a4bb42a783170286479c7ea85168bcb0f74397920a847f4a0433f9267009a4b4c33c8055077645341f08095226e04d41bb817f0ca208fc03e82688147028c8838a3c8bc345143a186790cfe1b4c056857f827a0c32291c391228d1456360932089f7036c90c42238d06088a26ec66d0d6101de08480770115107e5568745170d0c3632786b2832f16b495f80e725da065a14dc3690e45083e1d880b104de0ef42c48129058a275c26e8af90d82120c32c87430e820a6c2ee921904162b9c35580f3011214520b1c4cb240a1c942d283bd0e6606ac1f2815b02c6148c2bf847b04fa03341d0841f041e1af418684fa8bab0bc4370453593a202c4504420f8b4a083a198c3310705072e29a85e6831b0f0c0e5416f82de063227cc3ad09f1080e29b8202840b0f8410244cd8e6a1332270c3d909c10fc61e383f0830f01ac0c3402d84ae00b22c3c3730dbd07be1ee81ee8af7182c43f45078a523bea270c1550de5135e0f58782894307ac92c414587920512160c3c70d0e1d1a127c6d10daa17520a3c75b028e14020e1c3df09c1051e0e1824f028e0b040fc84b50af50b06127814714ca491407392ed2592065e2e083c925a64a0412a92db24fe031c8f3814509ad039e1e485ad035215fc2f083c920d6039c25641958b8212820a3c1470ea230ca0a3c24f25ae17040a381d3141628dc4ec89ff07ba13843cb8745032a27120a3c1c3096a4b8c160875125a606a42d692810cfe095417a85790792170412792d70b8e2efc587853d07b6051c06d80f303b61e9c3c980e717ba0da461c86e1025a1adc1338198828f09545ee92810cf20f242d684ad0bd61a8c0a386ab029205b43dc81d9045e30e43d3931b025a1e4c0cb4255a50219e433f85ad10724b4c2e08255045e0e52160c1c3096a4b8c3a882c089c31704888887503b6076406d8149095a492c3488ca10a39131e06d8149086348642f542c18386093c2c484b525ae2efc587853d0862132c2d287fb0e4a150c25d8d5b05824812218c3db157630e4094843101b6076c3d287990e8a138415c8b8e886330e455d81a3130217042819219095a12ac41c869f0d4611bc23d8b8f0a0e1d1405881410f2e3a4467b8edb0fda035c06f80dd098e094e01484310ed2203a127c2530b0e07dc127458784a6170c0e184b50b0e074c51d8195906e065498045878b8603dc13b88710bca12ac23d85868bcb07dc5574587821a02140664253869e14ac0e184b525c603dc2be82770b8606ac90c84ad249620e433386a30a0e1d441ba8bbf1576301c29e8b8f06c61d143cb82530bca150c6e24507878602b43a142538a0e2aea127ca3104ee2ac20e1c75b04a61d6c28081c3049e1d442c342c185821bdc2bf80548b0f30cc2c483db0b6614f431385d3029220ec41e91110f32076c06d85870b5a0f242f5c5c1095a492c0a3851c8b0f2aec2c383d18e8a2e3a127c24f07a1179e20682028bc31a8c0b645d5827a12b2127c5c704021d6c12782538ea22efa10dc5890435093e29585d50b86070c07b82530afa0d3c2c4839f0bc21fec22b8375049e37043cb87510bcb068c6038b8f17ba0f5413783b11d1d17861a7839f0ea216245c78c390e8a))) (q (q (ReplayFast.packedGroup 6 0xf8426b879b00a21e4c20883c525a20d647c541258e9e0f7c10284a10699036606c81250d0e4a040a681f722020e7a0a6c02f01b2053409288390b4a14f443786c10d0e4a048808751157630e42628129103e141c5ee84b5057230aa0a6d10106a904962e391010401036609288390b4a1a1c940802f0b8e14f42a4814d02c6299412981511efe0d4406c87511576064c61c41639072169401785c70a9214f434392810ea2058c0ec86872502058c0178151073a06760b58f7e829b0d543439281074220e42d285c70a9214f443786c10b621624825875115a62cac6358bc902520f6c0a684b518aa0ae45fc814106963d9c3cd8483104a34220a6c6270fa2053c5fc8659183d04960178124828f058c2e98627029a0f5c55641258b8e08043ab8125040a126c3ab8125040a100c0e3852903e6171c18b8200824b100c3ab81c702a214a42e382010b6216240a384b52206100c0e381510a5207cc2e3820100a20f6c26b82270f4e1e4c3f2834d0cb21d4461286f106c621540ce833d024a496a1a6c7510bcd051e0f986270fa20f6c1ef83d7028e309218bc05107b612e43d38793062e10420c6c36d069904ee175813b14722e241b7818c883f0edc0b5835105d60db43658d9c88270da450a43fd8d9a47321fcc5491efd0e961d383a517010f4653888fb15f10f1629481f3210d053641e879911f6053457c414797fe051c5e743a183ee07cc53543958e6604fe89b92ed02fa02dc09f87de86631a8c359417da26e02dc96483c90b5a06a41f4824d02fe02640be801d803a19e424b4317909e0c5c2a486fd02d600047bf815502a21bac5814317818a4d0408f83e107fa0d6424c810e861b0d8c1d582e3025a409217ac08b07e10bc632b868e85db022408742d58ea22baa152c6a51b2909f63ad8b5684e31d443ad8b8e833f1d442f5402f833e14ac0cf802f07c6451c20842598d4a0c32121c24305a1095606283f084a71d443ad8b0e849f0f4455d423781f208da09ac3bb23ca04d40bf42058ea22b620cfc02f032b03e495e416383ee07cc538415391f61d145c0414d907620f4888879922f623ec5ea414786da36a209cc6a725ca042c086803f01ad03f60fb81f314d103ee0f981f7013f1d5c537402f828e027c389802e81c70ef4437868705560a9c6fa825f0d6900be01780e30ea249d2071c02f028e027c2e38143019707dc0f98412813f051c04f80a3894e104204fc02f03e6100a04dc745096a4c8a017c02f013e162404d409f8ea22f1a04dc02f01361d44509409b805e01440a385c70e26050c02883bd0ea214f454a8aef0b66026c25a8bc5013e2ddc3a28797222245ec5db86cb166d027e34386b50cb62cda04dc5b30ba61f4441d8baf222219642b840518eae1d445e7402f805e01442c4875114950146028802f013e1fec0a3823f0135027e3a883c4813700bc2c4858d01031d4456540518a6200be3a8802f1496051c3a8802f00a204e41de81d3013e12d494e85c90b96026c4e881a90b5a096494092d304aa19e433f82f508f609f404085d50b0102063928081049d026e2e0889d04de0ef43998503036202c43a283b10f2e1e743cd9111104a032c4f181ab07ca038c528812905aa058c51684cf06c64cec0a48153029a07a406d80fd01f6028c04d825305d9058e0d585c10afa028c51983a114420b841b4915e81c7150c0b140cb87b6067a04fc1470ea200bc028813904e2274412c89e307b64a0433f866d028e096498689e325a616b40d483bd0e6614f42e98627107620f40a4814f222220444118a2d03b6036c06580e30152027c246820508de0bd2065c5c125a61b04940867f0cf219b42d681a90e66074c08f821f049e294424589d71486130c1ca8583032a4b6c065427181621d143ce879b0f32204c412883d0a7a174c2ad8559091a19b495d93210b4a1b04528812913ad04e60e98a0880a31044017c751005e01440a38713164216cc1ed853d02722b2c8a683e12592025460b811f06b2053c41941398ea20144017853d028e1c4c59085b307b60ef41388139054a196460b82c3829e0d8c41942a598be2fbc1a0821a84e30ef43fd8bef024e4ccc10dcc170d962daa107c659182d07465528512805f051c02887130ea2171c017853d03b22bac0e8814314e10746389874501621e5c3ce879b0ede1f1c3e288130f261f6441281d115f21fec32c8b27160604a41b18199041e086c2ad8559091a275c3368514841f0524389865916060f543fd8b270762068c13783bd096a2c642f084310bba036c10786910ac207f619882c283a30ef40e88b270b4a1d0c36084f902e9076638983bd24ce1dec4378687077e29c45938af903a30d040bacb030d962b9a017c5b3028e01441de87510b8e00bc0e886590a7a09c43d391110f2620ec0fe85d3029e12d417f8ac506c6178490c819d0bba01e434f86a3102a02b43a08a870d5605d20e8c1d107b616cc2e381d904e21e940fe814f062e0a9496480950a7a047c1ac8832854b0f6c2d981a515222a8c562853d04de0eac41782cf05c62a1c568870d0eba196c2a18dfc83fb171c0fe4271a2f607f60a18aac83b30ef41f086cb229a2a1a0e8c3db24ce074432c8aad029e0c5c15c8ac483a3499c3bd8ad10a7a16cc551882f0fa62ab2017c3db0b66051c02883bd0ea214ec01787fb0cb2) (ReplayFast.packedGroup 6 0x5b61f4824d03c20bcc0854145956e093c2cb81bc81cf1d4c5c58bd917762adc1d5812701ce4b7458581190e8a06d41518c2e823316e410d40e797b22adc09383dd1876488458583e906b5002e0269137016e4b24059875300164bb496485ad0e66039c2e0918123ce04640d6847925a64b6c0a2851c801703f458583c918761bac0a8852d04f6002c11e807d04d21944940867902d909ee5ec809923d630d42a486cd1f6a09ec7db435b97b22adc61d85b50dd614b40ab82c9829205f607b81e082af049c0cc8157019502ce6218bcd174a0e945fe836501662cbc96e8c7505ae0f3c399817d15ae07d409384f70a5a0fdc1648f1918ca3f9c3fc868509e613d43cc85cc81670b5c1e7873303e20fdc6a687f70ff244443cc87c325e231d47f2835b15ae16b41e4913708b2039c05480b318ca4b3c2418fe286b713dc453906518c90b260a082c9159a3c621a5c2e3034a44d440e433596820b8c5a6432f95fe07ac554431786ba0b52185ca9303d62bb2162c7dd0ac61fd42b082c486072bd40f58a9e85f72b940f58a82811f0c2c17786fd011e308a0abc1570f1d0bce0ac80ba85df1bf46658000852f45ec16793330f4a1c2414b42d586d22f4a168c0210e8a3172164c54917ee3f9a163c14f06c6075214bc7d709f10a1e1e683a707ee1fe40d1812705c60a1a149c49d093e108c23b8022850f1f5c3cc81b9036a0c0c183855705260a1c14b428986d60a2213ac1f503460e9c093827483d3159c0f442b986ea01341364295a47e1daa026c3c90b5a4acc026427d8d0e0efc437427ba5b64aaa13ac59701624c443cd87d90ede0d6c17183031dd613da12cc3ad2055094e1d68e250d9a382a076c27501d9093e5c580b1156d092607b9218817f21c407b931900da02fa09bc5c3026d02fe0ad80be847347fc35f813c844f09bc1d9421fa17e458435a41c987861d0c8a286d70da6033c06386b30c860b420bfc3c113f204cc0bf81c88437070c3cb420f81620a543a2420581ee042a0ecc54508cd071e1e387471b9637ea0cec27304720b24179808a80670f1c3458032832709cc1f382ee82c70d74065c0cb11f5054e0a988fa82af154c3b9414d82aa054457e413f827e2a6c0968ac6827f049c0948be8810301843a8814d027e01840a6808102c601841a7875100c22c840a6802f18c2064c5f787fb18be055c10741938ea201840a68081005e318459083c90f6a086a0b1c2fb069d05360308538827f07ec0f98c330e262c8207ec73321c204fa040c08100c20d3c03087130a7102060a6806101fa0d3c29c83bd010205d40b187fb0ea2317c0ab870f182d05d63a88b2082c70544294875117de249c0a9c12706d20b1a0a6c02f00c21d446304147808e4c4a09cc3a7079e0cba030c75b00c103661b287228197049c16340ad8eae2ed2051c45706ea3dea030c0d9005e171c03080a325a602b417d853d06aa4b24295916f072a1bf427287511aee301a056c02f01b2018405192d30b8e02b40f985cf2592094c8b7914d07c205ac37e875116564a1458140ad805e16c406c80a30ea204e412980d9005e0d5429e806101464a0433c92d30b8e032c5ee87fb015a15240a384b51856193c124414798724b4c360855f0a0d032e2c48369019630e409683fd193a0f12065d2d3250219e42c48055028e12d40658c2a828f05442e9862710760f6c8888bbf04fa075c06d82a4827300bc0308139028e1fec16e841714a2055c32c8a2c828f00bc03083c902720b7420b8a210f6a28b436589f682734b4c2d6802f0b8e453482592bf012a0f848b7821f0a7a33940b586fd06ee08fc0058f7f00024b6c3869155201e3f6c32d8263066a112c60740cba50219e433f814d25a5028e01780d900c2028c06581f70ea21c4c55d40cb814600bc06c80610ea2032c29481391576093c2e2879b0f26209429580f7028e2f741e187fb1872131409489d70d8248643a14147824e0da442a8199180e05244224139805e1c4c03040cb8e260d52051c0cb005e036403080a3028e094c3a8824f0f2e44440eb84b901b60f2c1ed8bbf027214aa0a3c02f01b2018405185290b8e0ef43a881470a6a035475285490a9a134c2d2843925761d0c33c916f09e201547488ea10c5a193c4348ea6828f01842e381470ff619642a4841f0dfa054c5388ad102ae2ab20a9c5290b12054c3a287970f3644443c9882502c62c9c581812910a9058e0a888411f6e306c3828cd682a70b545cf8157170d051e03083bd0b62051c5388aa30f6a058c5564147828e12d41de85290b12054c3cb879b22221e4c0c983b102ea2be45f3815109720f2c1ed83fb175e0d6412c92d1267609ec0b68bf482eb0ef4093836910aa0f140ba419385aa2e0409383690789051e1de85290b12174c41e879907a2054c0a8814702c71b2c543414d8da215fc02a40a387420d541de875117422b4c59587450f2e44441998c1f0d962dba030c0a300c10496102874f0a2d028e2e380a30401018617e85290b8e08040cf840303e605440928061106a152432c819c80c3067c17e81250ea2179c1d5840305fa05440f981a50b8e08048a6849b07960f8402884b902d613bc13787a51a460182092c40303e6171c1008125076e05343878382829b07cc3a7801b1bd20812092c1f30b8e08042c481250a2e0e0c2f388fb024e)) (q (ReplayFast.packedGroup 6 0x7417f86590e261fec5978c6f1846485c0f08ad6803b002c00e80c7185e1fec61a8537019e36b406f80a7156e0ec409481450f361e4c075819b00f24c62075c0f70292039e00583c30861037e6218c030dda30d429b858f0e5e1bf461d85490b6a05542628e07145e20b43b687eb10f211bc6c8869101ee171425740cf80161fec61a853718860e541f48ab7076204a40a287971056445c2da86eb098a0b2428540c78ea6002c3fd83a7003a033c6d680c7218631bc6118ad703ea050c16b8bcd01ea0fac0ea814902aa34f463a40c78362031a067c00b0ff60e9c1ca83e915ae319463781f50e8a0dac0ea879902921fe409c8bcd01ea07a40e440c78016319456b80fd014e20d49648c230dfa31d46f88c6f0a9208bc099852d02aa14847db8c59194a119a00ec00b01ce037c5dd801d0ebe16b4969928102fe1b5c36980f1018e033c121401d81ce037c5dd801d18062c2c6218c2f0016322c3d287990e8a2adc0758b5282c3410c0f740df81ce00746018b0b185e002c1e18733055e0fb406f875f259244dc0d492d3035a4a0206fcc430dda002c0b080df156d05861d8826f0b720f5c00583c30e8a1e5c888887511521d2c06d8691056e410c0e8401d81ce2c2c00e875f18862adc61787450f2e444400d8c3b027716e40e1401d985e4b2408f85ad001605fc09d8c350b1e310c00e8c3b02ca4b4c9408ce50dae1b4c33c83f3048a031a00ec5b902a21bac517882d1046007489240e7801605846d680e70ed61d4c1d387fb165e308c56b831d18dd03ae96986d32502031c15280eb01e2059c96441ef81f2072206fd2d30dae1b4c06f41ad85220a7a0b0c1610ea62f3411b8b7282c30b5c1e980e70ed61d4c0a1cc6515ae0dac27b40e780164b4c36b86d30016037e2d6813d20d605fa05dc73f0daa1b4427d40b784de0eac289820f115219bc10680df01ba0cb2059c2e304a5028e611834118dd023e2e081ad0175007636092d280170074389808f15d2002c5c28b7f014608fc08991bd1749028e047801d00162e143898ae9029e2dfc1ae8b9d0a6e028c54681131211028e00e92af011e2e7429b800b0e2616b495f92d323022e947ea81150145023e047801d255e0ef4389800b016e039c2d287430d8202cc54f830315ea2fac6f68bfc816747741d582e301661cbc1ec81431ede1bb4185826f0fd20d2c3ea84f914d9050e0a184f90faa1f74888876f19161d1458e40b3a42e2b5c059913b09f1039e05b92af077a1c4c0738161153e0c0c57a8bf103c30ec4163416187b21cbc8ee83ab06ba0b8c0b08f6f0dda0c2c13787e906961f545368259164505860a182d10f2e1e6c88887d9191613e43668b22828746f453640e7a42e2ff41ae823c816f4abc389914d0b5a4afc24d92d3250208fc7ea8095226e4bb41e5811f0d8219b48f383590152039c0a180b717e1050e1d582e3060e1f543ed87e10f8a050c57686ed1039050e13782990dda07ba04cc39b0131039e5fe8bcd18de31941d582e304de0c342c785370589023e00e87130016023c19792af25a64b2461192ed0e2608fc7ea8c1923ce02de29b80a3828602662a48ccb15ba3eda047c01d00164abc60983bd011e02642d292bb0e8619e402a8b4d0ca20cc204ccaa90e8a1e6c41282d517a60eac60c80e70a6e080c0e583770f82102c60580790cb64c6c236408fa55e308c0a182ee803b345c8198099003a2adc09381a30016300c0478375188602dc5dd81ff014502de37683d90e5e2adc09381a305c60d741d5826f0bca1fa43f187970faa220419d814509f230ec0a48c2f0d82170c0f283851aad028e6018c430dda0f6439782e306ba1bf461d908b09c202dc3f14099803a086c047801d00160dd410b875306ca026411d80f51a6e0a1c09381a307d60f342d2824f1a7a05240ad816104ca028c34281e084cb0b8c1c08557224206fc38284f8849f0b8c37e8df118ea374c42a80b70f2108ee1b28d37050e0b5c689421786ca05045668d0701ce0f341718f411a6e22643a98c6e81cf2b340a083ab1552306436685371c2e457c3e08f510f360cd403c854f0fb2196c5008308816f0eac3eb8ee30eb9028e56b827518c9023e00e876b001636b41ba8367001600743b580a31b5a0dd46a88d4f0e663f84026808f042e2a2c8ee83ab01320b8c3f487970ea602ce56b874518c902663a98c22811f0a0c14282811d3e3fe42278fc6809b05045668f1a803b345c377800b003a44dc05b92ed25924b4c94086790166479c438401d811e002c026801d047644dc05b92c906ea36b496992810b56454c04c8fd501ce300c5858c43029e1bb47d4401d811e007411dcae503e22d4a00ed137016e4b240058375009a0fb400e809900fa0994039810c803b4b241e481a90e6600748c040b380aa0264328807d0571023e00580b32066023c572869d180646f462140b3a066002c6d68375011e02cc12792d325021b543688679004e194411d40a395ba05ac051424f847a09363a98c03237a2c2a11ecc6f165e308c0968537029e0c343ca8198811f09dc04740b380160dd405992d325021b543688679004e194415c847f10be1aca059c04d00160dd496992db1ac2196c6db854f0975002e3e980b300162d4a10dc75303ea2b5a073c1f11a4d02ce34e800b846e405c00580b3052a039a0f0c0bb0525) (ReplayFast.packedGroup 6 0x16fc07d4033801200ca07dc2490bb103e63ac832281ef0024953800a81eb03d457986c715ed03d6364852e81cf00243a98c5881c7038c5b686c9167d038e36386cd1685037e1c783fe819f033c3a6875316a9033e5ba875916ad02de0048a5a8167002479940af80122872056c6eb016d029e3a68b0e813f0024660409b80121d3452d408f8e720802040c00914b101de00489f280c300245b94055825a049c568400980aa0024071841080ab0024295405181ce0caa017c06d02d100260288055001201841a68077255e00ba030c05501c6015402882fd005e4504092858d03ee249c3cb911100c21d443ab853d06d22f3c06581490102100c2d983db03b611cc2e080db095502061f2877e80c3014403082fc80ef014408b40098632002202ac75b0b8e0804028835500aa16a43998c9108e603b4047405580a200bc02a4061805e03e437f405580c230b2028c05500ee412c03b8055015e14a404081250b1a07dc028834d11f6049c07b87970f360454888879301ea100c0eb83c501b60d642bb91c50712124a03bc05500ee0204957809506e215da03bc055015e029c04092af01360d3407d80770f6a132c056858d09ad01de07d852901be027c07b80768137129c02ac50101661d6c28080af0b5e149c1cf80cf010207dc2d286850e7e026c971841b08ea015432786b4819f033c057839f0a4e140c2e381410a92044c05d81390ba23d7a09cc4c50a4e082205dc0fd03c5026e2d2883904e2026c1a786850175026e2c6809a82671bac3788c0682271d4461c40fd824e04b455940f782aa058a057c0f7079202ba07bc5c70402450404040f581ea05b206cc1f501b103c62c98cd681db03cc44840a785ee029a004c2f70011018623e8060817302e407640eb902a1772073c6eb0de22ab2028c0810cd2171c10082f706320142055c6eb169d029e053805103e6039c0fd81f30b8e49140558061160d014602883b70e1e014420c80a70012140c0b5805101ce054429485c70ff60fe2073c0e30805014607580808013002407880e305f90026004847d005d002607b81f301e200bc07b80fd228201449578659024a0454073858d06661e943cc800901520324988819e8013168c2e08fcd22a219b42058009035e026497a40e7805e4abc0738112822b1d4427740e7a2824abc09283db0b66224406d81db0f4a1e64010819f01ce44aa089c75709c503f6078802f255e104207bc0f1014e05d4957840281e31d6c1aa802f01d719a428040e787220e1487e81d281bf162c2c68a6e80a3037c0288757175a038e957808081bf01443ad8ba880a3014406f40ab81561daa06fc0df0cd21d6c27f40df8eb601845dc405181024abc02840a78eb6029c06783e5228e0d3206ec6c71539033e3a88bdc818f1bac1a140b78de228b2053c0a701670f0c057d2a10101029e2e389110401028e0648689256217ba04cc6a308e6133409e80af0842341202fc2e307aa46a4251404d8b721cbc1ed826f07561d143cb911110ea1fa46eb88a905c20b9c172814906a61b9c3a586950d260adc05b40358b720f7c382874a8067002c10040279ce23fe40c18f52802304548da400b8016017c008401d8c8a009a008c0dd0022412c005801121c200743bd871300662eac5e98bfd153e2fc457a830319de0d8c29b8129029e16e44194033801621bc3bd8fd521c2050418b804d00161dec38990e100660264566925f006a0eb42b38569065e306413381d4809b002c870877b0e2600cc5668aa9006b1bb40598f5680672b5c90b80a2803b002c1ce80118016007412a8011202e0dd402683f10aba01240088273078e06ac14e80f507d600d435082cd05a6067401985fc803b038c06f8bd9003a310c073800b0d0e03dc259810b072202a405380cf018d039e3b5824c809b20e43b585a50099038e0058687078e038c06f80e71615037e00e821b0ea6037a073c3e901ee05f40af815901160aa4155810900861802071c1cd01c62eec5ec8c2f003a2adc3b583ad024e165c26b81b91876046462140e38ea607c406fc01d00161a1c6328bfd15ae049c202879b10721ad44128b730b4a196c63781cb18b101360a0804d1e36477c54f40dd84fa002a008c01101e20bd40c08192819f1a1c2d280dd05821b5406740dd8b4a1b4416040cf82f604f435740c78b4a071a059c52301c5029e55b8c03186a0d840598bd880bf032410c401da1c2002e00583c32542002c00e805f0ff61c4c5ce8ae90cb20bfc5c28a8d022604a40a783d70a6e0d8c41985b91749017e68b801d814e002c00e86590e261fec06383b100be317460c8b230b2e02c40f592691915017e00e871300160bfc02f92b505f5017e0058537018e0ec43fd80a705a21e5c3b7911100be0d8c64581d5032a1f1c00e871315da09bc0a480a707b2002c3fd865901321cbc17f91dd01ce036c07981fd0d221acc572865b0ca20dcc2a7915520e5017e063800b003a1fec168879b104a1e5c43a91110e26196405382ff23ba0bdc57f8c131152033c02f81951765017e37491111bae052c454805f07be257c1d8872f04de03743f481a70eca1c142078d08819f036c00586590e262bfc1ef85b90e961a4406781611765033e34883b104de0adc26e8512818f002c00e82ff256a2a0a04ccccb02d62b742a486fd1f6e14b404c40a78016)))) (q (q (q (ReplayFast.packedGroup 6 0x6e658481eb156905860dc8ac3254e05820dcc74d158906be0e881af254e30320d7c74d181d069e0f881f51375067e0d8818b19a22f920cbc6fd00020c7c37586f1181d064e04d8162825f026c09e40b78392026e3a680768103026c03b8677016e1d3404083bd025d06360a4888e820b0edc0c640af835e06e203bc077015e002c33b40af833e01de03b80af0286129c04040c5a23e13e2057c077077a002c8e881a680ef073401980c5020a01dc21482ff044501de03b80b70b7207bc0578203059d01de82580b707be16e43fd81c303de07a40a7917b0f4e1ea43f2887b040614dc1b1833d0e9601dc34882b306e636342a79088820b0204062c1a50016072c1eb814f0542064c171835d053e07ac04a81db093645340f18391024a16e415183370fc61f9c2f287a902f607740628025032e036c12e8104854716e40f181cb029e0f5c37688950fce1f943d4887903ba0afc3a5429f8016072c14f82a180164ad40ba4033806619da14fc193237a0492122c127025207ac579414d848a0534608429d81ea07ac36482998d9a2b3a14acf1102ee3902149c127025a01543a68ace852305dc71f4235828208d471142878bd210220b7c14102dd09f61f1827c850b167c00542838e9a2c9a140c3e704fb4b541ff40b38166064a13dc59d08e6177a0cfc19f0ea6049213bc537189d03f6618874d186502ee05d80fd152d09d64e7874d13a109ce90d82718eb24b1a133c26904da0d1c240426594821d3452142558bba47fa0eac6df028212f48d68f54837b42a42208e6c832b1d34089417d8d0213aa08ac74d0229055e094819481ff055c07f84a70401055e07f809b010103fe005867700160954057826502ae049c1d683bd255e07542cb80ff0ef616940be874301621b040de879b0fb213e40f7812f8d9601da07fc00b04ca055c95781d50b2e02dc3978255015e0da409383ad038614dc36680ff03d20f74133887d105204bc2ac92dd03de080c17184f90e96158c3ea87e10575099e3b884f925ba07ba132c00b233e19da12ac25504b3129c0194255922219da10dc12d0435093e07a81f1083909362b48f02802313cc008423f847e111447841739f0239640b98f2481570cfc37880aa849342bc85c84851d8509160a6814f1635090e85e8ec7090a42ca11fc8f10876111c73c4007a10a109c88d8006847b15ac937423b86d24882099c1290511031e0638133187d08de42c923a82db05b4547874d152105b6953816c845f096c98f422b8fa60dda0d7c6ed035d088e04d80810446412c0f44223815e088c0be919f034e07bc1af81a5016e080c397814f00bd088e04d92670101086e1ae82e30d9e3ef2013c027043639640c28e3e843706240c78f248433187431186b4842f050c107c74d0279027e04f81e2841b17c49084121a1e23b5424290de806300c4090420988c20114215412188a60482004c0091599081e0048d3a8017002400542038012224a0ffc009227907f600491ae83f7002467641f780120a820f9c009135907be0048a2883d3002450841e380122f2a0f0c00918c5076e0048ad483ab002452341d3801212fa0e8c0091815072e0048c208393002461141c78012312a0e1c009149906e60048c18836f002463641af801231ba0d6c00918e9069e00489de833f0024620419d8012309a0cac00917e1064e0048bfa830300245fe417d801228120bdc009174505d60048b7082db0024546416380122b5a0b0c0091581057e0048a9e82af00244e6414b80122a0a0a2c009096d050e0048b2c827b0024597413980123192092c00918f1045e0048bcc822b00245d2411380123162084c009147d03ee0048be281c315048ea40d388d611a42a382f881a3027408180d0817300840f881f514dd028e51a80218012008462080d3187a049455c81eb006a2c32010c009188231140698c3d006a2c341ef8020806b16ec07d402180122d54620813901a630f42a08c37022a30a40928ab90b2604a4622851f0b720b0c60280b9006a1e5c47d802117b62e34175836f01460ba461886c10a6500d60048c41017204e40698c3d0a8230dc08a8c29024a2ae40948c450b76444443a88a901b600d429991fb186100d6360841d006a0bac1b7869105d227c47c786b30d6211e417840b98012310409c80d3187a150461b81251572164c0948c45104220a488887a1115206dc06d80a90212020c0048c410272034c61e8541022a049455c831b0171034e0048c4101a6044c58640d3822e311461880091882034c11590a51571034e0048c410f4a208c43281390a3e04546148c37024a1314206858f040e2ae205fc36902ad02e60048c31188204e42a08115084e30a461b840d0172034c5c640b98012310409c8541022a30c42138009188204e42a08115185230dc20681b1025204f405f80b901c22c3209ec141083a1b7c7ae40e18a3e038462285b907be0b0c602848905d62d54894836f07220d4a070c2230a3e0384641878b0d69038662285b907be0b0c60286f50dee038209cc0090bb6310208ac139022a2c3209cc0090272050c61e8c410b7a15ac5338bbd0b3630dc0928ab907b604a40f5813c828700241c98c40827b0024620859b186e16142db81510a4a136c403870b106504e600491ff1881049600490a51881045e0049339188104560048c410227) (ReplayFast.packedGroup 6 0x79c0c38eac83cf024407f903680cf024481b86310376079c15088492286004e11b886d1d5a019c0348f87203a004c12b8f2f053e40ba150c091206e18c4305826503750a6e0e58091206206ec81b8503053618c4113429b8376024481b81e78c62182c406884d04c9072e0e581bb08be397c02e8091206e18c4281823b10161fc40e980a0839706ec22f8e5f0a9213cc14d8f2e8377024481b81bb1cbe074405041bb812240dc0dd9031243a1c6481e41bb812207a481b409183ce397c23181bb0142077481891ef03960114797854101ca01ac0488fc504c6061481741bb83ce397c23181bb20620774050429f830a3f120ddc1e71cbe118c2a6889b1ad206ea14dc1831f89079e050820908ba40c401881e7207218d493e41e78412074c8d381e681c307ac0704297a6722c7a144c74d14910a163a68a08850715143c441ad850603dc592413d8ea62c9a08bc1ad027a48f408b4277a49a08da00ec6b70039015e322805684e71b0488980e283db274c4de81ed13d1078e13990d103c643a2139c1f903ba4362138c20303d2434206fc38701bd026e04d806080f710e403d4265887219320e9c43903a508fe21c8414847710e421a4237887210ca113c439085d051621c8144803714fc00d422388a6006a10ec44d00350826223801a8407111400d41f98886006a0f7c441003507a621f801a83c710f400d41dd8876006a0e8c45b0035068e0d18226839b07ac163417d8b8205f207fc4511e5900d601a80fe801747d400541cb8c3a0822026c1a3009907261d78304837f1d4c3ac8c6681971d6459840418b420714020883e818b07ac09383d7029e03142a88296818b0da406280cb0e1206fa0e3c0710a39070e146861105620b6c3e687cb09a2446428241398e9a04e20dec36b082506be4f4875313ed069e0d389d903d6271200bc00f002e02420d0c08b0ae506760ce8aba833f190c06c40fb81f6006a0cec129187106662438c7a80ab01545514197801602020cac2850b3e02020c6c623232d062e296829a82c3049c0948b7c82673d547fd81831ce504b610c842c815b02b416e41138dbe0dfc0718f5482130404083ca5d0ea628d2080c74d0eb228da07dc1bd0876111c73540e784923af42418ebe81b311a411f801a8053103400dc01b032a09ca00dc01b03f2129c014801b020e006c0fc8713219100a6014801b01fe07e2014c01b03f20f942e1933702b612c40c6871325ba176c8f4851104ca03bc014850310b2025411b86df02020504203808301f6390482687bb1e7d006e08480d9110e0364389801b031a05840898c470e8a039a089c0d9003606340b0848f0226440446b4113894e0362073d101172d036608492a701b10386093823a81b3006c0c6816101b20c4c47d8597188e385c6268369024e2c5408480e702260f6c070922118a5036606c801b021206340b08865033d0366099819501b2006c0c68161025a316a099cb15032a042406c8659035e322c3d387930bb6025428f83590e9a0662096c591189d036632c80d9032d006e00d8133025a1c4c5788109026604b438981df0d821e6c412818d02c21fec58880f1043a2c4a096c1090266077c360879b104a1e5c888818d02c206743fd812d189e09dc094859309be15648bd818a825b06743cb911102590676099801b0f2e44445f38c8b0fa606ba0cad2a70211062e32c81ae8267062c0998195021106660c68161162e31340a79276826704cc00d818d02c2062c58c8c5b17ce313c1da8659058e06ba0c5c13300361e5c888874d17ca2c5c096c659025904ce3cd8793021216fc2ec85db0b36147c0849335029206340b0854b25ba14440d7800106c61bb40cc8129189d03668f481088037042409991e901b2006a099c10905ee06340a0810100361ce436f86c91e51006e0c5810905ee063400d810102821f4c36f84071e51006e0c583e1228e04242cd818d02c21e6c3c987972222049c1b4801b0b7e4cd467585d68037316c58b8109003604ca0c5c18b035e0b8c0c68161075a0bdc3cd87d902120d7c1a0819d0202070c626419d831606bc084879b0fb21e4c0c681610b36049c27c88550d82077c7108c52831706bc3cd87d9031a058436484f88213062c08440d98e9a03620cad1e901b10636852819501ce06741dd80770d962d7a0c5c00b18ad039e3a9818b18b6039c2cf89db01b1062e39c8270825b322c0d740fb82be03ec080818a81f703ec09681c68317057c0c592d304e5057e0af87050e323daa0afcf690e1a3dca099d1e918a5044e5e18c2904fa2902080c11f1e16062a06cc18d185609c462a815f02c206346158107034204cc58c811301b210144438c4881b307245f381a1022604cc58c852d0f361e4c06c8855029204040d741c98342044c2cf83a907861fec3a18c4f0d82164c6568cda8343049c09481a082671d64144813318b6049c0d0cc4f0ff62f9a0c6c15f02c231542968107022606845f38127075a0da40c68b1902a2488414d888f06fa1e4462d87d7038723ac0ef418d83422f9c1b4815f02c2049c62a852d020e044c3899335031a316a0d0c1070cb2065a083c11303f24a8c08385da82bf044c0af81f9233e16fc61591f504e1057e0cb815f18560eec3658b6282bf09c462a81130792068458c855f0511055e0a8814f16950026004815702bd)) (q (ReplayFast.packedGroup 6 0x50e953800882773dd400441398ece002209bcf0b001104d69518008825f20140044127a4a20022092c4a5001104668c18008822f07140044115a3d20022076d1f5001103963728008819b452c00440bf8b76002205bc541001102ce2a38008815f151400440a98b7a002204fc59b0011026e2df80088133176400440918b420022040c59d001101f62ed80088047008c09b80cd24c101ee99c800880ef080c10e8e8680c32194004405fa4e20022029c229001101368ff80088067429400440259f5607a47d84009801200cc01292b5013500960048227025e02dc0598025018a052a012c0090066020404a835900ee450409c8595032e126c04f80b3075e089c09781a5016e00943968377029e013435a866d00a60434456807d022a04d402f821b015d014e0409141032e20540298103011247940ff86df0339014e2aa8268809b00240198081012a01dc8a08139229a0094355865b04c6097c2b2810f022a039433881b8804b002403b872d0102089c0cb86b10d6619b4019812f016e06940fe814f01364ad405983af05c603140a59141229a126c09c8391012a027c2ca826304be043401280db022a09bc8d491270f4a21ac451807b0e790026019865900660f848a6804d0012052c11381eb041d00260408033009a0f848a6814b01660a0411383130f2e4444004874d022d0026026819700660204140809f039a02441f0914d0296089c0fd80b3034604e418987a110e61e6c3ec8797024e16641d585c103be04ec03d83690612466c030866d051a0dc43588d9901320022026c03301020f848a6814b016607340cb80910756089c140809f028607cc09280bf03d60ce4029804d03c1014e0a58227032e050c0f58119010203b423985c1044e065c0a181eb024e23ec0da8e170b0a02a40db8053093e13340be404d809a0dc40ba40b3832e02ca0efc227032e085a0e6c39d006506fe94381b1808a099a0a9c7050e1a3ee207ec1bf01f902b63a681b103f202b40a983e5220221640ef84bd235a0e5a0a9c74d015a0ed44f18a2d039a2942056c08103f2165c13b89e303d647a416e816b02a214b40a982dd02a228b451080ad0dfa0d8c7d4837313ed09de952808083f3292c1448a1904ee28c40fc89c9050a2774040874d14921fec9288a45140619641d881cd144d0a26144827714610a26148828513ba292c8de828885230a144ee808103d642944e44289944e1d341f0914714910a16525827714621c4c14442778ea6292a133c04b021d096637589f683bf077c16e8a09010216ec3a691f5140d077e12c89ff03be27ec95a89e484b31d4c50441df83be0a1450341df8102077c504825902da231c2528f0b25da025497c92350bb509661d680bf0e9a27543898a0684930d2499a423b9492273c0588a06846f01a413b422784b2020210cd08517be1d8a0cec54f033908560a29293047d07e68528080837306e40fc408f9cd6060c7a6401980320204047923f00ed023e8cf808e840f167482941e383c63ffa100c201211907e60fc90ce840307bc73341f983de3a0a0f1c1ef1ca906ee1048e52837307741048e7a835b040c782419d8326078a0c5c1b903e207d4535417f840638f2070c5a102fd02fe0f581510b6e14b4070812706d2062c05f837d0f221c148c5405d80ba3a140f790d083330a64550405d80ba082473e405d8446017205dc0bb028210747aa40e784920664073417382e606740c181711c9106761488f0e83232fcc0948aa082c305840b640978cb2025c0ca8108812f196496e8191032a079c04b4181835a07ac0f88ab2812f06042ce859b0376064c32c8191032a15ac0bd81f91ffe0824729809704023c740ce81bf00ea03448d941f9830206ec2ce859b032605ec32c8191032a07740f78e55012e3c7c0ce81bf00521d640fc419d80421d340ce4201830216742cd819302f61aac12a40978302166c0c881950ace15a46ee921f09b235741b7826102ba147430d809683f31d4c63841e78172076e3ac874d03972aec0f58b0e8377176c0c04193856a139c087417b82f6080c0ee9002832316840c0c659032a08020a5c2070296064a0b1d0b703d242a20a5c14b0d960ef40b1874d03b5002636f8009028207fc7aa417b9ffe07a480441138282044a072c21914e5024608a817a80f70604364812480cf44ac1dc839108c901760ee8e848027019c72f801300ba40d202bc057046d019e03d809100ce089c40587f10142074c03d4091802640d431c863d207e40748ca8c5080f7004c81a81f90141019e009852d206901760c88fc480af469c0e940138142024481b801303ee3bd2009c07b1d5a015c80e80131cbe072c0dd80670a8e028404890370c62017406c866b2072181c1328987108e039481d407b80ae40740098e5f039602840dd8091206e00ac318805d042a01ec81d877501cb0af416588152326099c1a2823b0a1240fa02bc0131cbe02840dd8091206e18cc02d80e51d5a00ac260807b20621de490a87f1109a05141328215090e182431d903b207240f481f866100ad039600980911cbe016c81b86330376019c2a380d90cd640e430382652612211a009c1bb00ce15140508091206e117c07290310c1618c426082651d5a212442381872286464c00941cba05e0244393903680cf072c81880a10122036414d80e500ce) (ReplayFast.packedGroup 6 0x19ac05991f6806313a4119402388be118c00c838d0251006600c80bb05da008c89b82408047008c05d801903160bb41c6810f020204ec36f80c90076063412784630061032636f80c90a5a107486040c98dbe07c409e80f50a4a430205dc019034e44dc08440198202026c07280ed017600640de81d48177026c07680e502020bb400c838d0225008e08080af03f605f408a8197012205bc0a080bb25ba115c0ea808500fe042c0748022817705f40488115028207ec36f8101034e0bb41c680c9017504061bd82ed0266026c0768019020104ce1bd82ed026504be18785f70df104a674f8ff71fe603fc7f8411f8b32165456540cb8ea6032a08dcb210e9a2c7a082c12f03c502f604881a2804b00940b8802c809f06340bd4025804a0774027408d833a0232043c3e902b20792038c0711f5607bc72340718412058a02ccf5903de38e2027c2290049004607a829d03d62a743638aa0800f00fc82c805900c2001c0b2815d0022021c00d4011a3b6004421b804f02ce02f403840878082018408f89ef025226f409b81ae8037006c12a82091ec10166030803f0082416403d8425050e05b402c4071a10a07fa021c0a90951001e01f8061000e068c8b286b4800f010c0ce8006808700fc03080810ada109a003c007007e01842b684fc800f010401f80610492012c15a8213092210ac2f4811b00a6001c0218495013605aa021c1ab02d5001e0308ef30a1a06ac1cc81a907160a3c003832506ee07840f68d62808300fc82c8061021e012c21585e902360ad4086805300e2021c0da403f81b205e41ab803f040a0d5c0219331002e018465c8105002e0d5c01f817b00820902082c02d026e04141bf402d805a085a0bcd17701b105b612c82dc82c7077472241338066069a006c6a70019023e0478162808f011c1004117822e07a2098c6eb039504be0ee81ba82471a0c28c411783ba08d2088c6630d1d023e0ee808e81930fbc0fa81f1030203d47988a62811f080c856408d820606da03bc6ab034901be04a80fc80cb00ec0ee803b0a9602fc032806781220262032c03b0072152c03292dd034606ec0ca86df00ba1cec07a81eb0331019601d854b007201941bb8375025e161c0d1805d01221cec0cc81dd037607ac01a80f480cb025422b81dd041239aa023c1dd0412399201dc057004d00c685890bb218a03fc0fb81ad1d89009e013845d0d69009e086810f0076009c05780b3260a01940188067012a0e347f88177011e3e94023806280cf043c1bd8377025e0f840ce912b07fe45340ec82d906fe1b7c0718f5c80cb04340878065025e025436f86b5033a0ddc03381d907c20ffc8a680e306fe0b647b1406586f60e340328ff3008e018c0bb8fa680cb01947a7818f1e3d01960c181891fe500ee01380b3021e00ec09780950dbe415435a819d06ee38ac22e806703b20f841ff914d05b2038c74280651cf901a6149819080cb120c107813f1c6500ee059805f01ee019401d80b30dbe01a420e836b07ea3942034ce5b026606147204065a0aa0dea01dc0b300be009c01d8e351e8a00c47a1845d1e8e1e04009806501a500ee01386b508ba00ec034803103063f92034c1831fc500ee7338e650906183c01d821480cb49043c240278166009c02fc0330281009e02b810f00be015c0138137033a415435a810d08ba019c04e81d901ad009e02b802702e60dec1ba83450cb6007c06c80d301921e1202fc057015e4c641a8817280af118c35a404580d2015a01cc039037201848b092870096017a01cc0391d06080c744403984120874876402f821a07e2016c20303ba3d6a00dc17f1c71000e001801b0406086a00dc003003600b410190ea805b0164016807b09cd00b6000800309e6019405b84d300b205c40c28203243a011485e90f71f660d5c016825d231a41f4050802f213a0c0401c812302221eac3d891190f1a1edc0988f070366040c768406584063d9202cc0770007000c745820921e1000e00190f103ba437c02280612109000e87881dd21be01140018fbb00b20234996806f1e1241fc31e8001039e4834850405980063eec87881dd21be0114032801b21f2428402c8f6b09e6476c779847d20d200040bc90c7049a41fc0e18f090206086426a851d0ffd01660018fbb02e20002001c01b21f243c40ee90df243a43fc022905900da463402c8f6b0006000202cc4f300b2476a001d0a100ca047c0c290c704ae2ccc83f9069051a00e409180030f5e0ac43e78f0905be040c0fa8117055205b20f4c1e9212d095610e82031c71093603788b281f303e461f874d0041092604f8081056908f624181c284732c043a68b02831700cc0c5402f90c603bc017415987d2056413c4101820207d413a41018202028a110c22103ba080c86e4235a11a080c8484217842e3d82114c2031f59089e0c181711c9507a60f4908c844309c4877421ba1e207a4869421783d23d620f6c09503d9083e0a292931b75081e24290928013092400441ff840e0022070c0e1001107f6885800883f70a0c00441f3852e00220f0c2730011077e11080088083010400441d9908600220e6d1d30011071611a8008836f46cc00441b584f600220d2c2550011068e4ed8008833b08f40044197849a0022069c0d3001105f6276800882eb0764004414f847200220a5c3930011))) (q (q (ReplayFast.packedGroup 6 0x2cc36f8033011211f40098463012a04941bb814107c20014895868f0c0a00841bf80e31ec500860e9881b109a016a006c03308fa01f422f80b3010a02240128eb7001a0dec1bb8125002a0f8401b912b228e0044913909b040e3aea006c07d08c6009422f8eb7006611f400980b3015e021403f808901c203dc01b803b001a010c010803f01fe466201fc7191d7500ee1bc801503cd00de7f28fe3090a3a72019c05700f9004e03e845f08c600fc046801300661ad2009d0971d72424401d8145006e083c40b80132286100411f8613213d00ce0a1808d0216022403e84630d660af422f819d019a00fc05980af010a01fc004804b07ea017c090804500a2010c02690ef040a00ca02fc07d015e021400686fd025e028c00a811903b5011603e846308be02340ce80cd0012042c04486b3057a0112028c37b06f203e407080150261011602f8485008a41d2025c04b201100ce092803300221964028403383d6018c765803315b5018e02f80b115b5017e75980458c720112026c6b3024644ac1c7814e8097400c2428ea68093117c024403384fe0a2c0194049833a033407b8008807f023403e8463004a117c85690b7012a3b04242819d019a03dc07e403ba12e3ae4242909080674adc050403183021b1c05c402f9652075a013c081138602b4515402582860d6404a836b004a1d34051402586d20d8c1b58c0717ba009405f80990296025a012c36b0e3a30fc012882d1046018461c80f100662aea012c36b06c61c743888727187e301c012802702a208c4587402796ae00f432d8fbb1f721adc955851b0c5a08dc7cc4025987e052401e813b187228bc2db8b0f247e28da00ec6610039008638c9092803f032c0538020802b026c043400f804a05ea000c09501be00c4026809101a2027c05480ed013a00041db83b905b21b7c06a801501ae003c0258049003e00fc0b4401f815203b4026809f0dbe0244013802f1e52017c00f80e2805f013404f8091015203b40b08069027e19c401781728003013404880d1013e027401d80d501ae051c025804907fe0004017c02f0bb9017e78e8e3104463c7a013c011044e0a52000c3e12412013404f807d015203b40008373004e0194038810502e20162000c04d013e0ddc8088d890d6a08340ba80010156032405d40018156000201dc04d0122034404f807d220633a4079808b01820ffc1c8805f00760be4153405f87fe0f841c8804d013e02442b785690152017c026856900fa177406c86ab054e1aec30f8455023a4a440a7405f833a014c076858706e6071408e816b007f052c02e8011020900c6026809101a2027403980312256035406b827d0096067c8aa8fc9049500c61f080ea805f1aac06c400981fa00c435a86b3001200fc5b4802f04d209ac312837306e247842278bed182a4404092811b018a2b22017c0fd00621acc004802f005900fe07e80310d6a1acc004802d0e9a2dac01f802f81a609b41b88815005d00fe336826904d6082c1ac837306e2113c5f78c17024a1b24171811f039100c6016865b0e2900260fe802d01fa002403e809500c2040c04280af08c6049435a800d008600fc031814123b2196401840438dbe100491383b70892216201fc07d015e057c09f83b70cb247440b58031829a054c0158fba801b1bf41ce812e801300b409d806b01fa002489f809506e6017a004c0fd001200fc04a400981fa00c46a0802d0d6600348ec83e5029647e442c8008807f0c9c03e40098dbe03f409b813f0d660034004815e806303f409b80d1005a196c82a86b3006204fc36f806f06e2097401f91e1055a057a01fc3b92202143a018c3730186010a016c03f01fa00f408a821f017a00c404a826306e6050409f802c80870edc1fd838f0aea333c0e091e30d6500fe07e803d017a0454018806f06e604fc0a08587043e07e401f820900b100fe0a08e411c62129c008403d80c200f2018c0fd0086018403e854b017a067410f84a7034a00c4351803f0d56484405281050072017439d8ac903d607ca052c0fd008601f4030821f0a96068c0ce8031007e0694351865d0c3e4844355827d0ad2025412384a70b0a02f405f83590a3e01e4831921f014a14740a492090cb20f8409f83ff0126066c1d180dd00221f22052c0fd0086018403e854b03460694351821f033a00c401f865d243e187c90886ab04fa15a404a8247017a0ab432c813f03c2024e79d8f3f1eda3d741908f62807f036401f817b243e0092021c04300c2087a021c0fd00861a8c04980d90d56484401c805d0e762da2021c0a90d66073435884ad0086177403086190af2044409a854b0f16071c88180a4803b188400e40dd83321b2406e401b8d6a00b40c6801a816b05440aa8238807b152c03e403181e606da015cfb30056393422f8faf006203fc74d40319f6600ac726864b030e00c47c9825d01d100c6318860d0056393422f8faf007a15ec13284c108fa21244238e9b22ba464c4e0822504fe484c773402b80563e4c01880b4805701e40158fc10c120744018805b8c620992018c84b0fe2074c0e8402b9c9a0744059864b0c5203a418a86df00560124093822c805739340e880b31d3600ac0188125028202ec000403186ea0dec19482511f3a016c319803081d33ea43938fba819305dc0b88e42817739340c18f128077) (ReplayFast.packedGroup 4 0x3f1c7f88fd7047a3fe2003c0770007003c03e800500c2152c05f800b00ce1ad40c680090006088401a80308007003c03e86b500c20634002811707ea0094047854b017e002c09c802d034615a403386b30012007436f9227080243d4001851d05ee0c4413f801b00da001c04182df03421f340ad915d03021c34095802904224142007c00500c201f402786b48013001403e809500c2152c05f80bd03be002c273800901064ad413185870282003c0bd8221002221840ad80ee801301f400280610a96068c90c800500260694355806100fa152c05f800b041a02f400b8d5d03be0024273827d012a01ac081822f166601d401a80152022216200ac011012601a4122874d00a9004e030807d000a152c05e80171aba077c2738041001d00360ca8005034600f2002c08d000a012403e4005810a0014009800d002a042c06d807f01c2006407b81e6803301f428f802500f2006401780f7003d006603e80af01ee03e2006c013011201f41bc807f000a0384006803308fa117c0578463004a04a41fa8019013603b402f80c704850066044824080270014009807d0112196442c810b07ca03dc057816b0dfa02ac0158157016a2b8a002c07d0112001400c822b01290066044837b0045001603e845f08c60224012800506f60064094400580fa)) (q (ReplayFast.packedGroup 3 0x422001c001028627d2000c0030152001c086800901b201ec002810f000203b432d80ce801306c403d80030152039409640058006001498c4003800601dc01e80070072002c006802501f6097c004806700fa02dc07b800f0b0e077c1b9890d021e01740a380650e7601a402c400f800e00340048067020a4c640f3400b800e0184001800900160834006810f021a0414023805d034a1aac09c80390e760fd405193190001000e00180d9001b01ec0308192801302fc01e4007801a001c00480ce800f01f400280610a9602fc0338003037e001c0ce81d9005a0024012826304c2096c07380350206079c7f98eed1fc2) (q (ReplayFast.packedGroup 2 0x50c04c8091004d000e00080031f920022003c0010286000c0028a2b1f92041a002c0a90002050c0018329000a02541b983590132014c0ce856f0122027c04081c50b0e46b425e8f29000e07ac05689e1149e287c88082e30476094a003c0a90286026404880068013050c0844007800209d2002c1430002) (ReplayFast.packedGroup 0 0x40028007000600243ac8a22801302a400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28935 : (runProg 6 (evenMask 217) (s28935,get4 s28935 0) p28935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h35 h60 h64 h80 h88 h99 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s28935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7446 u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4803 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5657,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2520 113),Z6634,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z177,(R Z3982 u8 8),Z7625,Z177⟩,⟨Z1096,(R Z5081 u20 20),Z1096,Z1096⟩,⟨Z1935,Z5958,Z1935,Z1935⟩,⟨(R u120 Z2772 120),(R Z6857 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z347,(R Z4266 u20 20),Z7844,Z347⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨Z2187,(R Z6187 u88 88),Z2187,Z2187⟩,⟨(R (R Z3050 u124 124) u127 127),Z7092,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4549 u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1481 29),(R Z5442 u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7302 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7491,(R u65 Z30 65)⟩,⟨Z926,(R (R Z4837 u8 8) u127 127),Z926,Z926⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6681,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4048 u8 8) u127 127),(R Z7676 u88 88),(R u65 Z227 65)⟩,⟨Z1138,Z5125,Z1138,Z1138⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u120 Z2817 120),(R Z6936 u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4328,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1356,(R Z5284 u127 127),Z1356,Z1356⟩,⟨Z2244,Z6228,Z2244,Z2244⟩,⟨(R u60 Z3067 60),(R Z7195 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u93 Z1499 93),(R Z5498 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R Z7340 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7512,(R u65 Z63 65)⟩,⟨Z979,(R Z4866 u8 8),Z979,Z979⟩,⟨(R u35 Z1822 35),Z5745,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2603 113),Z6761,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z4164,Z7715,Z285⟩,⟨Z1172,Z5152,Z1172,Z1172⟩,⟨(R (R Z2056 u8 8) u56 56),Z6046,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u76 76),(R Z4418 u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1388,(R Z5347 u20 20),Z1388,Z1388⟩,⟨Z2269,Z6274,Z2269,Z2269⟩,⟨(R Z3206 u128 128),(R Z7227 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z715,(R Z4755 u8 8),Z715,Z715⟩,⟨(R u93 Z1532 93),Z5546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6503 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3527,Z7395,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7547,(R u1 Z100 1)⟩,⟨Z1031,Z5058,Z1031,Z1031⟩,⟨Z1860,(R Z5806 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6798 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4210,Z7761,(R Z321 u8 8)⟩,⟨Z1254,(R Z5198 u20 20),Z1254,Z1254⟩,⟨Z2160,Z6092,Z2160,Z2160⟩,⟨(R Z2996 u124 124),(R Z7053 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,Z4494,Z556,Z556⟩,⟨(R u60 Z1420 60),(R Z5380 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2307 45),(R Z6330 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,(R Z7266 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z771 u80 80),(R Z4782 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z5610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6550,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,(R (R Z7423 u80 80) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3644,(R (R Z7462 u80 80) u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4812 u8 8) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,(R Z3994 u8 8),(R Z7636 u88 88),Z186⟩,⟨Z1106,Z5089,Z1106,Z1106⟩,⟨Z1943,(R Z5970 u80 80),Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z6869,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4280 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,Z5262,Z1333,Z1333⟩,⟨(R u35 Z2209 35),Z6194,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u60 Z3055 60),Z7161,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4556,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,Z7309,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7496,Z35⟩,⟨Z932,(R Z4844 u8 8),Z932,Z932⟩,⟨Z1761,Z5715,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,(R Z4128 u20 20),(R Z7689 u104 104),Z247⟩,⟨(R Z1144 u88 88),Z5133,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6010,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6941 u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4336,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z6244,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4672 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z6470 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,Z7351,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,Z7517,(R u65 Z67 65)⟩,⟨Z984,(R Z4874 u8 8),Z984,Z984⟩,⟨(R u35 Z1826 35),(R Z5760 u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4182,Z7725,Z289⟩,⟨Z1192,Z5163,Z1192,Z1192⟩,⟨(R Z2107 u33 33),Z6060,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u60 Z2959 60),(R Z6993 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨Z1396,(R Z5354 u20 20),Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6294 u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 Z3216 64),(R Z7233 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4759 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5576 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2443 64),Z6512,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3540,(R Z7401 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3868,Z7555,(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z1038 u88 88),Z5064,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5838,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6826 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4220,(R Z7800 u104 104),Z328⟩,⟨Z1278,Z5217,Z1278,Z1278⟩,⟨Z2166,Z6126,Z2166,Z2166⟩,⟨(R u60 Z3000 60),(R Z7068 u80 80),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4512 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5388 u20 20),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2314 109),(R Z6354 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,Z7280,Z3327,Z3327⟩⟩,⟨⟨Z776,(R (R Z4788 u8 8) u20 20),Z776,Z776⟩,⟨(R u93 Z1591 93),Z5618,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R Z6602 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R Z7428 u80 80) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7470 u80 80),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R Z4821 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1733 u33 33),Z5674,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2529 49),Z6660,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4012 u8 8),(R Z7646 u88 88),(R Z191 u76 76)⟩,⟨Z1112,(R Z5101 u127 127),Z1112,Z1112⟩,⟨Z1957,(R Z5982 u88 88),Z1957,Z1957⟩,⟨Z2787,(R Z6902 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z406,(R Z4296 u20 20),Z406,Z406⟩,⟨Z1346,Z5270,Z1346,Z1346⟩,⟨Z2225,Z6208,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7185,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u12 Z583 12),(R Z4586 u127 127),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 Z1490 93),Z5464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3433,Z7314,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7502 u88 88),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z4850 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5723,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6749 u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z267,Z4138,Z7694,Z267⟩,⟨Z1154,Z5139,Z1154,Z1154⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6018,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z6954,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z484,(R Z4366 u127 127),Z484,Z484⟩,⟨Z1374,(R Z5312 u127 127),Z1374,Z1374⟩,⟨(R u12 Z2255 12),Z6251,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7204,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z6482 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3493,(R Z7371 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,Z7525,(R u65 Z71 65)⟩,⟨Z1017,(R (R Z4888 u8 8) u127 127),Z1017,Z1017⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨(R u120 Z2661 120),(R Z6782 u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z295,(R Z4190 u20 20),(R Z7745 u104 104),Z295⟩,⟨(R Z1197 u88 88),(R Z5177 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,Z6074,Z2133,Z2133⟩,⟨Z2978,(R Z7014 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z519 12),Z4452,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1408,(R Z5364 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R Z6307 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7241,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z741,(R (R Z4767 u8 8) u127 127),Z741,Z741⟩,⟨(R u29 Z1556 29),Z5587,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2455 64),Z6524,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3550,(R Z7408 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R Z7576 u88 88),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),(R Z5072 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),(R Z5852 u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6834,Z2754,Z2754⟩⟩,⟨⟨Z332,Z4236,(R Z7806 u104 104),Z332⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6156,Z2176,Z2176⟩,⟨(R u60 Z3009 60),(R Z7080 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z566 12),Z4520,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1444,(R Z5410 u20 20),Z1444,Z1444⟩,⟨(R u109 Z2318 109),(R Z6370 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7287,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z783 12),(R (R Z4793 u8 8) u20 20),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨Z1623,Z5633,Z1623,Z1623⟩,⟨(R u113 Z2512 113),(R Z6610 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R Z7434 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7484 u80 80),(R u65 Z26 65)⟩,⟨Z920,(R Z4829 u8 8),Z920,Z920⟩,⟨(R Z1737 u33 33),Z5688,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2549 113),Z6668,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4042 u8 8),(R (R Z7662 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1119,Z5117,Z1119,Z1119⟩,⟨(R Z1971 u104 104),Z5990,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6918,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4312 u20 20) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R Z5276 u127 127),Z1352,Z1352⟩,⟨(R Z2239 u99 99),Z6216,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7190 u80 80) u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u12 Z588 12),Z4616,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u93 Z1494 93),Z5474,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R Z6450 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3452,Z7326,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7507 u88 88),(R u1 Z43 1)⟩,⟨Z968,(R Z4859 u8 8),Z968,Z968⟩,⟨Z1818,(R Z5737 u127 127),Z1818,Z1818⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z6756 u104 104),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z276,Z4150,(R Z7707 u104 104),Z276⟩,⟨Z1160,Z5146,Z1160,Z1160⟩,⟨(R (R Z2052 u8 8) u39 39),Z6034,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),(R Z6976 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,Z4378,Z503,Z503⟩,⟨Z1382,(R Z5341 u20 20),Z1382,Z1382⟩,⟨(R u60 Z2259 60),(R Z6264 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,Z7210,Z3158,Z3158⟩⟩,⟨⟨Z694,(R Z4732 u127 127),Z694,Z694⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R Z6488 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3500,Z7385,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R Z7542 u104 104),(R u1 Z90 1)⟩,⟨Z1024,(R Z4896 u8 8),Z1024,Z1024⟩,⟨Z1835,(R Z5782 u127 127),Z1835,Z1835⟩,⟨Z2670,(R Z6788 u80 80),Z2670,Z2670⟩⟩,⟨⟨Z299,Z4198,Z7751,Z299⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5192 u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨Z2991,Z7029,Z2991,Z2991⟩⟩,⟨⟨Z550,Z4476,Z550,Z550⟩,⟨Z1413,(R Z5373 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R (R Z6320 u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7249 u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z747,(R Z4773 u8 8),Z747,Z747⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6540 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3566,(R (R Z7415 u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R Z7605 u104 104),Z141⟩,⟨(R u93 Z1082 93),(R Z5076 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5868 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2762 120),Z6842,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4254 u20 20),Z7821,(R u103 Z336 103)⟩,⟨Z1309,(R Z5246 u127 127),Z1309,Z1309⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨(R (R Z3046 u124 124) u127 127),Z7085,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z571 12),Z4534,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5432,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6390,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R (R Z7295 u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z793,(R Z4799 u8 8),Z793,Z793⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5642 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6624 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R Z7439 u80 80),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7447 u80 80),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4804 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5658,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),Z6636,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,(R (R Z3986 u8 8) u20 20),Z7630,Z179⟩,⟨Z1098,(R Z5083 u20 20),Z1098,Z1098⟩,⟨Z1936,Z5962,Z1936,Z1936⟩,⟨(R u120 Z2773 120),(R Z6858 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z380,(R Z4270 u20 20),Z7846,Z380⟩,⟨Z1328,(R Z5257 u127 127),Z1328,Z1328⟩,⟨Z2189,(R Z6188 u88 88),Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7093,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z576 12),(R Z4550 u127 127),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u29 Z1483 29),Z5445,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7305 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7493 u104 104),(R u65 Z31 65)⟩,⟨Z927,(R Z4838 u8 8),Z927,Z927⟩,⟨Z1756,(R Z5701 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6682,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4122,(R Z7679 u88 88),(R u65 Z232 65)⟩,⟨Z1140,(R Z5126 u127 127),Z1140,Z1140⟩,⟨(R Z1976 u104 104),Z6004,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6938 u80 80) u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z466,Z4330,Z466,Z466⟩,⟨Z1357,Z5293,Z1357,Z1357⟩,⟨(R u60 Z2245 60),(R Z6235 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3068 60),(R Z7196 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4666,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R Z7341 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R Z7514 u104 104),(R u65 Z64 65)⟩,⟨Z981,(R (R Z4867 u8 8) u127 127),Z981,Z981⟩,⟨(R u35 Z1823 35),(R Z5746 u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2605 113),Z6762,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z4166,Z7716,Z286⟩,⟨Z1174,Z5155,Z1174,Z1174⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u60 Z2950 60),Z6987,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4422,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1391,(R Z5350 u20 20),Z1391,Z1391⟩,⟨Z2270,Z6280,Z2270,Z2270⟩,⟨(R Z3207 u128 128),(R Z7228 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4756 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),Z5549,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6504 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R Z7398 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3854,Z7548,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1035,Z5060,Z1035,Z1035⟩,⟨Z1864,Z5809,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6803,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4212,(R Z7797 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R Z5202 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z6096,Z2162,Z2162⟩,⟨Z2997,Z7054,Z2997,Z2997⟩⟩,⟨⟨Z557,Z4496,Z557,Z557⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5381 u20 20) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2308 45),(R Z6338 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3320,(R Z7269 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4783 u8 8) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5612,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6552,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3574,(R (R Z7424 u80 80) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R (R Z7463 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z883,(R Z4815 u8 8),Z883,Z883⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3996 u8 8),(R Z7641 u88 88),(R Z188 u76 76)⟩,⟨Z1107,Z5093,Z1107,Z1107⟩,⟨Z1945,Z5974,Z1945,Z1945⟩,⟨Z2778,Z6872,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4288 u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2212,Z6196,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7165,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4568,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),Z5459,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3390,Z7310,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7497,(R u1 Z36 1)⟩,⟨Z933,(R Z4847 u8 8),Z933,Z933⟩,⟨Z1762,(R Z5716 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z4130,Z7690,Z255⟩,⟨(R Z1145 u88 88),Z5136,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6012,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u120 Z2867 120),(R Z6944 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z474 12),Z4350,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1368,(R Z5302 u127 127),Z1368,Z1368⟩,⟨(R u12 Z2251 12),(R Z6246 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3072 60),(R Z7200 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4686,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z6472 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,(R Z7354 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z7520,(R u65 Z68 65)⟩,⟨Z985,(R (R Z4875 u8 8) u127 127),Z985,Z985⟩,⟨(R u35 Z1827 35),Z5769,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2628,Z6776,Z2628,Z2628⟩⟩,⟨⟨Z291,Z4184,(R Z7741 u104 104),Z291⟩,⟨Z1193,(R Z5164 u127 127),Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z6062,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),(R Z7010 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4442,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1400,(R Z5357 u20 20),Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6300 u80 80),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3237,(R Z7235 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z722,(R Z4761 u8 8),Z722,Z722⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u64 Z2452 64),Z6514,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3545,(R (R Z7403 u80 80) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,Z7559,(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z5067,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5842 u127 127),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2731,Z6829,Z2731,Z2731⟩⟩,⟨⟨Z329,Z4228,(R Z7801 u104 104),Z329⟩,⟨(R u93 Z1281 93),(R Z5221 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6138 u104 104),Z2171,Z2171⟩,⟨(R u60 Z3005 60),(R (R Z7070 u80 80) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4514,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5389 u20 20) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2315 109),(R Z6356 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,Z7281,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z778 12),(R (R Z4789 u8 8) u20 20),(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6604 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z7430 u80 80) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7472 u80 80),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),(R (R Z4825 u8 8) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1734 u33 33),Z5675,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2530 49),Z6662,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4016 u8 8),(R Z7649 u88 88),(R Z192 u76 76)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z1967,(R Z5984 u88 88),Z1967,Z1967⟩,⟨Z2802,(R Z6909 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),(R Z4306 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5271,Z1347,Z1347⟩,⟨(R Z2236 u99 99),Z6210,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3060 60),Z7186,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z584 12),(R Z4588 u127 127),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1491 93),Z5467,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,Z7318,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7504 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),(R Z4854 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),(R Z5724 u127 127),(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u49 Z2579 49),Z6750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4142,Z7695,(R Z269 u8 8)⟩,⟨Z1155,Z5141,Z1155,Z1155⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6020,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6965,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z491,(R Z4368 u127 127),Z491,Z491⟩,⟨Z1375,(R Z5314 u20 20),Z1375,Z1375⟩,⟨(R u60 Z2256 60),Z6252,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7207 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z682,(R Z4706 u127 127),Z682,Z682⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R Z6484 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R Z7375 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3813,(R Z7539 u104 104),Z87⟩,⟨Z1018,(R Z4889 u8 8),Z1018,Z1018⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨Z2664,(R Z6783 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z296,(R Z4192 u20 20),(R Z7746 u104 104),Z296⟩,⟨(R Z1198 u88 88),(R Z5182 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z2979,Z7024,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z520 12),Z4462,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1409,(R Z5368 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2298 45),(R Z6310 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7243,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z742,(R (R Z4768 u8 8) u20 20),Z742,Z742⟩,⟨(R u29 Z1557 29),Z5593,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2457,Z6527,Z2457,Z2457⟩,⟨Z3560,(R Z7409 u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,Z7581,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z5073 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5855,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2755 u56 56),Z6836,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4246,(R Z7808 u104 104),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),Z5240,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6164,Z2177,Z2177⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z567 12),Z4526,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1450,(R (R Z5411 u20 20) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R Z6372 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,Z7290,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z784 12),(R (R Z4794 u8 8) u20 20),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u64 Z1624 64),Z5636,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),(R Z6612 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R (R Z7436 u80 80) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7486 u80 80),(R u65 Z27 65)⟩,⟨Z922,(R Z4831 u8 8),Z922,Z922⟩,⟨Z1749,(R Z5692 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z218,(R Z4044 u8 8),(R (R Z7664 u88 88) u104 104),Z218⟩,⟨Z1120,Z5118,Z1120,Z1120⟩,⟨(R Z1972 u104 104),Z5992,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6930,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨(R Z2240 u99 99),Z6220,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4618 u127 127),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z6452 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,Z7329,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7508 u88 88),(R u1 Z44 1)⟩,⟨Z969,(R Z4861 u8 8),Z969,Z969⟩,⟨(R u35 Z1819 35),Z5738,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 Z2590 49),Z6757,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z4152,(R Z7709 u104 104),Z277⟩,⟨Z1161,(R Z5147 u127 127),Z1161,Z1161⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6036,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2928 113),(R Z6979 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,Z4384,Z504,Z504⟩,⟨Z1383,(R Z5342 u20 20),Z1383,Z1383⟩,⟨(R u12 Z2260 12),Z6266,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3169 64),Z7212,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z695,(R Z4751 u8 8),Z695,Z695⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,Z7386,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7543 u104 104),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z4897 u8 8) u127 127),Z1025,Z1025⟩,⟨Z1837,(R Z5788 u127 127),Z1837,Z1837⟩,⟨(R u120 Z2673 120),(R Z6790 u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z300,Z4202,Z7752,Z300⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5193 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2157,Z6086,Z2157,Z2157⟩,⟨(R Z2993 u124 124),(R Z7038 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z551,Z4480,Z551,Z551⟩,⟨Z1414,(R Z5375 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2303 45),(R Z6322 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7251,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z748,(R Z4774 u8 8),Z748,Z748⟩,⟨(R u29 Z1567 29),Z5606,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6544,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3568,(R Z7416 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3885,(R Z7607 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),(R Z5077 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5907 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2763 120),Z6843,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4256 u20 20),Z7825,(R u103 Z341 103)⟩,⟨Z1316,Z5248,Z1316,Z1316⟩,⟨Z2183,Z6179,Z2183,Z2183⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7087 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z572 12),Z4536,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5434,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6402 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R Z7296 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z796 12),(R Z4800 u8 8),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5645,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z6630,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7441 u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7448 u80 80),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4808 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5661,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6644,Z2522,Z2522⟩⟩,⟨⟨Z180,(R Z3990 u8 8),(R Z7633 u88 88),Z180⟩,⟨Z1099,(R Z5086 u20 20),Z1099,Z1099⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,⟨(R u120 Z2774 120),(R Z6860 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4276 u20 20),Z7849,(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,Z5258,Z1329,Z1329⟩,⟨(R u35 Z2197 35),Z6190,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7125,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z577 12),(R Z4552 u127 127),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z6418 u104 104),Z2329,Z2329⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7494,(R u65 Z32 65)⟩,⟨Z930,(R Z4839 u8 8),Z930,Z930⟩,⟨Z1759,(R Z5707 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6683,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4124,(R Z7680 u88 88),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5128,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2019 103),Z6006,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2820 120),(R Z6939 u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z470 12),Z4332,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z6238,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7197 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4668,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5502 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6466 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,Z7343,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7515,(R u65 Z65 65)⟩,⟨Z982,(R Z4869 u8 8),Z982,Z982⟩,⟨(R u35 Z1824 35),(R Z5752 u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2612 113),Z6769,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4170,Z7720,Z287⟩,⟨Z1187,(R Z5156 u127 127),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R Z6054 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,Z6989,Z2952,Z2952⟩⟩,⟨⟨Z510,Z4430,Z510,Z510⟩,⟨Z1394,(R (R Z5351 u20 20) u127 127),Z1394,Z1394⟩,⟨Z2273,Z6284,Z2273,Z2273⟩,⟨(R Z3208 u128 128),(R (R Z7230 u88 88) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4757 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5550 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6507,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3531,(R (R Z7399 u80 80) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,Z7550,(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),Z5062,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5810 u127 127),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2714 113),(R Z6819 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4216,(R Z7798 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1260 29),(R Z5203 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2164,Z6106,Z2164,Z2164⟩,⟨(R Z2998 u124 124),Z7065,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z558,Z4506,Z558,Z558⟩,⟨(R u12 Z1425 12),(R Z5383 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),(R Z6342 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R Z7270 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4784 u8 8) u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5615,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R (R Z7426 u80 80) u88 88) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R Z7466 u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z900,(R Z4816 u8 8),Z900,Z900⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3998 u8 8),(R (R Z7644 u88 88) u104 104),(R Z189 u76 76)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨Z2780,Z6875,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4292 u20 20),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨Z2219,(R Z6202 u104 104),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7180 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4572,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),Z5462,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R Z7312 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7498,(R u1 Z37 1)⟩,⟨Z934,(R (R Z4848 u8 8) u127 127),Z934,Z934⟩,⟨Z1763,Z5719,Z1763,Z1763⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z256,Z4132,Z7691,Z256⟩,⟨(R Z1147 u88 88),(R Z5137 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6014,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z6947 u88 88),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4352,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6247 u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7202,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4701,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5519,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z6474 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7523 u104 104),(R u65 Z69 65)⟩,⟨Z986,(R Z4884 u8 8),Z986,Z986⟩,⟨(R u35 Z1828 35),Z5772,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6777,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z293,(R Z4186 u127 127),(R Z7742 u104 104),Z293⟩,⟨(R Z1195 u88 88),Z5173,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z6064,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R Z7011 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z515 12),Z4446,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1406,(R Z5358 u20 20),Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6302 u80 80) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7238,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z724,(R Z4763 u8 8),Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5580 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2453,Z6516,Z2453,Z2453⟩,⟨Z3546,(R Z7404 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R Z7567 u88 88),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),Z5068,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1870 u104 104),Z5845,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,(R Z6831 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z330 103),Z4232,(R Z7803 u104 104),(R u103 Z330 103)⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,Z6146,Z2174,Z2174⟩,⟨(R u60 Z3006 60),(R Z7071 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4516,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R Z5401 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7284,Z3333,Z3333⟩⟩,⟨⟨Z780,(R (R Z4790 u8 8) u20 20),Z780,Z780⟩,⟨(R Z1604 u127 127),Z5623,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2510 113),(R Z6606 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3593,(R (R Z7431 u80 80) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7477 u80 80),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R Z4827 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1735 u33 33),Z5678,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2531 49),Z6664,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4024 u8 8),(R (R Z7660 u88 88) u104 104),(R Z193 u76 76)⟩,⟨Z1116,(R Z5114 u127 127),Z1116,Z1116⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨Z2805,Z6912,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),(R Z4308 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5272,Z1348,Z1348⟩,⟨(R Z2237 u99 99),Z6212,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3061 60),(R Z7188 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4596,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),Z5468,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,(R Z7320 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7505 u88 88),(R u1 Z41 1)⟩,⟨Z962,(R Z4857 u8 8),Z962,Z962⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5733,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z6752 u88 88),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4146,(R Z7705 u104 104),(R Z270 u8 8)⟩,⟨Z1156,Z5142,Z1156,Z1156⟩,⟨Z2041,Z6022,Z2041,Z2041⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z6968,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z492,Z4370,Z492,Z492⟩,⟨Z1380,(R Z5318 u20 20),Z1380,Z1380⟩,⟨(R u12 Z2257 12),Z6256,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7208,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z692,(R Z4708 u127 127),Z692,Z692⟩,⟨(R u29 Z1510 29),Z5530,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),(R Z6485 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,Z7380,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R Z7540 u104 104),Z88⟩,⟨Z1019,(R Z4892 u8 8),Z1019,Z1019⟩,⟨Z1832,(R Z5778 u127 127),Z1832,Z1832⟩,⟨(R u120 Z2666 120),(R (R Z6785 u80 80) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z297,Z4194,Z7748,Z297⟩,⟨(R Z1199 u88 88),Z5185,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,Z6080,Z2150,Z2150⟩,⟨Z2989,Z7025,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z522 12),(R Z4466 u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1410,(R Z5371 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6312 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3274 64),Z7245,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z745,(R Z4769 u8 8),Z745,Z745⟩,⟨(R u29 Z1564 29),(R Z5597 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6528,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3563,(R (R Z7411 u80 80) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,Z7591,(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z5074 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5856 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R Z6840 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z334,(R Z4250 u127 127),(R Z7810 u104 104),Z334⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨Z2178,Z6172,Z2178,Z2178⟩,⟨Z3041,(R Z7083 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z568 12),Z4528,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5417 u20 20) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R Z7293 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z789 12),(R (R Z4797 u8 8) u20 20),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u64 Z1626 64),(R Z5637 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2514 113),(R Z6618 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R Z7437 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7489 u88 88),(R u65 Z28 65)⟩,⟨Z923,(R Z4833 u8 8),Z923,Z923⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z6678,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4045 u8 8) u127 127),(R (R Z7665 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1127,Z5120,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z5998 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z6934 u80 80) u88 88),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1354,Z5280,Z1354,Z1354⟩,⟨(R Z2241 u99 99),Z6222,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7192 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u12 Z590 12),(R Z4620 u127 127),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R Z6454 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,Z7330,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7509 u88 88),(R u1 Z45 1)⟩,⟨Z970,(R Z4862 u8 8),Z970,Z970⟩,⟨(R u35 Z1820 35),Z5741,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6758,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z282,Z4156,(R Z7710 u104 104),Z282⟩,⟨Z1165,Z5148,Z1165,Z1165⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6038,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2934 113),Z6982,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4404,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1384,(R Z5343 u20 20),Z1384,Z1384⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6270,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3183,(R Z7219 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z696,(R (R Z4752 u8 8) u20 20),Z696,Z696⟩,⟨(R u93 Z1530 93),Z5540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6496,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3505,Z7390,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3824,(R Z7544 u104 104),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1029,(R (R Z4903 u8 8) u127 127),Z1029,Z1029⟩,⟨Z1858,Z5797,Z1858,Z1858⟩,⟨(R Z2678 u124 124),(R Z6791 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z314,Z4206,Z7756,Z314⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5194 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2158,Z6088,Z2158,Z2158⟩,⟨(R Z2994 u124 124),Z7039,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z554,Z4492,Z554,Z554⟩,⟨(R u12 Z1416 12),(R Z5376 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2305 45),(R Z6326 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3317,Z7254,Z3317,Z3317⟩⟩,⟨⟨Z750,(R Z4775 u8 8),Z750,Z750⟩,⟨(R u29 Z1568 29),(R Z5607 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6546,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3569,(R Z7419 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z173,Z3886,(R Z7610 u104 104),Z173⟩,⟨Z1091,(R Z5078 u20 20),Z1091,Z1091⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u120 Z2764 120),Z6845,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4258 u20 20),Z7835,(R u103 Z344 103)⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨Z2184,Z6184,Z2184,Z2184⟩,⟨(R (R Z3048 u124 124) u127 127),Z7088,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4546,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),Z5436,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R Z6404 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R (R Z7299 u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4801 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5646 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6631,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7442 u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7451 u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4811 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5662 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6645,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z183,(R Z3992 u8 8),(R (R Z7635 u88 88) u104 104),Z183⟩,⟨Z1101,(R (R Z5087 u20 20) u127 127),Z1101,Z1101⟩,⟨Z1940,Z5966,Z1940,Z1940⟩,⟨(R u120 Z2775 120),(R Z6861 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4278 u20 20),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨(R u35 Z2198 35),Z6191,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u60 Z3054 60),(R Z7150 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z578 12),Z4553,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u93 Z1485 93),(R Z5453 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6424,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R Z7308 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7495,(R u65 Z34 65)⟩,⟨Z931,(R Z4840 u8 8),Z931,Z931⟩,⟨Z1760,Z5712,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R Z4126 u20 20),(R Z7685 u88 88),Z244⟩,⟨(R Z1143 u88 88),Z5132,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z6008,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6940 u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4334,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1359,(R Z5297 u127 127),Z1359,Z1359⟩,⟨(R u60 Z2248 60),Z6242,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7198 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4670 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5508 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6468 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,(R Z7345 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7516,(R u65 Z66 65)⟩,⟨Z983,(R Z4871 u8 8),Z983,Z983⟩,⟨(R u35 Z1825 35),Z5759,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2614 113),(R Z6771 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z4172,Z7721,Z288⟩,⟨Z1190,Z5158,Z1190,Z1190⟩,⟨(R u45 Z2090 45),Z6058,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2958 60),Z6990,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z511 u76 76),Z4432,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1395,(R Z5353 u20 20),Z1395,Z1395⟩,⟨Z2279,Z6288,Z2279,Z2279⟩,⟨Z3209,(R Z7232 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z720 u80 80),(R Z4758 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5558 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6508,Z2435,Z2435⟩,⟨Z3536,(R Z7400 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3866,Z7554,(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1037 u88 88),Z5063,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5816 u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4218,(R Z7799 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),(R (R Z5207 u20 20) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2165,Z6120,Z2165,Z2165⟩,⟨Z2999,Z7066,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),(R Z4510 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1426 60),(R Z5384 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z6344 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4785 u8 8) u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5616 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,(R (R Z7427 u80 80) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7468 u80 80),(R u65 Z21 65)⟩,⟨Z901,(R Z4820 u8 8),Z901,Z901⟩,⟨Z1730,(R Z5671 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z6658,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,(R Z4008 u8 8),(R Z7645 u88 88),Z190⟩,⟨Z1111,Z5100,Z1111,Z1111⟩,⟨Z1956,Z5980,Z1956,Z1956⟩,⟨Z2785,Z6876,Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4294 u20 20),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z5267 u127 127),Z1344,Z1344⟩,⟨Z2222,(R Z6204 u104 104),Z2222,Z2222⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7183,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z582 12),Z4584,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1489 93),(R Z5463 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z7313,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7501 u88 88),(R u1 Z38 1)⟩,⟨Z936,(R Z4849 u8 8),Z936,Z936⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5720,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z4134,Z7692,Z265⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),Z6016,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6951 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨Z1370,(R Z5306 u127 127),Z1370,Z1370⟩,⟨(R u60 Z2254 60),(R Z6248 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7203 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4702,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5520 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6476 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,Z7360,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7524,(R u65 Z70 65)⟩,⟨Z988,(R Z4887 u8 8),Z988,Z988⟩,⟨Z1829,(R Z5773 u127 127),Z1829,Z1829⟩,⟨(R u120 Z2660 120),(R Z6779 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z294,(R Z4188 u127 127),(R Z7743 u104 104),Z294⟩,⟨(R Z1196 u88 88),Z5176,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6070 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z7013 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z518 12),Z4450,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1407,(R (R Z5362 u20 20) u127 127),Z1407,Z1407⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6306 u80 80),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 Z3267 64),(R Z7240 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z729,(R Z4766 u8 8),Z729,Z729⟩,⟨(R u29 Z1555 29),(R Z5586 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2454 64),Z6520,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3547,(R Z7405 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R Z7575 u88 88),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5071,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R Z5846 u127 127),Z1871,Z1871⟩,⟨Z2753,Z6832,Z2753,Z2753⟩⟩,⟨⟨Z331,Z4234,(R Z7805 u104 104),Z331⟩,⟨(R u93 Z1292 93),(R Z5234 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6150,Z2175,Z2175⟩,⟨(R u60 Z3007 60),(R Z7072 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4518,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,(R (R Z5407 u20 20) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z6362,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩,⟨⟨Z781,(R (R Z4792 u8 8) u20 20),Z781,Z781⟩,⟨Z1606,(R Z5624 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6608 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,(R (R Z7432 u80 80) u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7481 u80 80),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R Z4828 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1736 u33 33),(R Z5679 u127 127),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2532 49),Z6666,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,(R Z4032 u8 8),(R (R Z7661 u88 88) u104 104),Z194⟩,⟨Z1117,Z5116,Z1117,Z1117⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R (R Z2808 u39 39) u56 56),Z6914,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4310 u20 20) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5275,Z1349,Z1349⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,⟨(R u60 Z3062 60),(R Z7189 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z587 12),Z4600,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u93 Z1493 93),Z5471,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6444,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z7321,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7506 u88 88),(R u1 Z42 1)⟩,⟨Z967,(R (R Z4858 u8 8) u127 127),Z967,Z967⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5736,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z4148,(R Z7706 u104 104),Z275⟩,⟨Z1158,Z5143,Z1158,Z1158⟩,⟨(R (R Z2051 u39 39) u56 56),Z6024,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),(R Z6971 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨Z1381,(R (R Z5339 u20 20) u127 127),Z1381,Z1381⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6262 u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7209,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z693,(R Z4730 u127 127),Z693,Z693⟩,⟨(R u93 Z1527 93),(R Z5531 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z6486 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z7381,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R Z7541 u104 104),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z4893 u8 8) u127 127),Z1023,Z1023⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨(R u120 Z2667 120),(R Z6786 u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z298,Z4196,Z7750,Z298⟩,⟨Z1203,(R Z5186 u127 127),Z1203,Z1203⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨Z2990,Z7028,Z2990,Z2990⟩⟩,⟨⟨Z531,(R Z4468 u127 127),Z531,Z531⟩,⟨Z1411,(R (R Z5372 u20 20) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2300 45),(R (R Z6318 u80 80) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7246,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z746,(R Z4770 u8 8),Z746,Z746⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6538 u104 104),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3564,(R Z7412 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3881,Z7594,(R Z139 u99 99)⟩,⟨(R u93 Z1077 93),(R Z5075 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z5862 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2760 u56 56),Z6841,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4252 u127 127),(R Z7815 u104 104),(R u103 Z335 103)⟩,⟨Z1307,Z5245,Z1307,Z1307⟩,⟨Z2180,(R Z6175 u80 80),Z2180,Z2180⟩,⟨Z3045,Z7084,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z570 12),Z4530,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5430 u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R Z7294 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z790 12),(R (R (R Z4798 u8 8) u20 20) u127 127),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨Z1627,Z5638,Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R Z6620 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R Z7438 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,Z7490,(R u65 Z29 65)⟩,⟨Z925,(R Z4836 u8 8),Z925,Z925⟩,⟨Z1753,(R Z5697 u127 127),Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6680,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4046 u8 8) u127 127),(R Z7675 u88 88),(R u65 Z226 65)⟩,⟨Z1131,Z5122,Z1131,Z1131⟩,⟨(R Z1974 u104 104),(R Z6000 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6935 u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1355,Z5283,Z1355,Z1355⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R (R Z7194 u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z591 12),Z4654,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u93 Z1497 93),(R Z5493 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z6456 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R Z7332 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7510 u88 88),(R u65 Z62 65)⟩,⟨Z972,(R Z4863 u8 8),Z972,Z972⟩,⟨(R u35 Z1821 35),(R Z5742 u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2602 113),Z6759,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,Z4162,Z7714,Z284⟩,⟨Z1167,Z5150,Z1167,Z1167⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z6042 u80 80),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2942,(R Z6984 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u76 76),Z4414,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1385,(R Z5345 u20 20),Z1385,Z1385⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6272,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3205 u128 128),Z7224,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z714,(R Z4753 u8 8),Z714,Z714⟩,⟨(R u93 Z1531 93),(R Z5541 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6502 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,Z7392,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,Z7546,(R u1 Z99 1)⟩,⟨Z1030,(R Z5057 u20 20),Z1030,Z1030⟩,⟨Z1859,(R Z5801 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z6794 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,Z4208,Z7757,Z317⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5197 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R Z2995 u124 124),Z7050,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,Z4493,Z555,Z555⟩,⟨(R u60 Z1417 60),(R Z5377 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R Z6328 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,(R Z7265 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z767,(R Z4779 u8 8),Z767,Z767⟩,⟨(R u29 Z1569 29),Z5608,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,(R Z7421 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z174,(R Z3978 u8 8),Z7621,Z174⟩,⟨Z1095,(R Z5079 u20 20),Z1095,Z1095⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u120 Z2771 120),(R Z6856 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4262 u20 20),Z7840,(R u103 Z346 103)⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨Z2185,(R Z6186 u88 88),Z2185,Z2185⟩,⟨(R Z3049 u124 124),Z7089,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4548,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3366,(R Z7300 u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4802 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5652 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,(R (R Z7445 u80 80) u104 104),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28935 ok28935)
