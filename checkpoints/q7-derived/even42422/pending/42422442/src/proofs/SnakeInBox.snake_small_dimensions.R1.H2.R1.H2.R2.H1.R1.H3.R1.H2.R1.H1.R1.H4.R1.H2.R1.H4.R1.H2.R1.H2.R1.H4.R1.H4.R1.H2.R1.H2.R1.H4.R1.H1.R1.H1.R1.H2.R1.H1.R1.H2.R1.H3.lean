import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 9298059812248247402512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 7379508371979579588652) (lf 17114341567) (lf 17114341567)) (node (lf 128108608430249) (lf 1130537661385048152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92918464454791) (lf 3162479) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 11543707692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791027728) (lf 9371846809433940754486) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718383) (lf 9076842994153359736840) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 16107462768) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 138554572243056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691900403601495457864) (lf 1130534357481406472) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113039213249465437307715638) (lf 1153040261929697302) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10478164998020038606860) (lf 117658683899990) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524816023593) (lf 900806794946347038) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 140747891458070) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 140753998102608) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 11677319196) (lf 7046766629) (lf 7046766629)) (node (lf 17248559289) (lf 8855401020266358947884) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 1108015258624950299) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711230546) (lf 9298122893429356281928) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303419347177) (lf 1153011673955860492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 756694358199435294) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 900812289282998300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 137998105182220) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 9076626836764408348708) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12886196368) (lf 109960827043856) (lf 12886196368) (lf 12886196368)) (node (lf 1564861) (lf 9371720700947792756776) (lf 1564861) (lf 1564861)) (node (lf 1089999768121016482) (lf 1071946881670430756) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 100066161770526) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 1152998479547695112) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 783715955024183312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583686673) (lf 139650191573046) (lf 7583686673) (lf 7583686673)) (node (lf 9003002018649834406036) (lf 9371954913417183887446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 9002749776382260445198) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 116560313360516) (lf 810742501865848876) (lf 116560313360516) (lf 116560313360516)) (node (lf 93696104703966975552176150) (lf 954868679756480540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 9003056033251550101540) (lf 2056435) (lf 2056435))) (node (node (lf 29140078370853) (lf 711647914015047696) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 181426532737034) (lf 900818889574252596) (lf 181426532737034) (lf 181426532737034)) (node (lf 13503584177088541540398) (lf 6789149491433807593480) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11745239183) (lf 11677319203) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101266) (lf 1130485978969063432) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041812513849524) (lf 9002983966861419020308) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 954862087988478004) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 6715371534432717832222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038111) (lf 1130531059751780372) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 972878680488017976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 8855220860888101011472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 8265105207707556298792) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 118757658394704) (lf 16577847527) (lf 16577847527)) (lf 3359007)))) (node (node (node (node (lf 90119) (lf 3195187) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 9298113855443775946768) (lf 2751782949) (lf 2751782949)) (node (lf 12819226783) (lf 9297978762848117375020) (lf 12819226783) (lf 12819226783)) (node (lf 132506789159081) (lf 1130533264412213352) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468971) (lf 100067235512366) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1153055654153191432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956877) (lf 17046683683) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 1130538755527983112) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1153056754604359702) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960965571011592206) (lf 1144046257687216240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 9371909846634584522782) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 828752501791981604) (lf 942183) (lf 942183)) (node (lf 141304224555201) (lf 1153056759033544792) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 13422362652) (lf 3825541129) (lf 3825541129)) (node (lf 1646725) (lf 9371954890327439704108) (lf 1646725) (lf 1646725)) (node (lf 68727060930605) (lf 140753327317100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957888523) (lf 3416479) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 131953475846196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 9372026963314640552008) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541480) (lf 1153040261258608652) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190509587) (lf 1144003926154002462) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 1134999473395925020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 66528306077785) (lf 1062939679261327396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 123158188507280) (lf 131951059927056) (lf 123158188507280) (lf 123158188507280)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 1130538757407031332) (lf 7047258149) (lf 7047258149)) (lf 3449251))) (node (node (node (lf 1351813) (lf 3424597) (lf 1351813) (lf 1351813)) (node (lf 1044928033423917192) (lf 117658348077086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047159881) (lf 8855446057362144362542) (lf 7047159881) (lf 7047159881)) (node (lf 139104127590573) (lf 8559955857719852957704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81604190059559036492267526) (lf 900809545336029200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362444817) (lf 123158187999296) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254295) (lf 9372026976508780085344) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 140747018469390) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 963864889196724268) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669491) (lf 1135017065582231580) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347516) (lf 1153055656032239652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 7084306408210998558736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 9371765736944066543656) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 140754334040102) (lf 7986815079) (lf 7986815079)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 11275272232) (lf 59926403915789) (lf 59926403915789)) (node (lf 15839494284) (lf 8855392017465150701620) (lf 15839494284) (lf 15839494284)) (node (lf 140203907735783) (lf 1153012773199069192) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 12214255651) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 138552693194836) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568621101206) (lf 1130494775062216712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2023543) (lf 9076861015148939018260) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 1144013272338382900) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 9297915704756752678942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 140747891441684) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 8781695115361749106744) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 7379508356586416799760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 9371909852132142661672) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 129752774836304) (lf 1908841) (lf 1908841)) (lf 3178789)))) (node (node (node (node (lf 9518673074317735018500) (lf 3424565) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 3825541159) (lf 9298239956233342550032) (lf 3825541159) (lf 3825541159)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 1108013062084804712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 3162487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468943) (lf 117659421818926) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 1152999579327774732) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 95668450738204) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1008893184392282140) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687688) (lf 698139315498287116) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365782) (lf 8560036937906308562980) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14966579351) (lf 9663905808) (lf 14966579351) (lf 14966579351)) (node (lf 105565532897460) (lf 9371954882630858309662) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 137999715794980) (lf 1990885) (lf 1990885)) (node (lf 1157564759124213952) (lf 9076870070726705397868) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 16107044892) (lf 101716168335525) (lf 101716168335525)) (node (lf 1745029) (lf 7379508373079091216430) (lf 1745029) (lf 1745029)) (node (lf 16175177963) (lf 140754334629998) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362461229) (lf 105565330604086) (lf 4362461229) (lf 4362461229)) (node (lf 14832836821) (lf 8855401042256591503444) (lf 14832836821) (lf 14832836821)) (node (lf 16577896691) (lf 6051207674188580175886) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 819747502097350696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65425170178103) (lf 1144008871808172060) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 140748494864420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 6715425583125804515368) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733)) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 138549069316126) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 7896026217641687826484) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 7969669054559328321544) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879765196806) (lf 89619862323216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583834153) (lf 139650862661696) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151126) (lf 1135039055815180400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 738671708118220820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777031044682629126) (lf 1135001675037114412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 1144030862041055260) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 140754333843470) (lf 6376054815) (lf 6376054815)) (node (lf 141304224719085) (lf 9076626837863919976486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517145063557) (lf 8855193839290336739344) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 8265042157312772997160) (lf 4094009373) (lf 4094009373)) (node (lf 909415) (lf 1130531062167699512) (lf 909415) (lf 909415)) (lf 3211543))) (node (node (node (lf 22541129293831) (lf 3342691) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 1949838) (lf 1008905280631341108) (lf 1949838) (lf 1949838)) (node (lf 140203907735727) (lf 972852292208951304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6420178585566483398790) (lf 13423108168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 14362280022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882133) (lf 137997836746760) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 738672807629848598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 253979) (lf 1135007172595253302) (lf 253979) (lf 253979)) (node (lf 31339772813353) (lf 8264916051025648255006) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457315920) (lf 747682760361295894) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099734106302) (lf 1153056756886061112) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338443943) (lf 9371756716550672252944) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 9371954888128416448552) (lf 4228309023) (lf 4228309023)) (node (lf 108807751488355205487820872) (lf 138005219033168) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 9372080975723843518480) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 9371846803936382615596) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 1071986464089030764) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771796639890) (lf 1008911877701107776) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584161873) (lf 738667310071709708) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 117658683621404) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 783718697226534940) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 747682759690207244) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 7969822192339821985828) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12953313425) (lf 95667175669776) (lf 12953313425) (lf 12953313425)) (node (lf 516157) (lf 7379472340983537303592) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 1044925281758674980) (lf 1892515) (lf 1892515)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 92369580261406) (lf 128105521160359) (lf 128105521160359)) (node (lf 179226167279622) (lf 819750797746552878) (lf 179226167279622) (lf 179226167279622)) (node (lf 15906726061) (lf 140754334695542) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154452497) (lf 123157516910646) (lf 3154452497) (lf 3154452497)) (node (lf 134704738771093) (lf 9371954912317672259668) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 7969732108252646506510) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 92369916461096) (lf 116558232961156) (lf 116558232961156)) (node (lf 65424633258007) (lf 1080962874132037660) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820701) (lf 140747891376140) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 9076770951952484466724) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 6420178585559972954128) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 9297969753449839362088) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413)) (lf 3293449))) (node (node (node (lf 122887) (lf 3359067) (lf 122887) (lf 122887)) (node (lf 15772000427) (lf 98967321215016) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 7896071253637961613364) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291503) (lf 6789140484234552836104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96216999387271) (lf 10940039198) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124825265393434640) (lf 131954818023496) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 122610110881943) (lf 698136016694919176) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664330421) (lf 8707691946493453205524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 1080959579020197934) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 1080987063388209180) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345000124) (lf 1153040263003439142) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229436549) (lf 6641611572038928285712) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 9371846801737359360040) (lf 12953559213) (lf 12953559213)) (node (lf 843815) (lf 1130537659237564472) (lf 843815) (lf 843815)) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3260777) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674276) (lf 116559775957036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 8265006136212335362102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 140746615816200) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973577) (lf 14362632278) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 15033368672) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 1130531058946473992) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975162455) (lf 972859988790345750) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 33537050976269) (lf 963880282359513160) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279136297) (lf 7379481342685233922078) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305049) (lf 1130534358420930582) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002353) (lf 140753058463824) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059360903) (lf 9371765723749927010320) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 1144006672785539112) (lf 8523341855) (lf 8523341855)) (node (lf 108807751488355205487591464) (lf 1130531064315183192) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260711))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 7896161305839299887120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 132506789388489) (lf 1130538760896692312) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110510650499207) (lf 3244399) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 1513271052884049936) (lf 8265105215404137693238) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9372026984762366017710) (lf 1153049057083326472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957261) (lf 983075) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 139654083887216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449987498056) (lf 1098963530357309448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310421719) (lf 1153049058022850582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663780156267462668) (lf 1135024764781297750) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11511056563710617616424) (lf 8265096195010743402526) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 876645) (lf 140754333909014) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 1153049062452035672) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 12080021532) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 8855446056262632734764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1126030764565946538) (lf 1108015261108060268) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 116560312827956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 9371954905720602493000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 972854491232206860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 819744752982736926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 963862685005709340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 972862741059141644) (lf 1810587) (lf 1810587)) (node (lf 66528440295513) (lf 1153022670682914852) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15033680016) (lf 116557896908816) (lf 15033680016) (lf 15033680016)) (node (lf 1548467) (lf 6641611585233067819048) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (lf 3293443))) (node (node (node (lf 1155205) (lf 3244369) (lf 1155205) (lf 1155205)) (node (lf 128105521160329) (lf 105563719991326) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973352521) (lf 9298059828740921819182) (lf 5973352521) (lf 5973352521)) (node (lf 139104396091565) (lf 639585919246123016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 810727101253836816) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 109964048269376) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 9076536752677232869390) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1135012667535654940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810645) (lf 1130504671069667342) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 9076843009546522525732) (lf 2056427) (lf 2056427))) (node (node (lf 88253503491431971867082756) (lf 9297870661063897497616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 8855256902879259574312) (lf 4362575925) (lf 4362575925)) (node (lf 1876133) (lf 1130534359494672422) (lf 1876133) (lf 1876133)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 117659019165736) (lf 3020201997) (lf 3020201997)) (node (lf 1941725) (lf 9298059832039456702516) (lf 1941725) (lf 1941725)) (node (lf 140203907735787) (lf 747672310303211528) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 123159530176596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917878962176150) (lf 738675560167014408) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1103514964915290292) (lf 9003056024455457079316) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 963869287243235380) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 7084306415907579953182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2089183) (lf 1130533258775068692) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529086) (lf 1044936275599687736) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 783705508053106704) (lf 1368103) (lf 1368103)) (node (lf 1135012671898681516) (lf 8855401018067335692328) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16040911015) (lf 138003205521488) (lf 16040911015) (lf 16040911015)) (lf 3408159)))) (node (node (node (node (lf 155659) (lf 3277107) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 9371900831738748370960) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325167) (lf 7822284272944942678060) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110461640) (lf 1130534363923857512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110512261177481) (lf 3195253) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 105564793733166) (lf 3154436111) (lf 3154436111)) (node (lf 12470512451469814947858) (lf 1008906380142968886) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7584211053) (lf 1153056753664835592) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956873) (lf 17046986878) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 756691601501437980) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 140747891343368) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323383) (lf 6789149506826970382372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399830) (lf 138549404860536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974313) (lf 8855446048566051340318) (lf 101717107974313) (lf 101717107974313)) (node (lf 13060808272824844976162) (lf 1130504672546062372) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 141303419248833) (lf 9076861061328427384936) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 7046897705) (lf 14227767324) (lf 7046897705) (lf 7046897705)) (node (lf 15369674953) (lf 1080958476622889004) (lf 15369674953) (lf 15369674953)) (node (lf 68726792429613) (lf 140754334613612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 12080578612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1135017065582624840) (lf 16443416787) (lf 16443416787)) (node (lf 140753663525096) (lf 1153049057351761932) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 29139004465157) (lf 774711505823563816) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 1144006672784883740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1071946878650286116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15033958544) (lf 9664659472) (lf 15033958544) (lf 15033958544)) (node (lf 1564851) (lf 783718702192640040) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 140748495478820) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 123155906297886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5973286921) (lf 9298167915131978907694) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 9002677715489687502856) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961376916589078724614) (lf 954842291477176336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7583834157) (lf 131954281152576) (lf 7583834157) (lf 7583834157)) (node (lf 65426781003799) (lf 1135030259722158176) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434528969722038816768052) (lf 1153049057485979662) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 47830836371463) (lf 1008900885470511148) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 1008922871206674460) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 1153056755543883812) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413531813) (lf 7379454313390888255504) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 9298023796645367906344) (lf 4094074925) (lf 4094074925)) (node (lf 860263) (lf 138001057972280) (lf 860263) (lf 860263)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 138549740404776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845455) (lf 9298113875234985246772) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 828737103596027912) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480967) (lf 12215148598) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 139652204838996) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 828747552714588168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511283) (lf 1153055654958497812) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 9371702681051725103134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 140754333892628) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358953199) (lf 9076861034940148318264) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120685952352403462) (lf 7822230214356251344912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 8855446054063609479208) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642313) (lf 138004547862608) (lf 66528037642313) (lf 66528037642313)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 9372026932528314974224) (lf 2751782921) (lf 2751782921)) (node (lf 4362592313) (lf 8265042159511796252716) (lf 4362592313) (lf 4362592313)) (node (lf 1080992019110232232) (lf 1130538761970434152) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 900812293645844612) (lf 3211639) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 25841409253391) (lf 123156980039726) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 954868682172563520) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 6051207673089068548108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 100066497314844) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 86869471903772) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866671304) (lf 1130484879725854732) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280365750) (lf 8781397866791225835556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12819095695) (lf 86871082516496) (lf 12819095695) (lf 12819095695)) (node (lf 101717040857256) (lf 1144001175227400222) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876131) (lf 1130522264732368932) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 9076897092324469669996) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 983068) (lf 92919941079177) (lf 92919941079177)) (node (lf 1876101) (lf 7896026214343152943150) (lf 1876101) (lf 1876101)) (node (lf 132507057873069) (lf 1130538762775740532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485265) (lf 109963377180726) (lf 3154485265) (lf 3154485265)) (node (lf 134705007239381) (lf 9371909876321398472788) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 6125057700878335901710) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 900812295390167080) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 819750793317302300) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 1130537656284774412) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 8560262117887677497380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 954842291477118992) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 7084360464600666636328) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 91269867634726) (lf 16443580645) (lf 16443580645)) (lf 3211529))) (node (node (node (lf 73735) (lf 3211609) (lf 73735) (lf 73735)) (node (lf 3154485291) (lf 139648580960286) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 8559964864919107715080) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87420906365067) (lf 1134996725959720976) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583637521) (lf 116561655005256) (lf 7583637521) (lf 7583637521)) (node (lf 135804250415315) (lf 1144046255204139120) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706483601589) (lf 8560027921910960783380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044238822162438) (lf 1144008874291871788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669463) (lf 117655797940252) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719037) (lf 972868784883367974) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229469349) (lf 6715389541134645952528) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 7449927719) (lf 1062950677531951160) (lf 7449927719) (lf 7449927719)) (lf 3277079))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728398) (lf 9298167918430513791028) (lf 15973728398) (lf 15973728398)) (node (lf 16175194287) (lf 1044909887320621064) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 7969732112650693017622) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 66524279136309) (lf 8855211861385427648542) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401323098192) (lf 1130494776001740822) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099733975230) (lf 1044953867785797712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100616656707719) (lf 7379517363785671557136) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341879) (lf 1080956277599633448) (lf 8523341879) (lf 8523341879)) (node (lf 108807751488355205487820840) (lf 17181139024) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 10603446300) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 8265096202707324796972) (lf 12953559225) (lf 12953559225)) (node (lf 7449960523) (lf 1130534364192292972) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 3342711) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 139649654702126) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7969732107153134878732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 10939727900) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 810740295393411100) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 8560118002699601379364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15100797073) (lf 98965710602256) (lf 15100797073) (lf 15100797073)) (node (lf 516147) (lf 7895981175048344272936) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 94568603549726) (lf 128104447402121) (lf 128104447402121)) (node (lf 179227241021446) (lf 9297978763947629002798) (lf 179227241021446) (lf 179227241021446)) (node (lf 139104396091621) (lf 5239505895649074839560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 7583686697) (lf 131953610063926) (lf 7583686697) (lf 7583686697)) (node (lf 16443482325) (lf 1080980466855444564) (lf 16443482325) (lf 16443482325)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 116560313360530) (lf 1134999476013858856) (lf 116560313360530) (lf 116560313360530)) (node (lf 65424633159703) (lf 864791188308672540) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 140754333827084) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1153040262869221412) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 6641539514444890226704) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 9371756729744811786280) (lf 2056363) (lf 2056363)) (node (lf 1941733) (lf 1044926383417786406) (lf 1941733) (lf 1941733)) (lf 3326217))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 100066832859176) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 7822320306140008218676) (lf 15638012041) (lf 15638012041)) (node (lf 110621361578709332567834670) (lf 738665111048454152) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9731956871) (lf 11274616867) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161132302352) (lf 13422755912) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 135804250415255) (lf 1130481580922486792) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 9002839851673342902292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 95668451344430) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 123153356161052) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 137998642053140) (lf 15101321375) (lf 15101321375)) (node (lf 9445872513899808129212) (lf 1153049059096592422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6641602578041397330052) (lf 6715398548333900709904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980123837) (lf 8265096200508301541416) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 1107986673805738040) (lf 16040927463) (lf 16040927463)) (lf 3440925))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843385361) (lf 7896107283534492270646) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 8560262102494514708488) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 138553498501216) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769429) (lf 1062934733338279944) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975031351) (lf 1044917583902015510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 109962102505544) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953542185) (lf 7896017198347805163550) (lf 35737953542185) (lf 35737953542185)) (node (lf 17248821469) (lf 1130537656955863062) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 1108015258624950352) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005875364007) (lf 7379562399781945344016) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 9372080988917983051816) (lf 12953575607) (lf 12953575607)) (node (lf 108807751488355205353373736) (lf 1062968269717995608) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8855391997673941401616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 7822239236948668891180) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388457) (lf 140754334449752) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078722576) (lf 8855401025763917086774) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 9076861008551869251592) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1335416) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 16912449656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 1130537656016338952) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421687) (lf 9076861016248450646038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302559) (lf 1144031964036055126) (lf 1302559) (lf 1302559)) (node (lf 11511308765289750364200) (lf 9298113863140357341214) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181)) (node (lf 141304224686305) (lf 9076861052532334362712) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 12214255644) (lf 57728185999397) (lf 57728185999397)) (node (lf 1745097) (lf 1008900882584829996) (lf 1745097) (lf 1745097)) (node (lf 1941613) (lf 1108015258960576620) (lf 1941613) (lf 1941613))) (node (node (lf 765696608578928779) (lf 3375485) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1080973869785677896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124990184) (lf 1062926485121794060) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 1080953531370700830) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1008898681950502940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1130522263121756172) (lf 1827027) (lf 1827027)) (node (lf 66528440295481) (lf 972867685371740196) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15033958558) (lf 117657408552976) (lf 15033958558) (lf 15033958558)) (node (lf 1548459) (lf 7084333443002902364200) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 1130537657895387172) (lf 7315726437) (lf 7315726437)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 109961766567966) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047094345) (lf 9371846805035894243374) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 1152999579059339272) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020234769) (lf 116561118134336) (lf 3020234769) (lf 3020234769)) (node (lf 7986683991) (lf 1144031961552978006) (lf 7986683991) (lf 7986683991)) (node (lf 68727597867061) (lf 1153011674090078222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327059) (lf 864785697394393132) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 1008916274136809500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 85221681266702) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1153049058962374692) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608610) (lf 9371657637358869921808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 819747499211669544) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 123156577386536) (lf 7315234853) (lf 7315234853)) (node (lf 1810573) (lf 9371846808334429126708) (lf 1810573) (lf 1810573)) (node (lf 16175194347) (lf 7969741112153366380552) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480971) (lf 12080021539) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 131955623329876) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 1153049057888632852) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 819742003734659206) (lf 1008905283517022260) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 7379454321087469649950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826975) (lf 1130537656821645332) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902398014) (lf 1071957873766563896) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30239724216359) (lf 9297942718657935556624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 963862687287787560) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 127553751547984) (lf 16577781927) (lf 16577781927)) (lf 3440927)))) (node (node (node (node (lf 286731) (lf 3326259) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 8855401004873196158992) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461608) (lf 1099005862830047336) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 756683911430455428) (lf 3277173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 109962840309806) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9371954895824997842998) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 6051171644292049518604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 92369915805724) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573477) (lf 774706000279355420) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687700) (lf 140754333794312) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310192311) (lf 747687703466000420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399822) (lf 139648916504696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719529) (lf 1008893186003435550) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 90170356006948) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345056) (lf 1153051262549065832) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 14362001436) (lf 7046766601) (lf 7046766601)) (node (lf 15369576581) (lf 9298239971626505338924) (lf 15369576581) (lf 15369576581)) (node (lf 13429734148749317144620) (lf 1130537662861443182) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957888517) (lf 3506557) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 1144024264971583560) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 9076861010750892507148) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509573) (lf 783718705078321192) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 1008900880973791260) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 66528305946681) (lf 1098968476817162276) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1335331) (lf 138548129792016) (lf 1335331) (lf 1335331)) (node (lf 1564843) (lf 9297942731852075089960) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 140754334023716) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 131951999451166) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047028745) (lf 9371954891426951331886) (lf 7047028745) (lf 7047028745)) (node (lf 16980484269) (lf 6124994647185017716744) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961448974183116652550) (lf 963859940119330832) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583670289) (lf 12885884992) (lf 7583670289) (lf 7583670289)) (node (lf 7986733143) (lf 1144037459111116896) (lf 7986733143) (lf 7986733143)) (node (lf 112434676543674628493180980) (lf 9076861011850404134926) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 1080980466318344220) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338079) (lf 1062934733740933134) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050138345532) (lf 828753596270444582) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552453) (lf 7822176171160722800656) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 9371810772940340330536) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 1130522266074546232) (lf 7047274535) (lf 7047274535)) (lf 3326229))) (node (node (node (lf 747680011046158471) (lf 3228003) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130303739125925) (lf 139649252048936) (lf 130303739125925) (lf 130303739125925)) (node (lf 1949918) (lf 8265105214304626065460) (lf 1949918) (lf 1949918)) (node (lf 132507192058031) (lf 7969822176946659196936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222791) (lf 12886237248) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 123159664394326) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1130504670667014152) (lf 1777753) (lf 1777753)) (node (lf 66528440377431) (lf 6125057705276382412822) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 963870386419851398) (lf 1080963977066709046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515577) (lf 7379472335485979164702) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 738675561106538518) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953183) (lf 1153051259327840312) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 100617059377319) (lf 810727105817378832) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523358271) (lf 1008898683561574440) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642281) (lf 138004682096720) (lf 66528037642281) (lf 66528037642281)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1134986279257047056) (lf 7046766631) (lf 7046766631)) (node (lf 1441187619047702584) (lf 8855337969871575646252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992018976014504) (lf 140753058881640) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049810471) (lf 131953073193006) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 1153003977374351372) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 109955994902556) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 1134993975837704220) (lf 134702859493557) (lf 134702859493557)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 1153012775078117412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14966579343) (lf 92368640737296) (lf 14966579343) (lf 14966579343)) (node (lf 105565532897448) (lf 6641602578033813061672) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925351) (lf 1044925280483049499) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 1153056760375722092) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 16912449564) (lf 128104447402149) (lf 128104447402149)) (node (lf 125358554284164) (lf 8264961095818015064110) (lf 125358554284164) (lf 125358554284164)) (node (lf 16980484331) (lf 140753864188020) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 7583686701) (lf 116560447045686) (lf 7583686701) (lf 7583686701)) (node (lf 16443449557) (lf 1008922872817385556) (lf 16443449557) (lf 16443449557)) (node (lf 16443662515) (lf 6789140487533087719438) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 954855490918711336) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 1008901980485435420) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 1107970729880502284) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 8781623046772594769956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 79172890492944) (lf 417827) (lf 417827)) (node (lf 1466523) (lf 7379508369780556333096) (lf 1466523) (lf 1466523)) (node (lf 1908965) (lf 137999850012710) (lf 1908965) (lf 1908965)) (lf 3227913))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 94569274638376) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 819754096281436212) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574767) (lf 1153003977105915912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 1144003925214478352) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583834129) (lf 117661166649416) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748119) (lf 698134917183275016) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 8707601874500905631764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965446) (lf 819750800632234030) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 1135024762163740700) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321431) (lf 1130493676355878932) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131228) (lf 1044926379995037734) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 7084324422609508073488) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 900812292504485928) (lf 8389107741) (lf 8389107741)) (node (lf 974951) (lf 1130533261190987832) (lf 974951) (lf 974951)) (lf 3326231))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 105564659515436) (lf 130304812884109) (lf 130304812884109)) (node (lf 15973728398) (lf 9371954894725486215220) (lf 15973728398) (lf 15973728398)) (node (lf 17114718443) (lf 1098953083654373384) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140973581) (lf 14228414548) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440148023) (lf 8560027923010472411158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 9371720695450234617886) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101321433) (lf 1130504671606538262) (lf 15101321433) (lf 15101321433)) (node (lf 9445881521099197104318) (lf 140751984590928) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 819734305072136208) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 108807456308923179341512744) (lf 17181925456) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 11274616860) (lf 3825541157) (lf 3825541157)) (node (lf 141300197728441) (lf 8855392013067104190508) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 1099008061853302892) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971407) (lf 100067638165556) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 9298113886230101524552) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419363565) (lf 8560027917512914272268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 138549404860444) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 819747494782369820) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 8781478931584518651940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15101075615) (lf 100065222246416) (lf 15101075615) (lf 15101075615)) (node (lf 417835) (lf 8264916056523206393896) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (lf 3227907))) (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 95668115193886) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387750406) (lf 9371765740242601426990) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16175177957) (lf 630578719991365640) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 10939924496) (lf 11611021453) (lf 11611021453)) (node (lf 4362461201) (lf 12214796342) (lf 4362461201) (lf 4362461201)) (node (lf 14832803989) (lf 9372026969911710318676) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 8707601871202370748430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 1144006675268616232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 100063611633692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 738675560569667598) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 8707908128071660404772) (lf 2072827) (lf 2072827))) (node (node (lf 1466531) (lf 6715326490739862650896) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 7379517376979811090472) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901)) (lf 3178765))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 105564391079976) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 7896107282434980642868) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503521126143666995246) (lf 8560027915313891016712) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938927759) (lf 11275624488) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835160998084624) (lf 138551887888456) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804116164759) (lf 698139315229851656) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 1044916484390387732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 1135002774548742190) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 1144046255204073500) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827031) (lf 1130522263658627092) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 9076861025044543668262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 7084333429808762830864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 8855392010868080934952) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375)) (lf 3490077))) (node (node (node (lf 9740205152083120300038) (lf 3342697) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674252) (lf 123156845821996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192721) (lf 900819989085880374) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 1153040260990173192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957263) (lf 15033720928) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 139653010145376) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769417) (lf 1130533257969762312) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213253971786519593046) (lf 1107967979624726550) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10478164980977407000588) (lf 1144024267454660680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524816023605) (lf 8264952079822667284510) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821465) (lf 1107970730551590934) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002305) (lf 140753326932048) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6715398561535624495238) (lf 8855337954478412857360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404873) (lf 1130533263338471512) (lf 132506789404873) (lf 132506789404873)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 954842293893496848) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 128108474212521) (lf 1062977065811017832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454789) (lf 3309935) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468879) (lf 98967723868206) (lf 3154468879) (lf 3154468879)) (node (lf 1728595) (lf 9298122883533751631926) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1153051256106614792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 16912769148) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 17046683768) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764553) (lf 1107970729612066824) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805995245751) (lf 1153051257046138902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551816850382935736334) (lf 1135030262339436640) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511308769138242404392) (lf 8265105202209998159902) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 876647) (lf 1130494776941264932) (lf 876647) (lf 876647)) (node (lf 141304224686273) (lf 1153055659521900632) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 729663413244969092) (lf 3408193) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57727112224777) (lf 12885426204) (lf 57727112224777) (lf 57727112224777)) (node (lf 1876169) (lf 9298167914032467279916) (lf 1876169) (lf 1876169)) (node (lf 68726792478765) (lf 1130538762238869612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 123157382692916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368595) (lf 9298239987019668127816) (lf 14564368595) (lf 14564368595)) (node (lf 140753663541484) (lf 140746884251660) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465171) (lf 1134996726899245086) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 92367030124572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 66528440164409) (lf 1044925280483409956) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 123158188507280) (lf 123154966773776) (lf 123158188507280) (lf 123158188507280)) (node (lf 1548443) (lf 7379481348182792060968) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349)) (lf 3416479))) (node (node (node (lf 1220741) (lf 3391829) (lf 1220741) (lf 1220741)) (node (lf 1044936279962468516) (lf 116558836432926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416009) (lf 8855392014166615818286) (lf 5436416009) (lf 5436416009)) (node (lf 16980484325) (lf 666607517010395144) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603750411) (lf 864780748316999696) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583670313) (lf 117660629778496) (lf 7583670313) (lf 7583670313)) (node (lf 5973401623) (lf 9298240000213807661152) (lf 5973401623) (lf 5973401623)) (node (lf 66528305913909) (lf 1153012773601722382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371475) (lf 954857689941966892) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 109959216431132) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 137998239399950) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 9076861023945032040484) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 6346436645261274316816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 9297978760649094119464) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 131952670539816) (lf 7315234829) (lf 7315234829)) (node (lf 1941645) (lf 8265096207105371308084) (lf 1941645) (lf 1941645)) (node (lf 132507192090799) (lf 8560036922513145774088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 14228062292) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 747682759421771784) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135041811574325428) (lf 9003074038853966594068) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963857191810515078) (lf 98966986227764) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 756691606870229022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 1130538756333289492) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 8560262128882793775160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 6715425569931664982032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 9298122875837170237480) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365787996326) (lf 138004279394384) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490079)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371810785588483047582) (lf 9298023798844391161900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8855486620552901755048) (lf 1130537662458789992) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900799099506311300) (lf 3342709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243471) (lf 116559910174766) (lf 4228243471) (lf 4228243471)) (node (lf 16309199059) (lf 9371846814931498893376) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 639588118269378572) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724123619464) (lf 94568939094044) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 963857187447488540) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311374647496) (lf 698136016963354636) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805189939383) (lf 7969741127546529169444) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546511) (lf 1144052854756982908) (lf 10671546511) (lf 10671546511)) (node (lf 106115288703145) (lf 9298167906335885885470) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925349) (lf 90168208523300) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345024) (lf 1153056760107286632) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 15033171996) (lf 57728185999369) (lf 57728185999369)) (node (lf 1876181) (lf 6715425586424339398702) (lf 1876181) (lf 1876181)) (node (lf 139104396091627) (lf 1130538762373087342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154485289) (lf 139650057355316) (lf 3154485289) (lf 3154485289)) (node (lf 134704470319253) (lf 9372081006510169096264) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 6051198666989325418510) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 810740295393411107) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796951) (lf 1135001672419213340) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126021967398977690) (lf 1071941932861472780) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66527500640313) (lf 1107975676206120996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 9371729708147047514152) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 828753601303609382) (lf 7852564517) (lf 7852564517)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 10604183582) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 7379517383576880857140) (lf 57730333810761) (lf 57730333810761)) (node (lf 9298240007368016167084) (lf 675614716265152520) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879765196810) (lf 1080953530431176720) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4362412049) (lf 138551351017536) (lf 4362412049) (lf 4362412049)) (node (lf 7986667543) (lf 9372081019704308629600) (lf 7986667543) (lf 7986667543)) (node (lf 139104664576213) (lf 1153052356020912142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256632915856606773254) (lf 94568939716652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1135023662652096540) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 1130538755930636302) (lf 8523604055) (lf 8523604055)) (node (lf 114852565098911132447113276) (lf 8560118003799113007142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692598437) (lf 7895963147455695224848) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 7986864231) (lf 1044936279022436408) (lf 7986864231) (lf 7986864231)) (lf 3162391))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1818766) (lf 8855446060660679245876) (lf 1818766) (lf 1818766)) (node (lf 17114734831) (lf 8560117987306438590472) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745353871) (lf 13422362659) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 131955757547606) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 85221278613512) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440377399) (lf 6789140491931134230550) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 237595) (lf 100066497855542) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 7895981169550786134046) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348688) (lf 1130493676490096662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 1153055657374416952) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 9297969740255699828752) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 9298167911833444024360) (lf 4228309039) (lf 4228309039)) (node (lf 66527500509225) (lf 138005084799056) (lf 66527500509225) (lf 66527500509225)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1143993478646005776) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575609) (lf 9298059827641410191404) (lf 12953575609) (lf 12953575609)) (node (lf 1925227) (lf 140754334580840) (lf 1925227) (lf 1925227))) (node (node (lf 900812294115631236) (lf 3277175) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 11677925422) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 963875881427320896) (lf 16309182611) (lf 16309182611)) (node (lf 7584194641) (lf 6789140486433576091660) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 116559171977244) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1144001175226662940) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 1130493675819008012) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 828752496758816804) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532881064) (lf 7084324435803647606824) (lf 105565532881064) (lf 105565532881064)) (node (lf 1990887) (lf 1044925283906158628) (lf 1990887) (lf 1990887)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 17046683676) (lf 101716168335497) (lf 101716168335497)) (node (lf 179227241136200) (lf 8855256906177794457646) (lf 179227241136200) (lf 179227241136200)) (node (lf 139104127639725) (lf 140754334679156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 4362461225) (lf 117659958689846) (lf 4362461225) (lf 4362461225)) (node (lf 14564368533) (lf 9298167936022699835476) (lf 14564368533) (lf 14564368533)) (node (lf 16577880275) (lf 738668409583337486) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966046916740) (lf 1008898686447255592) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424767508503) (lf 963869282075574300) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 1130538755796418572) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 9002983975657512042532) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351843) (lf 1143993478645252112) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 810740299956912168) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445)) (lf 3260681))) (node (node (node (lf 2617368583) (lf 3342681) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 95668786282536) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 7822284277342989189172) (lf 15638143177) (lf 15638143177)) (node (lf 69826438324271) (lf 6125057697579801018376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731956875) (lf 1335324) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161132335144) (lf 123158724870216) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 135804653084887) (lf 1130480481410842632) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664461493) (lf 9002758786880050085908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 864786796906020910) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 1144031961552699420) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 1130494775867523092) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 140748629082150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 7379472327789397770256) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 9298059825442386935848) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 1130534360702631992) (lf 7986798631) (lf 7986798631)) (lf 3375389))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 109962706092076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 1080962874669400116) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 1107960283043332104) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 14362001443) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 131956428636256) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882121) (lf 1044920334828765192) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975260759) (lf 1153011674626949142) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269899) (lf 963880277192015907) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 6715398556030482104350) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821471) (lf 1130531059885998102) (lf 17248821471) (lf 17248821471)) (node (lf 9408965512754617893054) (lf 1099005860212703312) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774343) (lf 9297978747454954586128) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 108807751456828358694338600) (lf 1044953871208480856) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 11543085084) (lf 2751766537) (lf 2751766537)) (node (lf 17248559293) (lf 9371900847131911159852) (lf 17248559293) (lf 17248559293)) (node (lf 15906726059) (lf 1130537662727225452) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 963880279473832008) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 9076536751577721241612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 139648916504604) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 864783491727163420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 85221547048972) (lf 1810643) (lf 1810643)) (node (lf 66528440393817) (lf 9002839860469435924516) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15101075601) (lf 105562780467216) (lf 15101075601) (lf 15101075601)) (node (lf 94905178124558540946620442) (lf 9297933724652820332584) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990819) (lf 1130533259848810532) (lf 1990819) (lf 1990819)) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 98966650126366) (lf 128105521160357) (lf 128105521160357)) (node (lf 179227241136134) (lf 8265006131814288850990) (lf 179227241136134) (lf 179227241136134)) (node (lf 132507057823917) (lf 7969624018563054534664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 774708755769425936) (lf 11610988677) (lf 11610988677)) (node (lf 7583834159) (lf 138550679928886) (lf 7583834159) (lf 7583834159)) (node (lf 16443416725) (lf 1008923972329013334) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 8781388847497343172622) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 783720904101576748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 1135007169977434140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 1130493675953225742) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 8781695104366632828964) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 7379409277394614468624) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 7896026211044618059816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2007269) (lf 1062940781927301158) (lf 2007269) (lf 2007269)) (lf 3195149))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 109962437656616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845983368) (lf 8855337974269622157364) (lf 127557845983368) (lf 127557845983368)) (node (lf 13503584177088541573166) (lf 1153011673687425032) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10671497359) (lf 11544059948) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 698140414741495816) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135041812513980596) (lf 140747421122580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 1144009973803499566) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 6641584558137745408030) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 1044920335634071572) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 1153052357631524902) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 7379481334988652527632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091061) (lf 954855488033030184) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 140754334187576) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 9740205152083120300036) (lf 3244397) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890756680) (lf 9298059833138968330294) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16040911023) (lf 9003056017858387312648) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 16107044899) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 16107110512) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987498068) (lf 1071941932593037320) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113038991888536552793096246) (lf 140747555340310) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020038606868) (lf 116559172272212) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524279119913) (lf 8855337962174994251806) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564942040) (lf 1130538756467507222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904033) (lf 140753863868496) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707362447522) (lf 900799098364952592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 7379481350381815316524) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404841) (lf 1130534362850115672) (lf 132506789404841) (lf 132506789404841)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p36952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f441888a10f6201ec03e8029000a446c07c8eb709d206140c79131a2323bc2897c053098e3bc4897807b00fa00a488d80f91d6e063c274512f8ba2014c896c7bb2257208c41d843aa2530bf409851279cb63c9402982a11d6e03e403e87bb104620ec21c84c3098a3cbc38a91258ed63cc2274c0f301f23adc150829921ce119c13c846d07b2155c0d344e789ce149427451238d6244862df85a0a23f16fc25a907ca23b0cec87b511b805e00ac74c5119887a054488bd0f1106d44562638ad4a2271754267843ca223064486d510fa1d6014c43d807b221b21743dc436980c6024a1b3c36707560da2885c5b30c21442602a80990021418e0d79062a20f1b7417486e0a1ef06c487b510582d605a400b80df011d42460d88335043207a484885f8a20706c414581e7019244063fb90ff912a1f1a87ec0170026059287dc01302cd43e684f807aa1ef173402d81e8a1eb06c4089833303d243ce0a987f921e322143e950ef8486117404b432b83a204d4193c32b07460c9a876c1710e76152c1fc87651f3a062a7fdc55d09c105b62058ffa82d305b400e81688dcf045c09b46e18dce164437050eb8b9617da874c5c303c112b6256852ea1cf027c06050e58d621b7a871c6b121c316fc36f50df859a28ea86ec40306c1436e08b8166a1b316342c78682a1af208c43e50d58b763fa2869c8a121a320c421d50cf8d6242f2866c1170279432e04f80f08e331cfc39e87908e2b1c542cb8718a19306e4863c5e5040943161fe9000a18722ec410c39f105e2082860c8b7102b227c40a50bf8dea1bc456050bd8bc21dac38950bb8e261c441af84e2a173123c35e50b79066222e451888aa16b0c2409b50b38376095c01350b1887642be843807ca117014c84550ad866a07a2855c5d9087542a602f843ca14f1fbc446c8851119429617283bea14706e42f185a0a14307a484fc82d0f6142162239084a13b155c237509b846e178c032820093df426c4f786c313d5426e36286c714114266253907c8fd701e43f588a30f65425e43b8805912a201284ac5f52127079c848c82d10e5423e4508800a10b41e48428078a11b41ac420508b8876422603c90879062421645087b0a107095415150819bb20be46b2507f9156212644f8848a0fb116483dc03d086941e60d887f3106207a437a843ca0ef115c30550758bb61832838c377157d229e29d90710f4f229c3d3907390c215b2838c53b0e8d41be1e38414913b22ac39a87a98f522272836c7e920d7228441841c7835e071a3a4c7390e9141a6031808ea0cf091c12781ef011d1d1e39c8746a0cb26944ce814d13251fb63a090648f831f043f650658d6614ba831c2f90b5200d40e45061870a1fcc4508816a0bf095405180f0a0bb1b643ac505b822e04e282cc567081a1dd282bc73f0abe1c343b950558daa1b3c2d050538e761bc43b0505190ca219c415475b8e7e10042ac87830ee617841ed85410eb6413e30e8140a09b156439f8783209710043ba504989a2213c3f2504782de15b424f817ea08b151c3ad50438e86158c33a8775075a188a0a0c73d0eb21d6c35885b90b4104ee09d8017028141060db803b0b820c6411e81de812f025c00980948f3700443cd8798a07f15bc3b3903d9162217a81dc40b0eed40e60dc834f0472080a81bc68f0b8e17e281ac5a9038d40ce2038770897712ac25d852ea0630bb41df502f8a8611a2816c2e506c540ae0c780f10042059a814c8a110e51e863d088550a01409e08b816a8eef1cfc3bb5025910a2062811c1b70092009a810c48d0a5d407e24d8500a03b150c29748819142220280dc18f02ca0084078501991461faa80bc6b10e2d02960bb80a4a013073401347e1a0121f8280ac65105511ebe3f087af10be15ba809c73f040a178c2f28776a0231794101500f83720812806c11702c9402e07782a8a01322cc42f50078b361b7a802c681200703bc800c25505513ffe0ce8a1a9ffb3fc42b74ffb8e7e158c34087748f8322543e047cb910a1f2a43fc89510fd3fe635886dc9fef15041ef8ff58e7a1d6a7f9c7d910c11ffe45487fe9fe33e8c430484f8f52213a7f7c3d91fa53fb6408889f0fb51dc639f877093bf0b5415f89de9fd71b141e7874a9fd318743274fe79022227c4554fe584aa0a927f1c5dd0c153f8612a864b039e09e230ac58d0e25184e309858d0c290b7e13b83bf037e0b7c1814fdf8f5622b27eec0a70c4a3f4a7edc5e10e253ef61e88fbc9fb322c44524fd79f463f361e68fcc9fab06ec0de83be9fa7095413e4fb59f6a27f41648c149fa30b4416789fc9f9f1cf41f0864d0eb93ebe39c8fae9f9b1ce429d86c50e953f2e7d984149f93209c3ecc8a90fb13f1e0e583dd04ed3f16413880f9152203a464c8c9004d3f0e278848909453f0605f81d504fd3efe09286bf09813ef629d86290e993eee1728fb896930f241e38b489f7309541ee83be9f6f05bc29d817e9f6b0b2c16a89d69f673e8c4134fb186fa2a827d7c53b0e953eb62d9860a9f5716fc21a482d91421fca3d6c7ad10593ea620583fd0f1d3e9e08b80269f4b12342604fa39152229a7d0c8251f3f22cc3f04f9d91721f9e43387e6916322cc4584f9b814e09f27ccc3dd04f11f7645888b310491eae3d587dc8ae705bc29a83c702fd15c62b985150ae13e5e31183b90a5d) (ReplayFast.packedGroup 6 0x23742328a63004e12548dac55d0a5d469e8d391b2a26344bc89851a7800a469c89c8ef0a34f014419984c7234e054a89cc02d1da200a489c905b15b612fc3968f2ca35f44bc8d78f0ca2633c342ec8051036203cc03780f901fe091475b8e99235e3c948d891b3000a00b47689193087a20e442e87fb03ce0a0c865901b030a44c28b6d16d0ff946ce028915ea3631764196835320f23bc43fe84c7104620ec21e51af80a245dc8afd15f215546b62da8457008610d423284a70a5e135c8d5c5750a2144be0dc8f290bba014c897820104060cb41af8ef1235601ec00291771e4a131c0a987d3110a20dc21e85d101f23cac1508eb6a3570a0c3dd8823111203e475b82a11e56186434585d10cb9465e2e8843aa25f03cc6c88d8d01f203fc75b8e99232e44bc30286092347027c0dc8043086a009c2328491234544be029806f1e4a027c0dc85dd0b6a010c3058027225e044410290cb065a0d7c0c28ef1029e131c8d3c7d522a7454c21c5197a32e36346c886050c12010c21a8465094e468e297855d032a432c2b181ed0e29465e2da85dd20ed206e793881b2346465c8c7512ba2561ff28cbd1a3040e168c0dc85df0406184419691971e5e08a478b9039234e3bc28d4d1831e51469e22b90ad1e49465e2ef81b92346081c8cb435d80a645ba1abc35706ba0efa8d2c5812115468e0298581216146863db807ca20f130c287481b9e4e441c40d50ad8baa42b28cfc82311354676451886b0b1546362d882072319466e0dc8202912322844485197a32e080a8ccc5b50c21465e1a882291e2d464632e885d110d441e1148f17040e441c8c7c2131e1942b602984c7215a10f2899c05322e201da883c0530372177c81c82031de20cb41a88f2f2226133c856c831106e228444287b10fa601dc002815284eb175c856407fa32244cc3a8827504de441c7d483be80fb01f4000807ea2f70d44101511ba30a3cc240dc81b22f63c348c78467223546560cc8394a327130c26390271de1462e261832d02d545ee79385df0372014c40d85b100de462c792807d0f76208c41d917b0406081489791830c1545ee8b7917b1e5d462e79385df2316206a8c8d1330ea209547e386e0a31f1764845518da30618328c5c5b1230641da8c4c4db204d461635887510db9460e3508f30a2ff1f643f1501784ba0efa40dcf291e4e405c793805322ee01e43dc885d0ff6206c19690791e1a177c3dd8823107645fc77891131e5e460c2e88f2b1e621dac34f918903da18342c89184a3131a0c2cd91858872130c3885183a30a3c9a857c047215d45fe029917700f21ee442e87fb10360cb483c8f0d0f76208c444918122fd45ae2c5869f22d541e60d885d903d1206e40d805322ee01e43dd8823111220ec03790791de2444c797918321563c3283cc7b910ba201c3dd8823111220ec3d988a310d61ec445090791e2e45c478691278bbe40e283cc36d23123cbc2ea90790e4210f47868f2d1e62130c37a81b90bbe080c2d9912708220df42be816b022e04745598a9d0c120c841ef8794a24f177c0dc820505060b6c34291270c1546262ee918109b63c3438a871703621764356858b0c32461e8928f2a903745dc40d917f9e5e1754845481ba2fe3c34029917700f21ee442e881b0f76208c444883b23060cb41a88f17070e10448c285d11e563cc42be876b0d3e1e4a8c2d1772115460e2ef81b9040a0a0c79891830ba23cac3b58715098610e28c1c43d09861c543af876b1e561864345865aa303177c0dc835f09b6081438a82830ebe3cc43b58f2b0c321a2c2e8865aa2ff014c8bb917100f145de014802d1da212dc2da90af88ae10d2850c1b10666428403e501780a63c9480b91771e2e45cc78681b90bbe08e41018351215d45f634f8f30a2f30a2c0f3517780a61c9c396807d1e623cbc79687bb0f721774358882310ba20ec3fd91771e1a45e48bdc35f22d23bc28bcc717217a130c79585d1087945de0d885d903d210f419684c30e2d42be79790af22dd45d641c914f03cd405e79490171e1a45ce029807d22e31eec8b6c823107642aa8b5c6191e55405e0298f2500fa1eec411883b22de3cbc3dc885d100e177c0dc806f202e3adc8b48ef106be081414182a11e5645b4345810905b2099c74c501780a63c9403e87bb104620ec8b78f2f10ae177c0dc806f018645ac778835f04060814897916d021e0d7c2ef81b90b6a010c21a849b0a8602d428080270986045c08f9017098145be2ea84c5087945b62ef81b906be080c102912f13fd45ae0298f2500fa1eec411883b22d3131c21c51678afa14428b2c3330e560bf483090f6a2c7004c2df84b508694586896807aa2bf20c445087b100f545761258a5ea2b7004c00e9159896e04e28abc4db229b45342885155a02e3cb28a9c82310750c6e25c831b0279454638a87170bc241328a7c85d0ff545362be8f30a29706c40f4911d03ce0cb47978283229317843b590bd228f166c34151458b4a17da26cc4d909aa14ba8a1d13d0bed45062fb913f887644f68358872800f01ac78685d900ce3adc0018001000e0a2c88181e7030a1ff4411883b087a130c262816922770d4c7975139805a3b4408b8029226f109409c5135851a079a899c7510c9e166c36e512f83da081c22f91279cb6110422b8f25224e3cac2e88053225e)) (q (ReplayFast.packedGroup 6 0x1ecc3dc87b11146217445087c9100e1f3c0388435215e010c74c87a3065a0814141918323a20b623d1cef11da2044c0028441220e054a038c49b096e12d47688f2d022644a2003cd911b1a03cc07f91a31d3100160388f27103600140328f0d00c23adc145804b00c63bc42ec81b10486001c79284c7087a20e442e87fb03d60cec79785dd2375001e0328f0d00c23adc145804b00c63bc42ec81b10486117487780f3021a3a640038ed1239a07ac196839508423cc2184c5a3096e41f2003c11300621e8a002cf2700e200140338eb706123c342ec8e5b1036012c4fd8f2500ce3adc025821301f2001c87c885493f745dc8b891d690ab06c41099178800b0c247788f0d0bb2396c40d804b0026007442a8f25098e10f441888a10f6200144fd50ad8aae15fa4fdce5b0426297c03d802d226e3b42002c43d106222843d8820700f601f4002802d01e644647688185235e04da42ac04b1cb60c247868855042627ea84fc6b10e2127ee22b8a5e90ab45dc103915e8613396c0358ef1213e3c940348eb7103608e42ef804b003e03e42638d911b1a27ec42a80031da242b41c9839503fe0c2418983fd05060efc14d8f2b13fe465a856c32d06a242b4797509f903645dc0348eb700d63bc411c85df0096007c07c89fb9b22363403b87bb104620ec88991971e5e3cac1a88393072a07fc1eb83fd05360efc18482e91da21c5c2618855805a454a40dc81b00ca3c342ec8f1700c63bc402588551e4a131c4fd485580ca0184031845d1e1a3c5c77883331d6e2acc14591c91519206e42a804b1e2e396c40d8f251e1a0d347789139213d0d36263834c90ab396c0348eb701f2396c40d8f2500d63bc42638f17002600748ac802d1da204e424d84bf1e5a1cb42808855110a08a48d051599cb6206c792806b1de2131c0259153a2a601da40dcf170096206c0358f0d22ee427e10b915e903745dc78b804b1de2427c7868ef1002600748ac80691d6e45dc025881b23af03e403b481b80961ecc3dd87b11146208c450879910761f3c8898f2f08ae206a8a9d1530f75206e768811300d23adc2ef804b11de206c008910b0d6207cc0f78717151a130c0638150a29f00b48af434d842e0d3284fc21700f6427c04a434d8bb2473c04ac33320f101c60388e5b1e4e0d348a7824301e602528a7c0f3012a3c5c8eb8ef101e608ec786914f23b3116c047514f8bb2017c0d880f3002a005c01b8e9901ea3adc0c780f102ca42ac141832d229e20e28ebc0f323ae025622d8094a3af0174079820704763c342ec833320f21ff4411883b087a131c792845d23ab00f404751d3836204340858e991d6e0264145805703d645b688080cca2d700e4046427580be09d289dc05f22da06524fdc33313f5206e7688f171e5a0c9c17e8aa0869b3c9c0388e5b1036116c1a650398986131489d816a869b090c04a824320723c34309916b1de2024c01b8e9902163adc1458a8d232a0d3415182ab04aa1a6c53b91d184ce3ca28cad19521f945ae12190391e1a043474c8093005200e4768811302163adc3d1c5d900be06c404c828b22121e943d1879910462174451883b0ff61f1421e81eb029a032281cc6130372177c81c82030c22442c778832d06a2168c2d88f2d00ba3cbc79486af0baa133c8898833106e228c442886b0fa6054c007916b1e61473e274843ca39b176402f87fd104620ec21e84c3239712dc28749ff819a27ce87f883490373c5c40d89f31de227fc22d91caa29f453c0f551cba37a3c341088a5e93ff08ec786845b1d32268410389ff229b042c75b49ff8bb2017c0d8828b0132079c88187f50ffa061445188230f3220ec21e84c321b6059c7688111006200424f9cf17028601748a691bd1e1a176419989f308ba3c9426389fb887a20e442e87fb042241e24f9cf17239602444e589ff13e600e41bf838113d227ec17283d70641472e7868f1702163adc108828b177a2e9c8e4d0dd08060ecc15151c5a0d610f28a6c05d1e2e081c11d8f0d0362176419981e90ffa208c41d843d0986131c792845d2299206e40d8207237300dc086808c903746e48e2881aa38f079c16d908fa11e1fca8e2cf0d0bb2017c0d88f17238a11740458f2513561c9c3968f2f1e623cb435891c720f2079c196828d217a3caa8e3c5d900be44aa8e2c10d1341470e01b91c1821a023a8dfd17d1e5546f62ef823b2377116c8cc51b98476206e086899480e33c9c038881aa36f0ccc0f451af871e06828c7c4db06a605a213ad16f09d206560d8827480e30654038918ea32316d4306518d89861c52897c11302a501c62ef81b9032a081c101807104520b4c07c8f171d6e0d4479785df0372081c10082a11e56173c141918d235e3ca441c8619232111962cc8026832b014c8978f2f032a3c348d98ef108ca00a401691771da23c948b784c520b620c424d84bf11423cb4428871f0a0146ce19d911320f213a68a7883888cb44bc797805300f61eec411883b235d06568978f2f0372014c0798d911b1a03e407f8eb71d32027c8d7883111421ec48d98029005a3b440138465023614bc0ca84e9219546ce029807aa35f175421d512fa25e469e07f84671d31464e232852ea263063c0b4512fa25e3c3489891af1e4a01446c88d8d01f203fc75b8e99013e469c78b91b1236600a40168ed12326) (q (ReplayFast.packedGroup 6 0x169c39490eaa213039c0135107800a40dc2fb8f2b0b4e19e48918f2ca207131c21e50f3836244d242ac5cd10a9435e002872b1e5a3cc425c857d0a19418607f8078a07f172c89f4e5b8bca45ea40bce5b00a6001422685cb102e10ea7cbc4250a193c9e3dd90d70be9226e340903a902f001422685cb045a20e4418885d114221ec3d8807d234e3ca42d287a38d2a17d2356c7b100e9186602d90f482ab150c260414f864e0bf454e400f8a9640fa003c2fd15550016003804b1e4e003c72d806300ca01847788f0d1d6e06c42ec80050bb617747958f2f052e133c19d9060800b003c72d80051e4e090c8dd4071829a0342002c007001e396c0328f0d0bb2018c778804b1e4e3c5c10880950ffa208c41d80051e4a01c42ee889a800b001c0328f0d00c63bc4009800508823c9c2da8155086901c6003804b001e396c0318ef100ca3c3478b8333042202543fc88850fa61fcc45088170ffa208c44480611d6e0a2c2ec8f2700e2020488f881b1e5a3b4408982fd029e44a41c144d788220682038c00508823c9c30986110b623ca48df86190d161972007c007002600142208f271b2236342258f250b6a206c21a8ed10a86129c00785df0bba3c34797821309ad003e002844b1e4a001c0098f270b6a110421a84a70a86206c7688d911b1a1844103800f04723c340388f2f09af423c3e48ef080e3001c025800508963c9479384410b6a1844305800f04723c342ec8207002610d4253854322c63cb400f8f3103621a142da8d910d3e1a847958f29051a18642d581e70fea1ff4451882310d622242c5865b0d5a1d7c38885a109ae3e5a007cf17000a112c7928007009601c403580691de21e8c0078f2ea0c320740f540c9842e0cd48308194800f00142208f27000e0324792844b1cb6090c4fdc03d0125220e06687c391421f0a3dbc8951105032600284411e4e032412190ef21f2024c7688029006e3a643db85c50bbe176c2ee8f0d1e563cbc14689fb1de203cc8ca832d23a527ee0d8805d02260cec0f587f511461e64884914c8f6f001422091991e4d032672d8f27000a206c76887b70bbe3c342ee8f2f0426423c77885c500a606c42ed8f2b051a079c3fb88950f8e16d422090f300863a6407f89fb030a063c75b8099019127ee00284411cb63c9c2da87b70bbe3c342ed8f2b10363b442ee8f2f0426423c77890f3002e171402981b1051a079c3fe8823107627ea847c05302261ee23dbcf27000a396c2da84411b2236343db910301fe3a64021908ea207396c3db8f27000a11042da861104723c342ec860b0d0a081c02990f300863a648838eb7021e0a2c04c84ff220644a62089119830a0682883c0171e1a17640c790fd02ce0cb4261881d20f143ce6c88d8d211f10d42a184a70f91215e84782d88f9313648d5852e8f6f3c9c00284410b6a184411c8f0d040e206c76880531b22363477881130f723cbc3db80ff235a3a623dcc33b099e43cc83c47b780a6001479384410b6a184430582391e1a17640d8820722ee01d43dc885d0ff6079c14691be800f1f2478b80071e1a3c9479382110bb2017c3db85dd1e5e13140ca881d8ffa208c41d843e8f6f3c5c0038f0d1e4a00142258e5b1e4e16d4220803d0422176402f81b10c161edc75b828b03ce1fcc4508801103a1a1400284411e4e0b648c18f2904ce470474c47b7800a1104792844b0f6d13fe0d891c682ab084424d85d900be0ccc263809521ea1ff43f987f91da2208c4508885097e215c40b87d31e5a0554396818509fe0e1c2b48411034943e601c8092a15f12d4287481b8b6a206a447c7fd0d96208c4474807831e059a3e4c00700e2396c7868f170422176402f81b1000a11043e48eb70516079c3fb88950f8e20740668099100d27ee0b388cb898610fa461c10b011d226e7978893899e10fa40ec0f5100f470c74c47c9800a110400380710f6f396c102c10b23a901c600284411e4e01bc12285b50c2217743db8f2e800f00142208f270372177c0388f25000e014c02c8e5b1d6e08ec10080e1012d01c60028f27089601c2003c0071d6e1f244038f270bbe06e4002844109b60d7c1018717040e08ec2c88e5b0c1645dc07c82048f93001c79385df03723c5c00284411de21f2479787a31cb608ec30982010406100c1b283b322fa0aa23e4cef1000e3c9c0078071a37a396a007ceb71e4e177c0dc8f17000a11040379177045203e403a85b520ee1ecc45187990f7e1f240388435215e010c7688e99021e044c04c9109016202bc4658267025e3ca4461863122460c9a003c00f000e201e4038f2e903712dc8574807800a11043dbc7b70f9f3cc42be85128f9b22cc40e839e8f6f3c5c25b84b51da20c9c79682fd0e422aaa003cf270bbe06e4002844109b60d7c38b82030b22081c11d860b1cb645dc003820580ea1eec4118889230246a2007cf270bbe06e478b800508823bc41028f2f0baa133c19b87a31cb608ec30882012216168c2d882a11e5a3ca479586af0e42186437f88931136228c411886b0faa162c00781528f470cdc26785d5000a11047939177045216d43d18435215e010c7688e99022603fc0a980750fa622143db47a3866e12d40388f2d0f9a1abc390882311361bfa102cf27237a3bc479385df03723c5c00284411cb645dc11485b520ee1844342800700ea) (ReplayFast.packedGroup 6 0x2bc441c84e710ba179443d822b230101fe0a88f251e1a01c408b841d1072217443d800508922b6c2e588171b223634115838714d244a48a285f90b46022c7968f290d0a26ac25f8f31058201fc54b441d902e019400284490b9610f48b784c31e5e0c261af816a82a3205c0388151088212dc83e85bb0a263ca400285e90d2a2bfc14bc57d0d55054614b8f0d000a172c40b815110ba20e421d4297815e205c00285cb00ca0c2478b82371cb60a5c7978ef1222620e442e887b0be2205c11b8a6900ca24140028d911b1a0aec34782d1152e3cac7988acd0bc60a7c14d841d0407080c26ec347077d0e1e0328adb0b9608ac53485f7011621cc43c89ab114222144188819087a130c0b5832d03da0e1c15e8a96861302bc00285cb04564502057c309102d01c60028ed1015e194c78680710892137439187291e5e3cb479886b10cb6001422485cb065a0d4c77884c7225e445c21e465b800a42f479585838362172c10a868f051a3a640f385830ffa208c41d8889087a236c32d44dd800a01c422486531e1a02bc2e5881709ba1ee677884c7096312c421e44dd89ba3cbc1a980050892172c40b815110ba20e421e84c30e2a461c2f7c215036240dc146909289bb205c00284490b9645bc258c83910ba054643d87fb15b606c410a8a690bf2079c04582c1135501c63298f0d015e001479284dd08821ee42f785eb000a205c88f8f2d1e621c747978ed122ae3bc40898071065a43dc3fc88850fa6054c261916680e33b4408980050b961f5425887fd0fee1fe44118895110a20ec44487c70fa601c41468f2b0ed6232c38a40719da2044c40b80050b960544079914d00e210fa0a8c0050b960544795843f0cc2236e261917082a3205c3b590bd0e2a1644261907d02a214140c28421035112c640b803d036200140f3828d05163cac75b914b217a1a740308591011e41f408384b108d11f5687b8abb0ff222143e9815309861c543bf85108f7300143298f0d0f72236a3e4c6af099e0cec3ea47b9800a205c79284dd223e3cb42d38441015e194c78681b11da2172c10387c91de2044c3dc8f2f1b1e0cb43cc8eb70516079c3fe882310fa17cc3478f2b1e621dac38a90d18aba11ba3ccc817007a01843cc808e9b1f205c10380050b962af487b838d0ffa2b34411887d0be60b548e989aa8f93205c1038005223e3cb42d3803d036236446c68063011e1e6475b828b03ce1ff4411887d0be61a5479485bb213241f425887c88f33042c40b44dd815e3c943298f0d000a1e646c78ef109ba08548d68816a18f17848bb44dd800a172c10391b31e5e137479685a71d323cc4795876b2272208c3fe90f722960cb434287150bea130c84ad1c510e53a660d88e989b1f205c79289031e4a06c400285cb040e363c79685a70e3a3cbc1a984db0e2a44947958e99851a1a3c84a4d8f902e447c79247998f323c92481c03d08b20da246dc21514d12266002886b8b9644aa3ccc81708b22b6a329c0af1da2001440b8065046e396c79786531e4a1124262872322de20c441b88a1110a21443e985010936127c79685bf0f320cb41a7912f1de11e6640b823700ca06e400282030b2e178c7958f310dba0e543c38751236e2bfa329c817015e08dc0328653088227ea329c817015e08dc0328e5b1e5e3b4400286530e3a46a237ec4210729194e40b823700ca396c79781b9000a172c14b8ef10226133c8898833107220dc451885d110a21ac43d88990fa6054c19682030bc6194c7954297902e08dc0328e5b1e5e06e400285cb069e07f410185e31e560a5c261843d106620e4451885d10d621ec44c865389ba3cb42d386af0be21bf432989030b15137688f8816852f0a0c40b816902d6061400b808d01e6037475b9197106a43fc06840afa3763c9478b8ed1000a172c0578f0d04320a5c77884c721e90a5e79280050b96112478b872f015e3c3410c82751e5e36446c68503114221cc2fb9129228a168c7968f29052e137c26e9184852f1ac400285cb22ea205c03180050b9605a40b5818f004a3adc14b8f2b0bc218742d04503800a172c86840af800a3c5c39784491da2172c40b81b900ca02bc79785e50a063bc4263843d107220dc42e888510f61f4c897832d0406431c10391068a073b4478b80af1e5e179440b80650372001439784490b9640448ac8207227e441a198c6b1224619dc38d40af800a1cbc22484c522de20cc41c88311146217445087990f7e21ec44c88510a02140c24e8817007a205c03280050b960cc404691b901e6042c74c8eb7006208ac04c88db002204a40574331800a363c10385f70bf2161434786ff0dfa0cc40075165843245923eac1530dfe467c3ea51bb9da23c5c40b911f1e5a0bf419380051e2e205c88f8f2d0e562aaa8dbc6871e5140460dc835f202146b622c8a5ea35744f42fa51a9a23e3cb28d3c1850345468e0dc83510bca07fa8d0c56508d9396e0dc8e5a908f22a442351958d0e17d28c2c4630a5d460e3f6852f023e126225ed1470e2112b625e84aca30300142fb91450b46169c7948f2d0d6212fc89186350db945f60d881e8a2f706c42e691b6a2eb0cb48959078852f06c48cb829722e945e62e5912ca2ef1dac38851718ebe1c528acc06b03720d7c8635155800a1cac8aa51538b72461289cc83b000a44d62e5843aa253)))) (q (q (ReplayFast.packedGroup 6 0x3bc638e85f29b3342342424d9580ae0a2c0f3910101a125de40b891589d221e23d2c5b10c15133614580990bb23c92065c06301263cac065823b1e62081c1478ad515b613d484e8ad6851f0c2475c8f291e1d0a1e02c8f2882f33bc440b40cb80c63cb47de8063000a081c795808f01e6470c238836d048e3fac06590130e4a14442be8f4a8197050c75d8d951b323d0c74e8ed300b2175404c8031087620d441d90ff019a032c143828f030a059c08887a5036a25dc266818b0fc60e7c0bc8914a0271a64808c5cb0bf221dc7ffc83f09053ef6795820706da091c23880051f7a3fae1af91590d021c527decfbd1f9e3ccc3928f389f9f1c9c3978f429e7b1a6434b8f3c9f7b3eec7998f43098a2b527ddc5cb0d3217e4439906b087610dc02c8eb9098a3b0a795cf2b1e6314442ba846e8a4b14942374f2f88060d8a796d11108dd3cae03180051e2e11c474c85db0b6a023c08684690d36182a794c8170bb20a2c7784f25819a44040f34f17888611147994f0d902e176414582111de320ec3d181e69da308ac1088f109d6f178c1004e998a3a11ba6c8d16d0361363e2b485109b1b061446dc32d02d11f2e3e580108baf175c84248b38a6a411a2c1c05f0b0522a62f290ba8663178419848a380ce4412450c5cd2121227e226910e9137085c85043878b9a0e1a258c5a5096117be2e685ee897b178425e489788ae27ea064c05101910d3602f834c912b019c80d488580ce40aa438c1b9202501fe035807e90df11248944855809a2152436c05f2365025602f809490cf046485a4865835e40d242ec73d20b91d6e3ad904c90b7153c82948598b6a41da3a7cfff144d05fe0b7817e830f05c40c3418d82e206320f5c7390e9d07160d781c4838706bc0e141c9835e07220c0c16f0301060e0b7818282f705bc0bd417d82de05f20c5c171031506260b88188836306c40f541e78362079a3b1c73b0ec51da639d87688ecb1cec3b247618e761d82422c7391f7920be39c8fea8e971ce43a5474d8e721d323b3c73b0ecd1f7e41787de9047219c432480b9046202a3d2c8230f491eee41187ba90132174404483990ba20e2408c89f10212036454880c873f22a41cf451b9166146a409c8b310251e7e442879e9087221444b483f912a210a171c8a305c51efe45187be8f2f22843cb458b90e2162a41ec86f0b15207e436858a8a37216428d480d90b6146a245c8450915118641e8460901320fc230439f903e0e7a171c80905c5202e40682e28f3f202c17140118f3e00423cec79d00211e5e3cb80108f4b1e9400848998b36193a444c059232d21f603191b890f3017c83c435d88960d72428c1b721d120c60dc909a90331d0485c481780be42aa3fec73d20891fce11290628fab1cfc825412382ea048a35ec7410d79097e0dd825e8edf1cfc3b747738e7e1dca3bac73f0ee908060dc820083ff06e40ff41e1836e07820efc1b703bd07760db81dc83fb06e40fe46238e86188a3acc73d0eb11d5e39e87568eab1cf43aa42f1837a0bc20edc1b703b5065e0b981968ebb1cf43ae47d387aa3eba3e7c06b20211f1e2b1889a8f3301ac89346fd880e415a281c73f20b10c3e2a38fce8613016402f8eb280e30ecc1d68362800b01c402f8f0d0a060c24103800504563cc478b834f0df90c26038805f1e1a06e402c8eb7102e140c031830f06121e6404680d701c207f40ad80268f3300f440b43098f32110400285cb061e130c21b883910ba21ec2ae807100be3c340dc85031b1a205c11b8f1706121ee48a290370b46169c7948f2b1e5a178c30e85a108c61fb2187c07100b23adc40b850300c61f1c085818f061e02323e3c79900e2017c78680591d6e205c28180630116063c81581ed02d11e6603880590f323ada3dcc5cb228610da32dc48d09c10c3e00b816681a7034c0134281861e0efa13dc27b074a0a02329c6730d49140e778805d00e1107601080c0870f085474c4309800a1cbc1c38f2483d3172c0f4902921d5080e2018fba815f08dc03281b92136178c14d829f040501fe08b830880e3205c002807f00e23c94224872f0e461ca478b8f2f1e5a3cc418d86b11e1a196c10a91b080e301c40578441096e1f3a18dc065046e396a057c071015e01fc20e8f0d0ca63c5c18d8ef11e62140c4508873000a172c10a8e990bea3cac342889922951e8e41187fc8d0f1dac38a431b902e00e40028063022e0c6c796871d1e5e0d4c8c44653815e00142e5872b0e4a08647968f2f1e6212e435891531e52194c778917b0ffa208c41d887d087a17d42618687218e3caa329c0af102e00142e58063022e136c0f490c711423cac4399194883b205c0388065083a3c5c11b845921f1107603880af00fe00142e5872b0e4a3cb47978f310972107441c885d10f6454c79484b184561e8a20ec0050b9610f426190d6870f1c9479785e509b60d7c8aa4151843245ea03fc00502a23c94224881700e2172c03f87b9070e001422488170b96018c08b903909610e1e00284490b963c5c10c82751e5e44fc00284490b9643ac89491450b463cb479484bf223507a60d887f3106207a48c5843c80ff00140a88f250892205c03880391e1a019403f8f17046e396c79784c522de2bc441884e71142416c428901e80ff05440028f2508923c340dc80710b9601fc77884c7087a) (ReplayFast.packedGroup 6 0x43474e80990c2e3cfc2f1820123360a0c06690ff106a10e48b784c71e860d7c77a461780b2222414889fe887f033c0d884711e66416477a85e3000a3a642928d991e7a10fc7a184c5141a199430b443f8bc6456433c843e9b333ccc82c8ef50bc6187430bcf33087e36647a1443f9e6606e4891807f1e82130421f8ed2819f032c02c80050362019422085cb087620d483590ff10e6185c23885e3019e022c08682010506033404c8e970d321cbc11585f8819f06c42f1800500b2032c22085cb087641ac439803d00ca023406782070d3217e26ccc4c51349185e02c80050882185c6cc8f1890830b94190428f8bca0802068c25d0b41033e7e7872f0e5203f434c8f231e3e0a3c8258eed0ebe121478e88410b8e0a4483c400981a200240674ef7869e05a2759c69f0c19185e02c80050372110478c8f330e4a1cac2e586991e723cdc79d843b0bca448c77688350c2e3cd43db8eb29d7b14a42374eb3852219726ccc22b1b323cca46dc565032d0c2631080a18142097a147cfcf213e3c7a0d8c0cb11b6411c46d828f000a3af40818e8d10fa3ac475980cb0bb20c2422084c7087a20ec3d18ef71d6a298c15c81b1065a0e542108ec49def084404a4ebd91b63acc00280cb051e110475e90569d7f2bfc27a8aee9d7b1a6434b86911d763af48428ebe91b7032c22d80cb0882001446d8f1101fa0164777c5cb0d323a7e7ff843a91b701640658441000a205c41d87a30bb20a2c0d8832d01fa20d487f80cd0132236c068828f1dde053419d89a51522043423886810e2a3a7a777ceef072a108477b48db91b60342848c5690349236e0c288db036142162ed85b10d36183283cc8810cc141de20383bea0c715a40d14feb80c602327a5c5410ea917c62d385f08b07016c0a8428f8196116c065820708820a3c75d82871e210a3e0658207088200142c18f4b051e3acc4368ec3208e1ca47608feb1d890a3e00280cb0b06022c103844101fa11641479059898e2692814c441050d3fae77684709e97081c220902900aa366634c8f4a8b07091c0658441000a3fac6cc8eb11d66160c823c4591d71160e39187291d863b0476283531dda160c75f4d99800a032c7f5808b040e110482380fd1b321164147904b89ea26927f5c20708823fac814ceb320231a6478785f89fd71a6402c8f4b8b96412a798c43b0d1a46aa787c8731b1f41ac40b443f893e268a065c0cb087e363c7588ad5098e3faa749c5f50bf2169c3978ec1223e3ae26c7ce9300ca363c11d89fa9b1f3a4c03289fb019610fc74980051b1e081c11b8ad5099e131c23885e301fa3cc47874f2b8266048a787cf391e663c6434c8ad9202219bc39587110d623cda779c5a70e5617da776c6b1218d363e03289fb1dea172c02c843b106a20fc10382371de603f434c8d8f09093a4e7498f4b1d66032c758843f1dda2b5426784711e563b0a776c207048640a2749c43f01963a4c7878eec9e57176c80d85910c2619bc3884f0f95aa131c82c8f0e9d27032c21f8f4b20c6025c0798f2b102e20d487f8059012e03cc14580cd013204347495063840e090c777828715aa131c1479059a2ce3c527a5cf4b1d6610fc75d9059000941768e7917ca0b31a6410a85cd20b2205c081906b1d1a21cc2fa85a508ce3af282cc69920af205c7ffcfff106940a68228eb49e9710fc06580052052411c04b80f300aa2b542638f2b1e223d2c7874f2b95aa01542ec88171e5620ec0a687a3051606c2814c43f0196001407e9047040e2b5402a84c7051e40a47888f4b8b961a6421d8511106a15a47a5502992ee053479550138aca10140cb4f258516079a21fcf31087d3c5e81280109b2317641458d908bf717ec0664f0d8ce611c274dc2e5064527ce1458f24887f00144f9843f08863ae24f9c03d00ca024c11d8f16887f00140658f0d1e2e404c2da824300aa025c079810d1d36026480d84431e1e3ce42ec828b099e03344f9843ea03717743084f0d800a032c809901b00aa40a407e8f0d021a3a6c04c84431e1e0a2c8b680949e1b03f4809901b08863c3c199828b133a47244cc4eef80b23bbc7868eeca0a71cbc2fc4ef39de63bbc77a85cb0e5e1a64825c43b227a17e2823ceed00ae3bd410a8f28a08b0ccc4bb50398d3e182a048c23b00ca0242768c5dd213d1e767688f1b042a3c2a2fdd0ff0f3917e62fd85810bf11e6e04c879aa06b16ec234502b897e3eaa7e7cfcf1e421c8c78d48a18e4a228274dc4431d3540a680d844304223c3a80fc567032d406e2218f18a027110c7794feb9d72459c7624fbd907e1a642414f2b80b2205c41a90ff05160342065c0630196005c0b38d8d8aca11ba065c0630126018c6c680cb000a081c11d82431e163ad42ec828b00ae03f40f387f721fe033404c808f021a3a5a6c6c0cb00c60014047809301e6081c7958d8d046e3ad478d86990b960164808843b106a20fc24285691e5a144478c4d8d840e36646c685690a220a3a6c6cd991e5a36348098eba9b1b0c246c68f2920223c42796c4f515a93cae0318093040e023c08680f3019600147968f2b088a0c2478884cd1d3936667de8ebb1d661a646cc88169f7b3634242884120d63ef440b8f109f7b0c2489a4d9580ae0a2c2e681e69b1b1a6478885d91b2a36344bb4f4b907e1212796c237088a3c6a795c4451d75)) (q (ReplayFast.packedGroup 6 0xccc02d87f520323c747a3824117893c760888f8b1d863d7410880af223e206c7c98ee905fa3c72451cec31eba084402f88a31d9a3c943fa90191e453cce22e803b04820da2791c1111f163b0c7ae8211015e447c40d89031f263ba412082fd1e8e3c7601a81c8914704447c580af08ba3b0c7ae82110216017c031808f005200ec01b8f471d5a098c0e387e9105a41ac43c832d1196228a02dc05b066645f24ffc0af0b4e3bba088cf1d015e447c7c985a708b23b0c7ae805f0b9a08442fb8873105a04444ff4ec3815e116478882331e8e3b0c05782fb1ddf447c7c94ec39dde3e2c78882331e8e16a47918ec31dd13c8e78882331e8e3bbc7c5822b0b521fcc80c88751ef61a642e585f29e3f17040ef4f1180ca27ea777ceef00ca02bc7138e2308ba08ec77a85df21f23d1c8858ee9043a3e4c17f8bb69ddf02bc88f82f306da3e4c7778f47064e16bc761c0651e8e0874788823b1f163b0c78ec4451ef53b0e2e590eb10ea21cc80c906b1d853c4675a90f89ddf019401d823301263ad622c80ae8c2f00ec04945f187ba3f4a088cd95173502be2f88f4702223e1430b8f8b08923bbc057820704663ad47ae4eef821a0442057ceef0be23d1c01d8f1103be0f740574f118be2170c7a340af9dde3f4c7c286171f16112405785f11e8e00ec0888f191eba3c445cd4f1980ca024a788c21505162e9a30bcf850c2e110c7bd461782222e6c2f88f47048216dc057811101e6043430b4ef5848200ec0328e9c8c2f3ab404c86171f22176c3084eef8be23d1c01d811101e63e140858ecd1ef601642218eef1f160904769c5b703b93ad61438b9b82163b32057c111011611042f88f47007603cc7138e230b86116c0ef81dd1f163dec1ee86990b963ad47668059087620e443d810d17363ab4115821501323dac7ae8617015e3e4275ac10b02212e6e2f88f471f0a21bc2fc8f930e5e41047b54a55a03221d42fa45f197363c142f881bf02223e140868ead04f6098c75a808b14a93ad67568263037e09ec75a4eb7891a46d25cdc111021a06fc7c28ead04f6098c75a8ead04c606fc13d814302223e1422d808b09ce3e2c263822117353ad67bd844314ed04f60868eac822300f47c281111d6e04f475a8f8a9d8b017c760c5d921e53ad603191d8827b3d1c75a85cb089216a401e8ec11ed61cbc2fb887510e6406483587f31dd2045c76182f305f604f425f8f929d870724000843a9d8316a422485cb1d6a3fac11b8f5d1ef63aee34c8eb99e1e17d275bc1111f0a00ec75b8f8b1d723dac11e8fea9d7300ec7f58eb904663d7275cc72f08923ad48088f7a9d6f00ec08882411fd53ad610385f11e8e20c601d8fea8be30884104821d1f163d743cc8f6a822304447c284e71ef63c1476680fd20b104462f88ead006e018404685f11d5a3c147c2820702223d1c75b844110623d7411b823b1ed63e2c39785a900ba131c2e5843d227a43aa418c44103c604447a382070bb220c46c7824310e63e2c2d48eb49d6f17c475680611d5f00dc0474e93898e110c21e41518bb640e2088c09f00c208f411982411ed63d747c5805b02a20ccc3fc90f12046044426381528be33a4c76685f1139d366601d808e939f01848ea45f19f0a3c147498ecd1b323abc220805d098e139c4e7845b1f16172c84a8061045608541108f6b1eba3d1c06790411f223e4c34787290be136666cc8eaf82063dea6ccc20708823c146cc8f5d1d5e3dac11e82431e8e3e2c01982630b521734432901910ea3ad62fa8eb18d323dea757c36d06660d9c4ce4d99814e08cc6cc4e9d8bbe16dc74bd19b0402077c10181dc9d2703d47828f8509ce4162746c5c303bd36667a3827b04c6265a69fc2b1132d34f62e181dc8f4309bc26387a1106d076e01d81da93ff47540a880631e0921de2ae8472906313b40a184e7098e3d747b5836706662ada3e7c03b01191ae6030808e8c3f041c04643978bb2017c146817886631914352431b8a3a11b2189c5cb088a3a7a0d8c2a101ef178c80740d3822e034c86d40cf85423ada065c4970d72048a03fc0f701e6033c0d88065000a01fc046803702063a3203fc0cf0362032c2208005040e08ec11b8ebb1d6a172c34c8e9310e641ac30f8eb904de3ac403f847084df0174881407f9d6a3ae439784411f763ad40dc807f06be456475783311d820c9c24f82fd084a2a8a07bc0cf0362032c220800501ee3ac402e826f0c3e3ae426387cf06363b0c889883721e211c469f8d3d00ca178c057919b065a44bc757831308360e5a3e7c0cf01ee3ac430f8eb9098e001406581b104de11c45318eb500ca178c100829b04563aec4188aef23721f3a418c69f1d891f3e16382d11d8a29ec563841f04ed187e22c80ca84df3ac402e8441040e08ec11b8ebb1d6a172c34c913f1d2503de065845b019e06c407b87cf1d86032c22c8eb9098a01942388ebb0bc6466c1a78eb50456298a07bc0cf0362032c2208005040e08ec11b8ebb1d6a172c34c8e931f7a21da067c0cf08b6032a067c1b100ca032c220800500b2033c11b831b237209bc7a18e9d0baa03dc04c843b106a43fc0668283106211c2137c00501fa032c002805908823bba067c0cb08b2033a050c26f0c3e0282406c3fb084510fe2b6880d10c1033e00280fd00b206c403280cb0882033c799843f0116) (q (ReplayFast.packedGroup 6 0x2154209809101f23a1242ac7b1105a2152433c13f1eba01d4023845105c63e1425b8ecd0b8640a421a445180ea04fc7ae80911d0a083410b821b1e8e3dac04d8f8a85c701d476680911d0a219c7c58f7b01f60b8c228486781223a14766845501f2114622888808d5b3e4c18f84bf0275114609f8f5d01223a1476687b1105a114442a8f8a88a31ec48358075027e3d747bd82e3102d104e209807885b701040ee407580ea3ba214fc5c308a101d6766813f1eba024474280f9042600b402680750f6220b42ec8f24827f02447428ecd009a000c07c86ad11063e2c09f8f6b05b608e474e8f93053e3ba43f88f470b6e41d23f8c21f0b5e0bfc4f9429f91063e2c09f8f6b01223a143f88f47043e0a7a3f8c04501350a7e4418f8b027e3dac11c82db0d5a02447428ecd01f2013414f87f1221a01e42208612853f000c35688831f1604fc7b58e9d1f2616bc16d81c71e3a3ab401f88831f1604fc7b582390d5a000c7138e2314ce0ad41658a5714ba0a7c14d841b10ce0efa09fc8831f161ab476680030bc63ac47a3813f1d3e3c1209fc8831f16024474282291d623d1c0178ecd009a03e44ff87b32032002c7c986ad0006178c71082f305f23ba408b813f1d5a09ec131810f132d3ac64418f8b0d5a000c2db823520e93a7e0488e85045216d407c804d005e388417c89ff05f63ba43d88f93103612fc023906b1f0a10d422091689d3b16cc11c90749c4b1ad4178413f807e12fc09f4e2181223a14114802f01f2013403a87b32032002c7c987b120d607242c08fad01223a140268d91888210ea5cdc2010406466a441c88301223a1411686ad1d62299a52ac06b069e466a4f9c1c90fe2443403a49d3808a170418f81de91070244742844d0b963b3402680f9225a081c440c09100fa3a12437c5a91e391ab676680030d5a3e2c34f8f948f870244742844705b601e43d887b520d620fc21c84850986131c2b48f8508ae1442356c0911d0a03e411680911d0a013422685cb21611a36413841480ef172c226802f0b5201da330c25f077d197e310825e8b8f046c24c45878b36163c37145858b52171c3478a551e391146024843480ef3c9c03c400380063e2c0488e8500ee104e2298f7a865f12fc7c2886f1f2501de0488e8500a63e440018f8b0b8e3dec34681051d3d00362e38f30800702447428003020a3dea001c4cd1f2201dc00183971eb9000e7c885d101223a1400180771c4e388c034800d1e8e00bc845400d8092003217ac04720550b8e0488e8508a2206c7c2400d846a3a72001cf911d9a000c835800c8007000c7b582db01223a1407c804d00ee1ab216dc0911d0a00a4017802d1e8e3ba404dc23f0b6e002618b81de8007024474280f900ee3e440048003005a3ba440d8f8501361ec403e84511ef5026e0488e8501f20a440268882801b1334444400b85f6274a004cf911c4a388403b829101223a1407c89f3009a27fc3d987b111021ed440287c300120334006800b01360b6c3488f7a85b7406416c82db0b0e0f1420985530eca22d445c87ff073e1f9c13582f503160724197858505c5161e32f85870cc127ce0488e8501f23e44148804d00ee00ac04c89f313ff024403a8e8493a716bc0e447bd8ba200ac080908a827b0b941b240779f220244742813d13a63e2c4ff80771d5a01043de49ff8882081c0488e850426087c7ae8f470bbe16dc308407793a63e2c01480911d0a084c11480ff1eba3dac3cc8f05009e01dc3da883f1ef6024474280ff09071a4424149f391061ec24e9c091045a3a12451c5d100a600ac08080af087504f60488e85027a1ef610f8f46899b02447428287888e3dea09ec0911d0a0a1c7b5813d04263d72143c09104523a1209ecf911ef6081c0488e851c4e388c082822d1f1616dc74e81df009601a418b8ecd1dd2111c0168889015f421c03b4091815e04f42668091040e11747c582151eba01948dc413d8122081c266810d012d02462668037015e02447b5813d0b9617647c58f5d08ba090c78c413d899a02bc0488f6b027a3e2c08690ee827b27fc143806500c23d747668d95105a21cc09e4287899a00dc0488f6b1d6a024c0478237020e3d747bd8ecd088a0a1a266c4cd040e02447b582371eba090c7c585cd047a3d1c756803304c6219480c887513fe04f2266cf7b1d5a02bc3de84cd007a116404944cd8206012c03280611eba133476647bd9d5a040c05780911ed600f422c8093009601940308f5d1d9a082410a80991e8e3e2c6c885b70c260cb430883950bb6108435347978f2e1ef4058414f8216025a09ecf7b02231a6422285f4812302bc088845d027a228c0488f05007a41a2048c1431ef602447568103027a04441b6824104763d1c13d8f5d06ce098c19989d2812304f4057811108ba0db401b80911eba228c12090691e0a0d9c199911f10363e4c0a78ee8827b04f4451cec302220db405791bd12063d741b38f050666296a09ec11104763d745cd80f31d86228c02b89f3013204f2761c1111c4e388c10e82111e8e3bd47ae41119f1602bc088872b1ddd228e45185cb1f15228e8de85d91eb904467618f5d0bb204444514f1d8066098c0e34111815e04447a385af1ddd04460888f8b1d863d74108836d015e09047998f0506ce0ccc5e248a382223e2c7618f5d04220db44518f0506ce) (ReplayFast.packedGroup 6 0x193a058c7c1016146fe017802b1a294226029908906b9457e2ed860a8b0b16148af91bd888a33ba8afc44d0b0b1614116918722be347c34c91bca2bf1614015918722bd46f60ba81772046345403bc05300ed0e1e02f8386a3770884437458599aa45841dc8175074e05dc811827719c6098c110858519fe46ec34e8d0aa37705d40bb8cef0d3230544a68429004d46de02386e6a367014c21e51b182ea011409c51ad8d3233ba8d5c61d214546a62e487230bed467e0ea8276a32f014c03dc22300f511960ba817708c9465629485db08d901d62628074a317115c308515f845a457a8c4c09901ea02c26f0c44708963782401d0191005461e08280ff1a3d46062a69128a2f7177c10051778a5211b28bac17502ee06dc013517187d610528b6d16d0412087c673516d9b0a084c6715169a2d2088410a8d84a2d3365c1048dbaa2c3148c234515f8b96422a42ec54507be21728abc6310c7a16828aac0ef1e19454e40a8828a29f06ec0dc82a2a29b05640af8026a297139c275848d0a25451e12d82a88c7718ec31785a0a28b1b4436b85a0a287152c433903d0ad944fe2cb858d0dc544e629a910e90cf0fcc433512d8a6a443c7f9856ca25714d48878ff30add44a60c691278fc215b2892c8b11f3e0fe485a818d0ca2446e0618474a22f12342ae850722233fec27186e9028643b2887c3d101560602885c1ed054d0aae34082a785560eb4153510781c219cc154510583da0d9a881c77f21e719c48795101a20231841bb8c4ea2030df41b78c7ca1ff07b487ac07105491cc62f48730a1e7102c3ba50e98d8a1b1c64e50ab8a8242aa0ffc5e503fd435e299882ea187125409150c187b63fd285dc06903f942e632a90b587f2154c3b350b18b7a0772774c1251dd142ae3c48ff4a143165c8a3509b8e761bcc17090c30ec9425635b8498913b22743e9501581864052849c5630fa9421e7ec8e20a0f319543b148678a96219a74ec6c91d39417633980e108e54166312875ca0af035c052504783f2437281cc7050e1640ae31f86330b413cce2a78f32a0530fb43b25011915e27fa7ffc3cf0d921d2a256c55107f21bc425689fe9d870f847614f9181723e427ddc25501c21a047dd4fcf84aa3eee20582a89f2b072c1904f938caa1d9a7c8c0b3004d3e2e0e582449f0b0b941924f7b8b7610d27b5c1f306c13d762a988809e8f43043b24f4383c60cf274ec3cf1d3a1d2a7a0c8150fc93b0e2a08ec29e7f07fc33d84709e77178c0ff4f3991621d9a79bc49102453cd60fc80d90545212e3ef884a9d871e147614f338de21d92798c2770b7a077a793c3d50a7618943a64f2383963bd4782c75104f13bd60e583229ddf12342714ee98d7e0c92766c069004d316e36186c518b53b0e3218ff49d6b191405e827c9d6703848624eb189ea15c2756c3f90eca3a7e7ce818c9d3b3f9c1824e85916a3e8c4174e4d876609e2713c3ad04f1388629b86c30e9527fe36187d293e73f643a5489b87fa0aa2254c4a90a5d220e37d876491030fcc433c6f30ec9160617087cc830704bc0c144ad9fb21d92209c0dd05510cbe25c86e0827f050c3748364813707b4151409180a6017c02e8e4c80eb014422585d900f6421c21e40298b660b8a001c867065e01d400180911d0a389c711846b013600a4017802d1e8e3ba42db84ad0869026e04d80911d0a3dec2238413027e220204dc86701223a147bd844708260cbc04d813f0f661ec480c906b102e10ec7ae8581046a08e47a38f6b1e3a00bc00581c91d5a3e4c17c8ee9007e40aa433c413065e026c09f807501223a1422084571f0a219c3d987b1203241ac40b843b08723d742c084c7037201a411a82391e0a3d1c7b58f1d005e072475682f9013e010c7d38ee89103041403c48679ef6110409f80911d0a2156082807c8f87019c08b90228d5b17640f344cd9e3a03fc3f544138122014c742432f81223a140298f8b0b960244742844d099a00b4774843b08263d1c0488e851f1611342e5883910f61ab418b813b027e12dc19746ad88263d1c7c5813f1ed63bcc35644cd81223a147c5844d0b9644b426641b180d206c2266c13f012201ec742441381223a147c5844d0b96014c017841288a317342d486990be9026e0018075019e3d742ec84cd01223a1404d8f47005e0144209c13f22c10b8e2ed8eb2850f15643b9409b81223a1414380911d0a026c774802d000601d40678f5d00a204fc8af409b88a23e2c00182e300ea033c7ae80450136104c08b85d901223a14028813f00ea063c403900d09860cb482e445188a21f0c7748045062e3a323e1c00300ea033c7ae80911d0a014409f914e88a3000c03a80cf1eba02447428051027e3dac20987c305c604fc03a80911d0a274c08b8f930e56169c44f802b1d5a027c81142e380ea019c0488e8505c63e2c22684130006033c7ae845101223a14226813f00a20c5c3e1d14f1dd111460098e8c8827000c03a80cf1eba3c1409f90451ed50b8e0018075019e3d742ec80671e0a024474280510bb616dc1718f6b0c2211047bd810511350b8e2db807500ce3c1400180cf1eba02447428051027e41d43428f7b020a1f0a09fc0750006081c067813f1eb9033e03480ce827f02441098e8480eb01d409f8f5d01223a14766804d008e11441718f8510363e2c4338f47005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f16233804c8f7b02bc75e8069099a1ef43e28d271b7620d601591328f8b03343de80af009613342e5908b087600ac41a8fbd1a3d1efe30e876b0d3a1a0a3dec44d088e3792117cffd0e99033602682071b4e08bc3df8219015e1ef403480cc8f7f08b410f8d96819b08bc29480cd08e908be6d38cfb040e079c67b82190442338a066c61d1b4e081c1da852d0f7a086c116821f1a92365c02980f90b7a08640578d27002600ac04c90a303be077418c82610d7a468c14180cd0f8a1efc8c4421b845a470210cc0411a55085e10b8cf719ce08646754217842e373c10d8dae842f08bc10b8dba9a5716f413981dc9a2b041c0574cfb99f6343e0098037015d11460ba817708a133ee4448207011a043405748898a521a1a11ac17304691a1e030846e809b01346f440fb89c64452026c04d1a1e34ac68a83b9074e09e40868d44809b357c6a68cfb009a03ec68a8d9d005e087c22380790d0e1ecc3d88dd3203241ac0058e1d2116222421c85d51c32130c7118eed1c511a1e68a8d9d005e087c6af8d4d01f6013403c87b120d63ca48458889087236fc2ea8e190986388c71483510d0d36ce13c8d448fd71fac0e34d5f9a2a343c69583b9074e09e40848d4582ee010c0604d1582ea05dc811852908de018467d8d451b7e3454082821322e5345668a91c70882343c6958041074e0ed422284431c0e37ec12085b71da6206c8b181df017a43bc1924d458a52471c68cc06908dd34562238cfa9a1f029c8b04cd98aa6063266ac04522e930de2d2821b0be9283629d83d50e99215e0a686fb1af9200e7d08414834f05cc0d347cb82e606823dec213045a36ea16cd1bb10060b622c2c4470f79079e8b0858503ce33fc3488cee83cf079c3e5820721091f2e30e81e70bb6161434285b1015e343c66c806719be01a4673801f07720e9c2918857210a08fc13b864f0c1611044368d070f96050242bc06719be01a46738ceb066636844bb47cb8ed603b4341458583ce02bc6878cd900d2339c0338cdf19aa004c29483af076a14b46d3885704c61614671823f19d60d841998a0d0d361f2c67984e3098e3212506cce707720ebc67f82a5051a471461b485783ce02bc6878cd900ce337c0348ce7099a012c294852d100a33fc34d87cb19e6138c26380db14191f2e0f38d6d08821f2a402c28d10ae3b023e5c1e7015e343c66c806719be01a4673886d072e341c67f85dd0d3621620f3c0af1a1e33640348ce70bb2019c66f8cd5099a007c67b821503ce0a3467f8cef088a21b468385e122c218748918d030b4e3aea0f3ccd900d2339c67b82150bb2019c025801f03ce1fdc416880510e6345467d8d19049a1f2c06c8d45237a33bc10a85d902220e5c2d38cff1a0618742f091229a8b337c6738529075e0ed42968d0706d613ac267833b18651f2e66c8d1900d2339c10a804b0bb2079c3fb88051a2a33ec3fa90192376338c2de801302e61f2c13091af03c11f2e66c806919ce085402585d903ce1fdc40287ca9a3301a46738215009617640f387f7100a345467d80130b0a1f2e8d682d882631f2c0984d1584ce1a5416c4d0f81863af22c2c2610b0923260b981a28b0b098c8588ce2899b13342c2918719a90d36225834c8b0b133408180ff19dd13360578061099a343c0818d44899b03d407e8d1e88a3164c013423588420682057c0af08a206e40ba817704691146294846f074e0ee48e38277099a02bc8b0845122ee34548b4810302ea05dc01e80271a3223246af82630b0a022c45f4d5f820605dc0b98d970d32042c0788673119d23260ba81770216232268cc3a7076a110422284431ef6365c6fb84b5096e098c7068d5f06520bfc4a04d15a2c202bc2d891950d36116c30544518a52346468a84511a4e116c6b6846c88a308242228f0f08a121be33982a4899b36cc68f852902ee05cc02f85d9099a03cc07a8d4501e211b433f86730506471c002820903ce1fd43fd9019107221bc78e88171bca168c220860a899b13340578e5b8a52251e085846e8b0b05d40bb892b004d13360ba81772046347c05783b902ea0e9c0bb8277000a098c45f8235807a009a057c0af19de014c4a391871a3e16148d2852908da11bc72d91331b66033c11a8207099a001272dc585234a45846d0c4411ad9251e0ba8177204646fa057c17502ee02bc4a3902319c508d611a80ce99bb03840874947815e45842c291a50b6205d44a38cdd22ee1a6c2ed8047226e182a4a3c52908da0e9c1dc81bf04ee335413191610b0a46942d8817502ee187434d85db0c9e182c2128457085233cc0138947093e342c3a88d029adb16c46b640af888e02ba6b6c69b22bd02be8c38585234a05d40bb80af1ada087c6d04d6d82ea05dc6b68da1a04634526b6c05322c216c401780790f621ed4835883f090634bc34d91c9102e3462057c0af230e087c0158053099902be01591870b0a46948b091c700a6368411480af1ad93686029802b230e16c43de80791b421ec434d906b239d369e1038529210a11b26c4c5df0c1935b66c48053239a08e43cc8e5b1ada444c6d351cfa392473640b8d84a393176c0ba81770372009c214860aa38f05d40bb9022a34b349c67b8de5230e05d40bb91a52046365a8d2c053088e00ac10f84cda34a1332756c5531d5947163508d0aa38308a46e75007a00e) (ReplayFast.packedGroup 6 0x3dae0ae8f6aa3d710448f55253a29a374a8f5d25323d549762a78f2ca4b703cc0d4525984aa402a92bc4091f713ef631f8fbca4a703cc92982550352402e204900aa4ab3f1c1d98320a4a70af4549525180c2236a927c01303f9493629284e2a49703cc0d55249880609541ee81cb071607b413c8fe50d36091a923cfb70fa6475e09291d6a14f429c36548718ace1034438524585ce045c190524387921d2a920c70d0eed47d68fa8af8a01719cc80550598a46416402550798de641e214ac2950ec548fe3188622a47b1f5c6fb523b839609ea91cc67d207548de322827aa46b19d4311523383a20c82918c1bf064547b6205867d054a17948ba487190e247b48ba52118cde4842917c56308e548b632087fca41f1914907522b8ac619bc2365229a2be22ea913c0c308e136fe1d583b31b7d489670c92239f3a062a09fce19027e062a910c1bd23bd487e3388502a02b42d480a8cd8a43b029c68a521b8a3a11a2801c681200548663a18259077d485e3289215818621da8dfc553237d37a66f4915ea4270ba419052118ac61dd28f7c0eb23dd483e053902e873b14ec3a64295873a0a5419e520d87ea0632884c0ed2211482e0ba82e71f71482629d83d5240605fa8f2c0e923c9481e3868364a40b03141fa91369e7f42ec79f52039fbe1f4a5e0d20317822fb2901c38106ea322a900c06b040147fe36e8324a3fb158c23651fb95f20ddc55c4bc186ee2f028fcc3b3054947de35f8734a3eb0e0453251f38c3a09e28f8c3dd07660c2c13b51ef81ca009a438d15910e201a444451ed836221c40358196a3d70b5457b51e987660e941dc80d0a3cf0ecc1d28322a3cb038c01351e385d21af28f0c323064a01140ee50038816400a8efc2e7004d47761ee8fb91faa0ba42d04d1187a614ec6889026a3b73e7c0c651d78d7e0ca28b4c70b22d1474e12d8026a3a307bc07482a6a39f0a948e282a89a8b148c6a28468a39b102c39f870b0e0a03467ea80d1077d47261848468986b0fa461a51c580d2466a61ac3e71869470617483bea37f03140c651bd8b22163438b427f84fe0ca28ddc3bf1faa09642d0518787ba461a8d7c1d704f546b6010816aa34b1adc2d051978ac61dba8cac06503f9462e051825ea30f09e48bbc307077d45d62b3840d0eed45ce33e85a0a2d31c142d0516187ce3f2a8afc7ad082944de2a8818ca22b0fac0c65113880a0efa877c1cb1a720c82858c14d215715440c55089814e11a2824c1d3049d409e29d910ea03f072c12a8f98a027211429d8fdf221d09fe1d9827e9fff199433585a09ffb072c1274fbd87ba075c336c25504f1199e333866d0b411fc601a87f0801f1cec007405b8bb2016a026c445009930de2e68c369f43112c8cb4f9388964222006c445001904462e581109e5b0fdc7c941e78b4e079a042c5af01093ca62da918a9deb0f7477a48a3888e228a749c05d1d2501de1138076900f019c4034f2589fa3cb202bc0571e49202e0da880a8f3f06d43cf4e198aa63862441c3f311053ba62ab84729da7155c6d34d1f87aa347a766c53f08d11efe2f087be8d5b017c3564ebb8a6e3ffa72dc06321b5365610a8d949c9b01748894dd38aca374a139c5bd04e534f60248d3c9c530f6c855485180922142711c3f91f3e22c42a98e1903161ba40a184e49c3b154c4528f9f1162063414890b49c330fe43b24e0d87aa14ec3ec8fa302fe3ba43e94e0783da4372441c54f110537ee2ac84070ee537de29c910e9bd3154c7cf88b103160cdc3b24dd3881203bc0cb4dcf8a9615b26ddcdbb0b421d041748fb89b7f0b9c69a4dbb83e219b47f24db78f021f52692c5490a6a15b2691cd251a4614ba6d7c1612025369e29f857e9b4341240c54131813200c40984d9d8a9a1cec2b7800f10be19447cf90c5018606326cbc5471ae319342344d6d8ada357e81e87648137100c04d4d4d8ace10343b94d498cde140a69cc3b30746072c13c4d35854a0aa404f8ecc9a5f0f7472683229a4f0f247104d1f8a76060268ac1811a231f7c457874c9a1f01a48644cff8c9a1ff2673c5690351227e3d7818c912f102c33887709113103480f4273808209cc0f043438b7246aa1a0c34307360d023e2c02f0b52227a3dec0650476225a274c5431d6d120e031902680b709bc274805a887305d40bb8ce283cf172438e85f6810b0bfc0e4404d80be0032025cebd087202140f3848319e6019c66f806919ce176402580cd009a33bc22183971d2621b467f883b1a0e1e8c2f086ad05061efc68541e7890610e40428cf303ce03340b987bd21960a0c67787c519ce110c0bc47c58f7a35248bb47bd8872021408481e6810b396c04247b580c23452042c04d010a119c05740858f6a03340268085132a119c26647b59a1e2224047448389061ed42948687238602ba3dac459090505e602f8178890710e43e281e68873013429487bd0872368423644398f7a03340268053087200ac01687c5015e13346888d1f1036348c03e87b10f6a41ac41f916f1a6a17742418d2f1a4e34e221cc7c5087135260bb8173054201a40784439815e1ef46a48ebd00ce01a402980cd099a01e43d8906b00a644cc21c8d71098e115c6db4d498f7a01346b691769a5704242374d278a521efc076846e82f317640bc4cfb933604bc4c84ce3836e010401347bd8f7a)) (q (ReplayFast.packedGroup 6 0x301c8aa92a6861b0f5c95b83fd032203cc053830d25564b849098b590d7e30a4873868105512d6659682cd16b10c36079819107ae4adc1fe8423061a30a487380c12336453c0bb825b228e331c833878ca3830b3457b50678d3e199c0e9842720cd331e3a091c0985300fc0208326861b029c1eb92b7032203cc35f8c29165a0b345ac9213198e0c32909c3b304b6030401f9232861b0f5c1fe8423061a093c12286a10bfe181434f81b90552188c873803f24261682186c3fd07ae06dc18685c103a2439c06082a902ee4b4c3334cc787fa00dc87380c10ce6451a5acccc724062d62596cc27253a2cb2614c19118522e7496ed2dd17dd30a61628a7c980f30a4612928b180d4b869708b9d059a2faa970c2c505a6308a810d0210551466e87380c10036096c8a390218546178c8cd465f8a864082051c0a30cbd4b7e3ec910ea5bb480c59252db8d62185436e5207881a058490352d9892a14ba96bc1b7037a0c8a16dd2d105b60c8296acfa31c4104fe2a983f9027d4b4e3a083be827f3e7c458813ea5a30c842e08324a59f10141b1512188e619948904f6b880a3daa889c2e52225478619185bd23c14b36123824f00ca403a965c42307fe068a964c5470c821d72963c8b11c314b16312902ea587019c0b24813826647ba14ac3ef1162204c14a87cca583018404652bf88d24af602190e6a577432c00990e6a5733ecc3e952b783224ad654982b314f94ace2b08161032d4ac60c88a7ca55f100490852ad8f5622e2901d203204d4aae2008781084507ae3ef81ea97230fd41fb8b90a54b100495252a796e202ac588512188e619ac890523f8cc648fa952c78124214a46052914ca4cf176c948525f9f921052928c6f523eb12246d0c5511b4147ae24a84ea9c4f018403282a2832306449254c4987660c3413c4217a3ea2b220c8c19107ba085c0e58c4904aa193413c4c4983220f7410b838f0396295457b82c1152529563c386431c4e108a10bc21714aa31228c3c73d07ba461c13c852306321d7252ac0f303460ff41c4925f23d6178c52a4c499892299283cc3ef20f131269338c489fd73fac928808ca4cf06441ee8b8b8f0e48b210bc1910e7a03cc95288c9040629940c883dd254a0ff4211877d0f0e095439e8217037a0ba45c5926f24ce0a842f1919b00d64a9c0cb91ab0a3a4aac13c526787ba0ff439e920b04aa499c86252ab85d20f740eb830d23561d725c5c255054603bc5c55267a3ca0754664c0bf04ed2e2e5c58f9d05a6332223ac3dd03aa499a10bd20b04aa0f741df804b099a189413c80bf036e075c955821708ea36ea10bcfe520ea085a955d2ab00ca11948cd52ab82ee09541518061004d4a96532819107ba49bc1ff92a4a553178c34152a588461e1c62452a38ac61dd43b9867522d111d62ef8474a51b006c0fe52698aa60fe41728363253e489637481432449312615c82d31891488e114822d04263d3a8f6c6512169473e3788eaca38b0f547db4191832249a2802c5df049d06460c883ff24dd3ef632286a6991740ac31185a097370fe42a99223216906460c892688c673a0c1108e5e832349bc0c8928d0c660e3c1c48a550bc6497a52ac17304aa29548e291cf032e4a9c5cd85270c3a461a319c63324dd320e64586f1190536ee10d8cf7045633aa5c5c2d317152e6e6dd90a28c670f740c88423251a06e412a81731736072c13c8633200a1e325cdc3dd0322108c9468fbd02e6095439f91ed04062e6c8e2806b11114a3694692a5071206447f2868125454a961ee819108464a947f252a787ba075c3258278a54b1a04339878ca5474a8c57e4f9d87f23e72951cab92546292a944c06125114a8e1f88f9ca54339a410a8e82a53f0b941b0528d832247ae12a9264832347ac0c88ac8a48f0f54923419183220e3c9464d1587aa14ec68a529da406347a0f5c8af03d54a6601b808c832347ac0c88ac89a7347bc46d419195f6064469c8a2e83230644937527f99da08ac67c526f81e6068a936c51d08e511d623a860ca43b1a7c238447587ba49fa0c8d21d24da0b94937921d00d6063c0c882010bc611d292ac6dd0645487657d80f3251a068c69c9255166934e60e583dd07aa34e477a83210d7e04943e98fdf1f6d34e629d83d5076634e47e386252439495694681cb048a495412383dd084605cc94b92991dea0c8490c85b3253a007400f806102722224369878d0bfe168294ec0f3011e182494dc2c115ed4a660de83b305ce34e47e386a10f1a2224030809f004d4a5e0c79295832211ba949d0750c1a4a462ee8776a51f417c865827ca51b2a4c15c8a64a5171bcc756528987ba45ac8dc808d03aa0c84943c3b304ed49560e583dd007200dc92a528591621d8a941c55d08d94a062b08714a4ff075c2d98322a4fb17940348200a4f7018493b808ca4f31774389501187aa3edc3ef9010a4ef005407852758aa20fe4441814d244549ce1fa91bea4e30fdc799526f86ca1794100806911b549b60fe90bb00d6236a935c5e121421c4a934d1eb1591499e01b8276a4cb03bc151526380ce417a7cec25505463f9406186511f3a3362697c1d71a5d47760318061032d402e032919a9f7b0954805878c9b771d048ee46339f7a18cc6dd5261849e091c864c065219103de03280f6a4bf03bc86251bf8caa46fc7cecf9d2169) (q (ReplayFast.packedGroup 6 0x3e7c4589014852b0ed440c4231945e06448e0829504620f640b983fd04aa1cf41df8fd51fc20c3c35a86e307b23f84958423187b209540c8823118e6259497588b12682261c6298277110607346368dd301de4a424c3c0b7017e25949a08c531106494c636423187b23f8412a8231060a029c13b81b725624bd41e693171f6e32da182cd1f15f508c68aa8230860319443b042318fb620441e683d904aa1e3498e930f15720b84118931706020c1465b86c7199508c61ec83fd0f1a108c3ef88af1fc208c4312839d130e4ac2118c3d907fa0954336823124c94ac62a181730aca03bc8628bf10e824ac29a0c25501de026a99fc3c326511da62a78768852b0a54937533d8fb24bd299dd2f51fbe3aea99cc6450d554cde1ea88b51176457e7a0915ea66b06dc0dc8246852b0a54925533187fe0e4c211429594ca470414a933526613fb60978feca66b0f642108cfea667073405f827aa6632a4c1ff83d908461e1c94d44ab82e61cf42b285470a5e12ac187429583222a9c14a8a2ea65f1634341520f89d22bb214ac29523821e3457d8af91f9a22b43d592f51a3e483c571532d85d60d92995c0a704ed0c061e6853b06023eda14aca2f23820f6498e83ff08460db457e83cd02de2be455c82e115260a544528fcd15f50a5639d86f305294ca61f6932786fa1052992c6410ea94be641288b11e653d0e3798f42a383470453e4c8d87ce0fb464642ad9f3e22c466c90b501860ab28e8c6090d550ab632882aca38347049254f4387e60dcc17081710aa63864756909b116e030c12888151e860a8a8e0d2f923a21e1c8e053238d621c4a95ac4e9227d474607981a325f24ad48e083db25c6299433991d104721aa2990c62521814c7e12881e3054549062039240a63b0fec1c68422a5ff1afc97f531b8a8e190423452bf8a8e190495f53198ef2352298bc12f15c54c56358913f0e25301e0f6809b054e0ecc60350f5880607b41c693150fce22e470c90b50dd2194487a5315871a0fe42a98cd903164b16061814323f34b1404d41898312050c8828e070ed647e2962c3b31c0d3d061ea8f40853b029c96240a3853a028a97ccafb145e29f40c88aa725f2409a989cfcd15f14c460f68071220a063c04d530f95f20dcc55c521f8f02487a803c5b9200d4c360fc82a2a6170d54151530985d60efa983c2551fa609e40efc0410b6e077a982c13f114a3f32981cf9f116204fc1d99014a60309547ee88b50fc6405297fc1bf06054bf67e68fd91e654bee2db827a8d131a243a652f995f24bde3ef88af1f994bd61e68539025e05fa74ec53b025e3a72979c82725e30f9c20a4fdd87aa14ec3ec8fa31fb940561fc901486031f6c3ef8811115e0c043a681bf0c4a09e2858c3f121614bbe3629202a5db1b0c90152eb87aa14ec3eb88a51fbb347c7ee874c9d0b14ec7428f5c899b095420484cca5d31f640bf4e8d80923a327a0c7d91f463edc17e87d2867f05342a8833f1e82062a973ce25023a374a972c5b30dbd4b8e1fe84229fdb3fb418241eb8a760f540f58d1e9e3f09f413c8ccd80823c7a660c221043e39ba65fc041007e0c82641ccbf1906323265fccbf199a1bd46604cbf8de61bec65f52c7a58e20928b9c67722e54b8645890288323064492552dd802604e2969c3df23c21d7295bd05b199d2cb61928045064506460c88b2ca56700e412252b1891e14ba7b8c7151ee14a9e2a983f90315405e1ef86d90a8a1d7266cc3f919b1064695b83fd03221e1c1ef901708454a7609f8824a50322c47ae51fba3f62b228fec68123f949363398472a467159c07792138d0211ca5e0cbc115910c362ae924c83230c340c851d181de47428e9c65101860a9a186d0170619474633982a6a02f0e3c80b41d983b20c9a0c8c19114fa0b24564519ba4521d9a603c76b180d442e0dd81b90549411e0fc904700ce0a9a833c55f0eed3a7e85a83f90aa63a7a80bc19114fa0b145324ccf86424b440ee47698df61da2614c743202d301e14d836297e319e433f85a097db045c1924be19852439a5edc5950c9d2d6645891ed0e760fc40b88f9f1162336419c80c30f9a0944154415782ba055c01344cd81de374c810806b05450c3607981ab256e064418684cd25c20ff417281ed06c6381c1eb84230f1a1cfc3b587050e161c3415282a723d2063c0e992d11cb60912266c30d05ca0f5c95b83fd08461e0495882c5099a261c5f78ccf03da381c9348b8f180e3dac0c78157064a0c8c04d804523a513361eb92b707fa108c3c082e501e623240d18c07064a0c8c02281b720ce2f6c3288b591ed6381c0c7905b01360eec2664b5985ca2fc45928bed16b2383409988b523ca216c9598be097b70b945ed8b5902664794153914703f2009a833c3d705ca0c8c0db8325008a03cc0d188c9256e4b747b58e0717b6074c82d86670e821332603c6bf25ba07b47038bdb06c605847764bdb9c0e063c885430d861a2cb68e092b0899b0ff41eb8fd5064a0efc09991d286730fcc2a98e190672062a186d2b70ce64ac41628b2d07ae4adc1fe84230f020c3426680f3034603bc1fe83d7229e0aa4153914707660eec8f38325008a29948e881f103a6009c06881170236065c94086bc96b32f6c3618bec965b0f5c95b83fd08461afc3c08b2d15f61afc9018a2e965b4adc0c88b2d01ea) (ReplayFast.packedGroup 6 0x444e0b99112a4ff49fc114822d1ba14dd60218434a6e70f1c0c05371837609e29b7c4f313493d9e312804a9d4b0c6c2344ea384ca098c7524e719ce208a41158e7a9ce339b41168f669c7f38fc73880ff1d454db62ff900e9c7f04140818e3ea6d710844ee53698b6a10d27a3c38f0f21325e37986fb192d0d167a38344a4472ba42778af2a41f3fc43a54d6da41e152c6b6856d07ee0fcc4308c3b16673834599520f946e2c245759011160d31265d7920f16d52e861ee8c48973f10843c849b1a28626c2593c3df228a1d7258ccba10a9615b442f886111623e8c58c912d0fa62e7a58ccb19164e49c45914ba196562fec9018ba09cdf152c6b64e61a44639bc10a822b1cc139be9118e67042239ba9b3c3f907e22b02125c1b70372092a9a7c1b7269d4d9627e89aaa6c702ec0134f2b85ce3caa594c5330a6a2ca29b0c6db06454d763698818a09701a479f4015802a004c07844b3a09626aa254c4b3095146ee1ee91ba969f14cc29a8531169d2e5e3378b9708e14d4e06f81a4a69f06e4122532b8c12117a990cf73089a39c279fc5631e7e0a3c2038776a4a7101c3829252972f2e5c06f85690f020692597c3c7078a0f2459751278a9a449c0c5517789f628aa649cc9309ea13ec5704311862245da83bc73f05ca41da98bca5f09fa29a2649caf109de2b9a648cc93192e13ec64851df8d8622725fec5b720352e960338069253d2e5e3c089dd8ad206aa4e4c5332485271e4e389c893ab3f548ef83be939327744ea89c9172d27765fe8ba5058a2772989c5970b1a1b7292ac1b7037a4952987ca4f09f6291a92ac59f0b26495297bcd2707923f2a907c3f52301272615782b31391324e27a84ef192547fe54084f514f546b615c8a8aa1373c9457884f315b541e619286b120f13cde0c791ef05ce3cda83cd2d123fd410e15e82cf14ad40564118570938f3fb44e389989fdb0af41648a6e9fcf006c8d649c785620adc4e349d585720abc4ea4f6d91623e7c12a84032029389605e902e873b11cc297848f17e10cf62a2856320861d547fa9055074219ec3ba4141867a2bdc0a0816d1fda299219ecafd145e0cf41ec8fe715ee0e749ae8199028241e439e8f6d1fda0ff40708255077e408400e8e251d321d6283ccfed15f649945254fe7828229921cecaa726ba0fec1ce873d07b6108c19e814115ee29947b68fe71fdb0aec5494fe781c24c5a7b6c523264203321cecaf726ba0cf4517819914962bf41ce8a9324ca2bea1cec5531e5a22d47d19312867b2bdc0a08a65058e29f2149c1fb0cfe0a9a0a0c29302da0504200836d08460f649b08af682830504553430587aa1f647d18d1f073a029c9874141a6ba0664149856308021dcc3ea867b0cea05b419e830507b628bc55c82e111fa2be40a08545166a2b8a182cafb15ee0c141ec9360860b2bdc5498a4b145e1ba455c8f6d05c20cfc47e8aed15f21c0c97b8fe70b420c1412881cf26553db615a8a7c867b100457b838d263a0f6c1ec8afb11fa2be453e833d25452cd63638fec867b1b143148f6f0b723db2149caa715fa2cd49ae8af703324d4c907936305262a4c1fe8a2f269e2be2149c55305c20fcc1b68a2f15f20f34379907921363ab445b8293102a0cf29b1c1991495483e1c68ab8966b2cd49ae920f154e2bf41ed842307fa0f940cc8af726a61cec525855315263cb445a88b7117220543f38cd915720b8457c8a2f0de60dcc1e6833d05260e7a907caf7154e066490783a1074a0f649b08afd15f6292c35a88a5145e211453e520f88460ff457e8afb1496154c9078f2d1525483e1d883af116a22e47d187e715723aec858920f15c54d8653e935f856a2a4a9aec231134d2cd6118931d07f60e8c1d283db07b2269c0cc8b3526a307b407082a298973f643a64b3595ee312c5258a7d056a313459a813f26a1312e62582b5184d4c5e12a8347877e0d1c1514c738b821b7a633cc67262e31ca633c6c518cd49de0309277011d4d6e2de81e0a6b34b0c9abc021003a03c28d2d1a50a5d4d560de8025003e059c1b542f185e20efa19fc3f1067d060e1e6853903054d4e0b7817116214d464528844a69f0f347a1423195ee0b4c118534d841e39ca3b4c3f30ed14c0e201930298472fac0e08c2298cf1b0c633534b82c2374a9a4c3c90e994d1e249852ea68b094c1e5839ea59b16342de92cca44b100c0f683f90aa6381c9128362a65f3fa430e932e99ff0f8467f515385c20f9c9789153067933260e68cc8a6830f841df51c18b7e1b8a8bfc1cf048d3fb61e68fed25e90b7e8bf92048463492c93791c105be400c11842df85be08c48e0929b8efa0f6467f42df94ca08c48e0929b05be28ba98bc6c7196d0b7e16f926ea61f189413d458187de160216fc191154e4d0457d8a930e7e0f642008173261e0b7c1288fe78e720f340b78ab907de0b84410931685bf0f3457c86c526263f9c16f5341814e4d0418253438ac616848b4867b0eed4a6e11891c107b24c74549878125354d063ef9317915e4c4e9898afaa6033f7441352eb8d761254178423184622bf2958c36f25e14a461f0864d1e3e0c3a932c3fd07b24c02118c23114c9494e1768362a33707b42018f9c9fc30b841814fb783da100c7f24c6d87da466a629c4970d79261e99b876692cb3b2407c8e788463492c118926e8d6b)))) (q (q (ReplayFast.packedGroup 6 0xa8c39f8d4b051630f4293819716ee154c1fc873d18760ea41c18e0f18721b143908c2f0eca2ccc45a43838e821cf463982f3070510ee03088c280b301641208e2d0466363c6de40599c5a41ac40b823300b238b48358d730b96017421d40598b9601648698e2c80b3017c119938d1c5a41ac1dd83b100b20a942f08ef29a83136c388405980b23504085937f11094e36119823d1c5a41ac9c6805f00b235029c6c3b707620d8c0c7816926ff130c21b530b80be36c289dc05f1b69414e0858894a06f1c943918dcc9c5b21cc11e82330482081c7168dd11b7a44ec1208233040e08f44398e2d1b7a05e41208e13046636f410387410e7e0a347058977065a3f6a779c7430e8206dc2e185a09c5b38b43a18741036e170c2d085c50bc23bcc6d88dc70e4a17e434c8db49de73bcc81b872f0bf21a6413a8df0a06f377439185f90d32372a779c05f1de637346ee911f03ce3762779cef3206e378c7018699114140de88f8e3311421a646f74e2d8b9640dc6eb8ef31c5a447c6f68dff0d32414a81bc5cb206e1a3c2fa85a7072e36c46e2872f223e36e2934c3db24d1224e02e88928c1f176c34f860ea4870ecc9854ccd87da14cc921400f8caa003a44fc47d018a227a459c3d30c5202ea44fc54d0a66227a445c3d91fb9214e3ec8fa310461e8645987d28b130ddc978420b8632333202dc20b00b514063d084c70b121404365888b10a54de603190f8a6eb0be417d8eeaa6df0cb44168878a0c300ac1099060a6a701441098078a1531764854522989de3492637d2292051308e6118c6ea5bb2b9457b84f915b1236e1f9854b11b5007600e92dca64f02f413d52698f121d627d2c53d0a0a3e9213fc3dd039609fa92fc5ed06f21cda921c3c91b9e39bc43088691f461eb49218721082936fe1748bf11b7d0cf62b381730e7a0cf42818d4d0c8e18d433d91a497170f6c5c551c9a07a15c28bdc535132144a631a86228dab191c36a875ca24b0fe4799510b87864c9a7d0c77d0df93c8e2a484f50ad93a961e6817e9b3b01a48bd47c587ee39ba113c2270f8934d60178fa0810b00d40424c5385de314a697c3b9009618941d3827c83d3017c0f44c4987f236725f6d10b1a691f262a991248baf0f7479140d380ce034a117c05f0f91048e02f85d6817714cc117406d80da15a409180bb01be3122318c3c724bd02ee2b481a500db1084091806d017615a43c380bd1a5d02ee5cb85690f2201b409186310d3e1a74332866b0ce62e5c05e81991ffa0f745f0810f04f609f406180db019e10640ea81d71cc202ec1d983dd26f216845f690b29a5f4d4c0874631824611c408486310d423a925f6d02d253e1ac45f64631866201b2125c5b31a5d01b60368787024615a49a9806d0f0e15a4624406d8c621a7c036824d0496028c09180df0ad206940d882e50246036c34e83d707f6042405783bf209314842344e1d91521382184c3e91c39092e3188123021e01b434f904904962e5c2b483090f2138fe0c08b56861319cc18483d7083211bc2948e3e80db15a45cb806d0f21204e2a588130ad931266c681a4817713b422f931680db048c1eb86310d3e1a742b4841900da02ec06d80a3021202bc8e4845e817701b4318869f0ad2117c212936e80db1064091819907ae18c4339869f172e01b406180cf1cc24c5c594937f189244a42b682e526ea49a44308e0d16d101b631886730246043c184841903320f5c05a80bb08de149c294855d077e27541728f3b02d201b29c5cadf09e62bd29c1c56501be11ca318c12308e2037c84881231cda4e0c312804b08e2035c06d80e10f0e0f5c20c8fd50c62462c66389d522ae011c218804926260c9a9c4c10908d14e1e19182f506414e161e9874aa6f32ca4894d37f18924de41fc9128a707048c23881091d494e061e88180a6ff152c2a68b6aa6ef0e841b25375965649a4585525fa4be06029b8c5b526e92e262a5854d0a922e229b7d0d10a194726332866b2392331c289925526f94b5e293846e8247048c831520d896a0c928e4c6730a86472425a842f198e4b5c7ff49c58a9615344e2506f8fb2347c05383dd04fa0ecc7064f9b9c1a347c1d98f9aa08b0fac8374f55818a483279cd34f0c2138f607c80f501fa38f2732c55d09c538ee08281031c75394600d8013018138fe6638ffe9adb2c1c27e8ade9abf4dbc4d04c8b844e08347aa4b198b42096464548db9abe15ba409cf3910bd08062a5902882bb3cec100840502ba236a091c1231b1911ae02888a0824715a40d193770d3a048c58c83dd17c210c44094123a6ee2e5c34e869f0ce619ac3328b1913ba1e1c2108ffd019e11ac2b48419034639847fe83dd17c215a40c789950246144c98b8e5126423d4c7b090451df1048e94f8b4f0ad2117c9be84ed0a1a10a417484931a7213ac09186e9024a35b208dc11b02712f860db937096332c649bb869d1cc92c662b481a313ba1e1c9b583d724aa10649bb80a308d6199433586730d3e2e5c0b9818f198e4df414f824f0ad2144c5a780cf1cc24a7c4ca8fdb22964c5c58c86bf17c238fa9bec4270b414dee1f6800ea6f32d9c5b0914316d539b6293846c9ccb150c234843121cd394623c81051cda39448228e64a6ef15a48d081a29e6f005c1738133199d204e4098f36a6cb4d944d04f2b89223caa9aec2e926b9) (q (ReplayFast.packedGroup 6 0x41434b89fc9087189477980071a7a01242938521036e11a405e80b710860a7c25b84b51f4a21ac2f0885490d7001c69e85210c4a11a405b8843053e0ea425a8e8d076e12dc1928fa5017a13b477983bb076221ac37485dd008a1a94152889290d7012429381b710ab21ac8a54843800e34f4290862508d202dc05e8ef30092149c29581b71086215473648938e7a1cfc08286971422284c50787f713c121562f084eb229a019c33f80f09087142422b80071a7a14843128469016e02f477980490a4e14ac0db884310aa1784275886ba29a068a42ac5270762179c26d81970345210e77985c3000e1d0c1dd87410a4e0ec429590a30bca0aa4275806b2046056c0fe461f80c2187a41fc22b1b9920b6394872f1bb11fe608392988fef0fdc2998e6e8f87176c736471b8d3e39b2360cbf30bfa168230bd0a31cd917361cb8e1a890b08541158db0866f13146e340458e821cfc2f283510e250026022800884e7385c38e8e3683bf110414f81df066e09cc40d85cc83bf0cdc2db8441000e0ea4290873d0e7e0edc29586130c22176c242821903be1a9c30b84c1064a15f45cf461784e612d42e6c5cd19e2110c67a45cd888e112c6f14485800e34f41dd83a90c8a09f219bc48504e60cda242c273069b11142268cf084e709cc03092d684e7110430b8007800e1d0c3a085270b86428c23640918e821cfc2f2835f0e3501463a0873f0bca1c42003c00700a233a41a680531b6a1a640828312801b36d41398dc50b4e11340298ef30092003408881051b8621cc43d85e120d644346e38e4d00f235cc0168d57062e12dc8664051869a001c0288091040e17343608873105a365466d887920d61f0c684911d19c2017c46584848f871f0c196835321ee33823e1c7410e7e3f6c7628d008d83001c0488051069a1734103807d04e634142d385f5088a33c22e9ccf1089e33d203ec69919e101461a6807d089a0144435407d869a113403e42738e821cf4360407d80a20d34048823f040e3b041398ded020a014476085cd22fa0cb439f85d31c5e01f437fc7b120d6463485445d39de61ba42f34273869a3bcc103805101221d0439e85e122f2418437f87c30ba6079c3fb87f904e631cc69947f98e821cf46398e1e8fef0c6470f84671a651f0e1a68051207d1bfe42a8df08d830c6463945d38d2a30da27fc4210e3112161969130869b0d34048823f000e33e46de8051040e1d0439f8de7020a4b5c2428e0b12ee44cc196802b005a3f6c6948d611c26027c19d87c31aed121639e873f0ba60a34760869109fe1fdc208883f090a15a43c88e16869b024411f8007066f33e42238de68123001c048824c832b1d0439f87110e26130c196823c812306541a680910752149c1d883b70a563bcc2ff85dd0c020d8c19b86ff09c2078421186c08dff0ea41d8873f0dfe108c3fc8843190231ec447c6f11c71210e39f8377191e325c71c47f98e7e31f46568c9f0df638e2360c6c115b51bfe39e873f0f1a1e3c0ce81688d832acc1bb8ac2866f112c2238df503c2378a11ec9152151065619b834d000e33e47798ce90bb2017c10383bb07621cfc1db85dd0bb60d8c68482a51a02065419a828d0ff608f441c88ca8c331134029903e8be700ac0168d1286bb170c3a0873d045d0d36779800719da081c19b8dd10bfe17742ed8ddd0d821fec41c835d1b9a07846ef4337800e17a41264241a41a0a7a117c4b50db902461db83b106c2001c10385270a56093402c8ef30b8a17fc2ed84eb012234246ee8dc71afe0d3470181e11c71024604883b1076e0d8411783bb07620a9439f82411ae6370c19b84cf047a322432a8c8484831cfc0ca83350ff620e44498d79051a08f661c8c330de230f2117c3bb07620a941db83611b6235d46eb833b099e2dda0f0c73d0e7e15f43c640958df637746e383331afd01663a0873f24f1001e1038233047a016412081e1045e20142208ef3053e12dc88f85cb076e0ec41b0873f088a251c00387150986372c3958dc51aca18646bd40078bc20edc1d883610e7e1c547d285cb0e7a1cfc003882d10e617cc342878d1185001e1d483b7064a1b0404a8d57000e3712360cdb11bae4c2c760409580be02547608d788b0712e436e422f83c2090402c8441047a08cc10388050a4e14ac275829f223e126c25b822f1bba371c6bf8d6722ca38ca117c3a9076e0c942e583b106c2160c6d88d751ab23764089871d045d160e2e585831ae6355c6e28337099e0bf462845838e4a0cd42c18d7b1aa6169c17e86af111e21e22c1c7250b061fe442184cf066a1cf430c8c8718a21bfc3608d6496ef0a346194b339bbe1c9471c44838e461cbc6ee41e18482016411e8233040e201422081e1053e136c25b8b3283c30ec41db81e106c6120c4028b338b96110414f911f093611146f889471b9644ec6da8d5b1bde0cd439286af22fa0bf444741e183c2201622484451bc5078622087410e7e1114388803b20d203cc1d483b70b1a1784287913b1b6a37b4347911f096e2014192826103c1251e2d38dee91871a3c718424180b20904220803b00c60e0e2938947011d090612082331b7a176411e8dd1040e35dc04a87fb10720e0c2088e170e3215f46f38e931bf10e0e12082331b7a08f46e88d7706660ec41dd82070076016422083b706c202543fc90250876) (ReplayFast.packedGroup 6 0xea413c48c38aca228e077846e91430fc40a691f4913f414420a4893972e4842016c221005913761c484dc90d7000c74b48558a721b1c7e1484387c2190c3ab483fa5ea212c25148358efa0502416c5450f0e190c860466d8c8619b2406c78710b91fae7d991708f630fb43d847c387122032397c3d70e5d1f0633786a68f630f0c97c9328867f0b841b986f5067d1d1e7e4817e8e5f0b941c483248e530b941c483fb06c11bfe7f985708d830fdc40946a587da39ba30fc8610c2f3e8c75d45f98a8215643bd857e8beb3f6469345f38aaa138a2f7c3fd2105179e2a085cd8aaa15fa2d2c407180d13fe80a88ac89bb0f5c955449f8a8e1d6224ec55708d902c60588f1c84eb09d48e2448385ca0f747ca446b836606d41cf435d87ea227a1a5c565066f037c237431987da105213acfdf1419090635f8125241108661a584dc8417019487c407b809e01ea0efc053005e1faa088c5a90be901ee017807a80fb0f4c31485330e9901be3e09188805b08747b1400d8b52088408840099fea15040d240078a8249a2001c52b0a4e1d043a1800703be34f42e18ef3000600346f1802d0012372c3528de7045601bc85185e51bda0cc46f884e10d1e082a037cdb5045644ec13a85ef1be217846f64009805a00340018de3000e3a341798ef30b8634f40ef85210a560c640048def0982356c24f86a51bce169c03e833100dd01f62f185e1227608646f8406f99762f7c34782151bda178c6da402d801a000c6f18ef3000e3a340378dcb063237bc394871f005901be393872f005b37c42ee8de68057377c3978e16801b0034001802b1bcd003600680071d1a0ea41db845710360902015c00d0006372c1ae8def0b4e1cac2f4800d00063bcc2e280071d1a170c0ef83a9076e1afc19284b720fa33c493f8053228100360158df50007001c0248527001a000c22c802c80073bcc00185e11cd9000e19b807d000e149c295800300de0a5c2708be4852f40dc2418e0280df01bc736412387aa3f2c506406f866e01f40378ef280070cdc03e8ef3000601bc14b812280df178c242400380fa0cdc03784830006001c0ef842517a901be003807d066e01bc6fe8e03206e20fc34c829717e637fc34e8e04866f000c00685c3000e1484295904110850a5e3288e6c8007170c3a187410c2e000a091ce2f098a37fa001ce6d0b86003483e807d00de3bcc0038d3d0a4e1cfc29585e109c2000c6fe8db91c06191434c821517c62fdc3788bf28007149c2e1800d20fa14ac77985e109c201f403780071a7a0ec439f83b702460cdc14b89d3001220b41b18699090a2fcc5f28bc517f2191437d80028247149c2e1800d20fa14ac77985e109c201f40038741036e3ffc09143378a4e170c006907d0a56138403e806f000e34f40ef83b1076e127424f833720820d8c242846b0c8a37546e08275000511ae39e873f0d3212145f18bc317ee2fd44418fd90e8d0a5e6b18d67052e355a19bce1f1c66371414bc6450d32131410a8be284331abc8b790b70d95048e34c8bdd1962085419b407d801a01bc77980070b8634f429385210a5601f422d84591c1237e410c8d290206048c82080091c1e13046b0849f0c8a0a5c23585e125ae384c27084c50216280a235cdbd07760ec41528e0b0d220a3462342978e861d0430b4123801a01f422d84591bf23bcc2e181df0e861d046e881230c2e36f2091c21104ea0e5c70985e11c1501f600680070092149c016c687012500363a187410b86185c006402b8afa13fa006cef3001a00ac03e869119f2176c680402b801a01bc0ef8007020a1a64348802b1c36370c14b8219106a1692015cef303be001c2ed8e091b7a086441a8d28801b077c779800d005a041403785c5000e00ac2ed85e11c1236f410c821308d6422a015c06f000e00ac6e08dc30432228c68d402b820a01bc77985c3000e34f40ef87430e8206dc10983971c36382c10c85dd0b4a38bc01581230d8219145e9402d8f8633e2006c1df001a00b46748d01042a0e5a016c5e91de6179c037800703be1cfc029822d005a17cc08280790056169410c85cc8be71ec49b786fe8b4b0e5c698402d80de001c6e08dc30432161468d400d8bd201bc779800703be17842d28053045a00b46e08dc70432041423580791f2644346dc887b001a17e43928db0805b014c77985e100de00b402981df020a17cc9a9402d8bd2170c0ef8007005a11ac10c80031ac622840048dd48be7077c8bc446b8b86077c003802b0be6002423545a59de617840038e8d03be33a4684821500be228467683191a0a3c3c0f3406f9de617140ef852700de1a9430f8cf90d26169423685e319d2085475c461f800e34f431283bb075209f400380490a4e187c23746a58f863bca0aac4e30e2901be312815500dd11ae6948d1b1a6e11ac68e41559de61f0c0aa42978426370a0aac5c30e8206dc7ff86a480df0a5c03786251de61a5c3e18154841713145f1415588be170c0ef80070a4214ac14f8bd308d249fc105800902a9210e00484c0852f04144218693000e08b414b8d3d0c4a0eec1d4827d25ae04244e84843800e0a5c7798e6d0bc2178c42a84571086077c39f8dbd1c261a5c1098bf717c61bec4bb429790aa115c312829710aa210c7cb4855800e189469e852108d202f44218ef303be39b42ed91670d56))) (q (ReplayFast.packedGroup 6 0xec41db844b1a6634346e4836b04860cec5df405d808a00bc0268e1700561e646e4807b17ca1bcc43c87f520320174064c6ad1c090176001805d1b5901ee0268e17005601e612180759a1a111c6fa4045809a385c01580031b5a130c0228dc900ae38e426286fb1c0a21e43fa901900bb42bc8e58e37010a35aa02bc7410e7e1774388404589861e640288c8e805f013470b802b0e7e00bc26180451b9208e40288bd9111e2f52022c04d1c2e00bc3a187410e7e0e5c71885db0b6a16844be84c30e821cfc388888f12f500be0268e170056015c0178e310ba2016c41d87a3008a3b146e440458a4e14ac022405ba15210f46e4805d0f32360a017c04d1c2e00ac3a187410bb600bc499805a808b1e6402284ea805f000c0178dac80af013470b802b000636b45e7802f8472090c6e48d0d215200bc41d87bb00f64d4a026c0031b5a16a40268e050892015c71c84c50e4601d43dc4057805601146e480571c6201347028449000636b42d4838680af013470287410a4e1cfc29580571b9222a40268e050892149c2958e3909c213143918c9e80af11240018dad0b52083c02f80571c7246a489e916e80af000c6d6820f089217840ca404d81f600ac02b80451b9201d40018dad0b5206542f08e31009a37d202bc0571a1a11340018dad005e38e403a85cb0b5217a40d7873d0e7e01e46e4861921d609cc08b832d019221e411e8e2b0fea1e8c37886ed2032162c657862710c9045e22680031b5a00bc2e585a90e7e045c0f486f503ce46cc83681c683d308f43788c8083cf09842f48273089a000c6d6802f0b9616a40d7873d0dea1bbc8d98833107240648ce887b0392189c08882f31c561a1480341178e7a1cfc65786f318fd03263a0873d0b7208ba03cc44d0b96000c6d685a90bd21d0403c90eb022209cc34786951c620d0c7154079889a000c6d68053005e21ec886807900f704146fa40579c7201d401583bb076201ec0318057046e0d3c04b8369232a280c87e40579b9201d407d8063000636b42d485e9223e38dc13981e703d221d408b901900ae35aa03dce391b0601ec6e480fb10d901ee01582371e2101d600182211b59015e0018dad006a1d0439e81c9010a0bcc8708e36805701d470b807b0056015c6868003044e36b203ac07b0056377c0018dad00ae34341d483b70476381403a8e3706460bec2258c6080eb0cbc71c80571a1a377c11d8e05000636b4111802f0e861d042d980c90b42177c03a8dc881930cbc71c80571a1a377c03d802b000636b40dc8dc901920be417a8d6a865f01ec02c423b80f608ec02c8e388477377c5d8807b0056000c3a1874107520edc2c1832318aa259c19a88171b9100ae6ef802b00b238e439087271c6e160c702402b9bbe000c3a083a90e7a1cfc1db8e1700561cac5998e051c6e1c4c96d858d1aa101ee11d81b90e861d04698823b1bbe000c6d680571a1a088c01787410a4e0ec439f83b70a5611342d487bd1b060d9403d87b3203222a419781c88f7b000c6d680571a1a08ec1af8b33044d08ee1968ddf000636b402b8d0d044600bc1d8873f076e37241b1836110f21fd43fd9019221a002c69a8e371c0a0cbc26d81c91da216a470b40579bbe015c69b8bb104761ef43a083b10e7e0edc1b183610bba35022c1c0030e820ea439e83b70b052ec60018dad0e821cf417982fb25ca38da11dcd3700ae000c6d68ddf043a0ea41d884230e821cf41db823b0b0716cc2c192e48477016471c8ddf00060ea41db8e3706462ec411d8dc90e420cd462a4bb197622ecc1bb8bb69a6f377c02b832f1a6d354687284b906410cbe0018dad0e7a0bcc17d82f91c6e0cbc6b54d3780ae447c70b8ddf00060ea41db8e3706461cac63080fb888a37d202bc0571b921d04293873f0a5638747028d3301f6377c0488e390e4e131464f40fb9c0a149c29580fb1b0534ce0dc87430e821124698ce17102f177c02dc5b50b41015e70280031b5a377c02b8d830d5a016a02bcddf1c0a015c3fd8839102e1ab62218df480af000c6d6821d0bb221e43568057065a0a0c8298d509a3b1634388420b840e000c6d6821f041234341058dc89a3743a462d8c62813f09f413c809f2011344e12a809b08060efc703804b00ce18948e38278974b100c12a82e50406482c0bb8d2f197e009c5d2930c9a1310048334d0587660e9419042d98442098c16c4d01816a4d8a648cc91159133d62de91aa99db005c87d4ce9a4a645ca670caa524522a9a66dc3c70b1132ee29a8dcf20a20c62658c47d0ae1325e06e84092001323e6c184cf1c71104e2048412991315643b74319878e0c62643c4070ee932162b387d4868b0b841a24c4787f6311a63dc389205931ce2a58f2c98a311f4007c3f7001d312e1fe8fe48fab1df43ea4c47871204f261ec6c3270930ee210824e98734b7c430479d8f3a087411082091e9d1dc62008770986f0f4c96a4c3381c211c218dc31b0eb130be2a5912c980f1e9c3a64bf7800609940024977877625da5fac21f041208847334bf387520eec5f1c00304ed2f7e78582131cb12f7606e8dae978708fc21145838b060c823e1c3d70f852e7e1328ea096ef3d1410a8f149427030c74f4a0f989642d2501c0dd2041278608480ae93a3030c053810e92ef000c13c494787f2204a48ac3d104ce0602465c0030776) (q (ReplayFast.packedGroup 6 0x17a4000800300ea093c02880772402178c7364077808a17a4000800300ea093c028852707620edc68c806e80eb39b403291c300561cfc3a1805125521a74824405b80b61cac3928e3280b7376438e8ddc80a30114028834d00560004022800b0bd2000c028824f24fe06e427687430e820ea439e873f076e2f545eb8bd90afa2f44299854b228615b45de886103f63e8c2d0882f176a4d84289405180560114005805100ca0784276800307760ea41d8873d0e7e15f48e1871904ee016c08581990552194434e804d1826305c60c8b6d0a66251a02dc06523a9014603281e10d0a0a0c2f48003007a470c047807501e60b64222800480170114000807702aa0004001874107521cf41db81110002025400183b707520c8c6308195008e01dc0dc8051001601ac7d3400b812a000c1db83a900020c8c630873f195a002c29383b10a56016c2728365193e31f437d83711bb9016e293873f00ee1d0429588a880a3000404a8003076e0ea41918c61032a011c092873d19561cfc656800b00ee06e40228527076214ac010805b1a722e0404880511c461f5c8e28b4681230ec404a85270e7e32b400083b70a5613941b28c9f24ea31f2037c28f06ca07f202dc2070bd24de493f400b80ee002c02d852b0a4e01bc000804502aa025404886e909c2327a048c0770016016c001806f008a00040aa809503721d0c3a08da90bca16842d187b880df000c26184c5098e36a40488d6e80b70004022807702aa02540dc80030e861d041d485270e7e0edc29585a900b616fc17a85a1064217142f285f709c221d480c806f176a319462e81c903ea00d462786fb1acd01be02285a9000201dc0aa80950e821d0c0dc805b0b7e168417a85e5001601bc26287b880df01bc6ee405b808a16a4000807702aa002c04a81b903c6000c3a187410752149c39f83b70a560c8c02d85bb0b4217142f285f709c221cc64f8bd5195a3184835854f03ea09bc63e84c507e60d1202dc003076e0ea40008323008a01dc0aa809500b6375470f82fb18c1016e00183b70752000419180450b5201dc0aa800b012a016c0ca85cb21d6011c439906b04de07143738d74838b0bec3738d7a80b7000c1db83a900020c8c04a826512ee3002005c09500ee011400080030a4e14842958d931b9a16a4112815521d621d480c87f31aba0bd4700805b001607140198d2308ce09946fe41558e82149c39f852b11520a5a04ac805008901de022809500ee05520e1c2f50642438a0d7c48514bd05560008045090a17a4001915d012b000400180450bd2091c04a806313f50256000804507620edc1b080030bd2091c24285270e7e14ac0aa829709ca02545fc8bc517ca1bec701844f1be10556293873f0a56055204ac73f17b20ec41db8361177a149c29584e5012a2f3a08bc7410e7a438202dcdcd05f63802022c05b022e00ac00085b500061d0c3a081af0b42177c02282450c2501162ff8044835f166479c4195800606546c58da505fa35520cad08105f60bfc6ac4117a5ae018410240fb8d42193a037c0031b520be46b3405b8002000c1d483b701f6016c1238065022e01bc19091c30006366c1dd83a91a5209dc1318a7080df045c07d800300b6091c0328d9b1ba2087401c80031b36023c085810d1a9634a4019826300de070a08bc1171ba1016e0018d9b1ba208741d483b7022e4e1c02d41178006366c17d82f91c1e0bd46b040fb8006366c6e8821d07520edc12781170646383c17d805b8006366c02d8b9504ca098c07d411780061d041d4873d076e044617a85bf06421b7a07dcd2908ce3822064c003044208546c3407ba0d610da03cc7410e7a16fc11740778ba6114c22a8de280eb34a42228d2080bb14ec318400d844208246de40018002149c343800d0001015e2228d46805f36f42228db4801b00f41c14001805e00ac001805700ba00040028f3d1b3633940828078800301d41a68221001a21d4439901920d621940009134801b08840068deb0d2a172c08840759bce382467c81050b5a087c22381de80bb016c3a1873d0b76193c34e8e6c80af016c00187430e7a01742dd84670c9e1a1434e8057000a366c6728d171b4608b42c2405784c634a4690805719ad0176001805d00ea041403d8d9f1c121a6403b407b80ea041400182650d2e366c03cc053062501d60018ce504ca33f202ecbf71bd50136001805d009a367a02ec26504c634b202dc00307760ea402cc27708ce25da02bc10500ed01361338d16805f00ac39e873f1cda1a7c01740458e36184a017c4210f1d00ae0178207009a385c0018dad00563ca42ef80448057013470b802f040e00ac2da901b1c7217541058d6b000636b43a187410a4e14ac70284e1098a015c02d8979106e168487885df1b92083402f8d0d007a0da46c1833b225d015e702802f000636b4699804584123722017c02f008a0324015804d1c2e00bc03c804d1c2e00bc2da85270e7e14ac80d8e3900ea360c27584cf17d101160268e170056149c29580450bba016402b835309c601747944045805e149c295804509c213ac02e8075920601d202ec07b005d011671c8045005e013470b802b00ba360c07d8e05022e08e41218dc91a1a423c8e58d6a822f00ac0268e17005e011471c805d01f638141d883b717ca1bcc5df836b0bbe3ca207dcd831c72) (ReplayFast.packedGroup 6 0x12e649d81bd036e0c8c19086bf024a48244864345871e4cd214bc9390e7e24f41d4873d0b32167c0de81b70e2624c437980c91c260c8c190925509720a5a064c9310b3e1cfc2cc8713127a1bcc2108e38801b06e40db80c9001a366a046c1bb037a02341ed83bf0a46012c2c186251c521d745c58345202e14842c2801f015e029c0b981b9036e45b41248939121a248449a89371256153427d85390ada3fcc9c045218b32164c3068fad071e022c9a74345811a06ec0de83db077e2e2c291804b0c4a1d742cc85930b3e1b8c1a284251f590d160dd81bd011a0f6c1df804b0c4a007c05787fd036e108422a8c3b04562372046c08d068a06ec00f81bd08361482046c3450b0a02341eb89510b26167c36f836907ae250448781b7083e48247b78f49024a4dd2046c345011a16160dd801f037a14861df8455015d023620f8345011a11540db8267173d115600c8023021a03021a2c34508360f5c9a7845511b90d161a2808d0b2606e40dd859f037a06dc1df842322da23741c786df036e36ac71a826506d10d160dd81bd083e0efc21081b7037245b49a788dc81270d144b086c312cd02360258fd5011a024a0f5c0dd0545024e0dc8019003e06dc0f5820708361e74290845b012514861eb81eb08ab239c20d81b9036e11545ef82110452395a1a2c6c50d9225fa0f5c34511ba0f5c2c9859f083e1b7c46b89070a4207ac47e4521833e22f20f5c1b70b0a22fc29081eb04c63d222c2c08b033223c4482835311b213f42a688a685f73b6477382fb1da90d160dc81b70b0a2372046c04b1faa0d1446e808d037206dc2c2c41b048902360798019003e02342c2841b2669161600c80f3003e47622c1c019003e008c06080ae8a4f06ec0de83d917c23d9c1df452191a2234c36288c48a3b19341f08be08a030ffc1ed8fd4898b239c09788d6896306e400f8025037a059c967816a890b0b2416a894c88ff06e40de8f2e88ab070446f443d860a4bca03bc7d91f4601da21cc3e707d2255221bc3eb07da24a21d8c54f20520c1445a43978a7a17321c3c019004633fc060438391ce0dbc47643718b3206e42cf81bd06c20d9c203871086d3253c4a086c512a10d4e48288e70d8a241a1a6c70d0f8d0d1616281b903760b3c15c82d3128a24fc4a683fd10dd0cd631783350eea14747fa83a50c450cd61d68622865f45a4819430b8ce21dda16bc1ed20590aa671e8e3b1c8603fc747404182ea05dc01389e1229d00fe02085291a5e34ac141841104c20104697832f07fa482c12a83d7076a32fc5f68423007e0c9419081cb005210e471381b7174a433c16b8dbb25a20c7c34090cf0ca214a4296817305520c2c5e48be90dea2fe218fc5290a5a13842be88c88617433c0b9830b16c21bcc5b342d79b76012c6838e111bb611342e584b10d2a425c16b430b8ca214a42968b9b24ca050c275831f10ae0c2c5e3431f97ce0c2e3688bf085532cac5858b1d173649d40a184eb1645086e15491ab0545010610d83fd065e3ee41eb8fd504aa0c2c7cc81d7008236fa185c46704370cbc10183fd1f7209541eb8fc704ee075410d922101ce4082171c88b10c1086e1eb825504ee0ff419785f10b7a331c7ea8bf1218a01a4625403f84aa0cbc1eb83fd007e47c469783be807f0cbc1fe920b04aa0f5c211803f17da0cd47cc81d703960b8c12a83351f320f5c1fe832f06160efc21c915b017a389c0e5831f20b2075c01f842305e6117c21a88c90f06086c6f08cef19e6113c67b421b89360ff412a8e27009605cc1a28e611ce2086c0358d0319be33ac39685ab0a010d161a28b64866b192c19a422b869a0d4c11582291cb90d4e1a68f1b045a39621a6c21d19810d165ec8bd724ca2c8219ac3fd065e18940258fb907ae3f5401f8dbe865f0f5c1db800306420c8c3a0873d065e12fc36e432f876e0f5c00185bf06450c4e1728ba50e82000c4bb834306450bd6278925084e7200c0c5427184ba44a2137c30d08e2050c3288b9a84db16cc7fc4243835e1dca11dc54902a908e624a815909c908be38487030b41089e79987dd0631089629a8dce844715347aa420f8a9614c43d38eba841b095480082a31fa633d413b420b8ab21e0c2008772840b0f1c3a3831883fb46dc26041e98fb23e8c8e28fbf0e95079e2ac85410ee606bc3ba41df8a7204bc41f41c78cf619d42d041c584da09c41df41c3888a11fc8469134835f17848278ff482ab14c42b6414f916a22e43ec87e702630634088d1c50262347a02bc55300ad02563eb88a500ed024629d863100b6048a03bcd1f141a016e05386251d99015e1fc8f9f116233643b380c30ca23ba2028c5550cb501162b1867508e500be38b90770e2100ae11f8bfc801717242d38ef08003002c03b8001008a01442f48003048e053c1a6400b80ee014400580450bd2000400183bb0762091c151805b005600bc145805680571ba4000804500a2121400584ed0056000c1d4873d0e7e0edc5d78bad1756070c1918ba30d8a01e42be8ba880f314cc2a58e6f0ada0e64907405b80f20edc1d8836307760a8c00185e9048e12141d4832300b62eac5db8bc5012236c46c382fb1b89024600183b707520c8c1458d4300060cd46d48e331a9e0bec1458ba280ef014402285e90002000c1238001008a01440d740758a66152c6034051808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc2d643718dbe04dc7d2809286a714e410241ad8fb216ca098c3dd097d016e48388d700b604c425c81311202066c16a88bc8263009400f8167078e06b448288f911b20fac2a8837106a645c497b827305e62094413814702963e7c3ec813086e324141b6837706e223aa1a9c53b078e121445783530e9512161e387ad22e22362049c093090a482216bc38b05ad15ce46f82c311b912fe0de81b709630c8c1208320844f0fb41e381bd036e14ec13291d70409016e46b805b120a167c2cc87110372089c1b684b106cd089e48583ed097e089c4c144bf92160fb42cf85990e220f1c0dc81bd036e14ec1d88265040a1afc362812512c60ca41d083dd26aa2524164819b11990ec61f6822680b7235c1e381bd036e016c4c7898512e626342b983e719b6099441288270d7e1b147cf87d912d242c48e28929024a0ca41ee8953204e066c46a405b87da0ec418c8825104e22c43ec84bf1e66260c091805b1a3d0ec6482836d036e0ddc1c0897112d624c437883b106d115ce4b98377131912fe4c0888312dd12e63bf8d4888ab15648814439904a3e7c4588514881f0dbc1e491610e950f8e299839187920df43f5882e86f33fc4791431589ea449a004c0091209099695c84148013099435f836906da00342c9859f00121b7c1c588ed120e23ac46b8b2f25724bc2157c173097d002625c8369062a0e2c00483e3001a069447c88e70f62242c203877b24220aba18ac00909720f8c1328369001a17341c886d911b223ac47c88f505eb053417a400989720f8c39e826506d20db400681a508aa10e41c58315001218940258fd5001a103c2058378881f17340dc840e88ab00341f1836904ca06942aa84b90e7a0db42cc81b9003e00942cf87530ef615f421b84550716059438984e50a5a3f54207c40f11ae0f1c20a88251f3e22c448588d90a2b33648e990b488ab0f8c25c800d06d209940d2877b086e15f42aa85410e7a1afc1b685930372007c2cf81b70b161b8c20a848d10521ea428a824908aa02bc29745158bd21ccc37480508873164c2cf83970dc50f8e00688ed0b06169c1bcc37911bd0f1602b882484cb13142bd8265117a066c47e426584ca1cf42bd817307c60f7c7ea83e5037a06dc1948125097e0da41c5890509720db428a83c5082a209c3ec857311ad0f8e1b4800d072212e42c589050ad215ec1b4836d001a06ac2d383e30b5210e406f8dae8b5314d448782b1122110e679188f887c721a43d6841507d2238a132c5690af605cc1b4800d08720e441f18405097e3f543c8826511bd10e62bd800d0ad206ac2d3890509720da41b6838b08722cbc0b98415104a20ac45888230ba6244c48e85a910ce14cc48f8f230e7e13a448c45d391be105441387d90ba6048c48345d38a6a24522e8c4fb02a917361f583e7124515ee25c836906da003446f88d9078a0fac8b88825104e1f642e681a511ae15ec2e889070246172468f45d18ef6015c48545cd91be0f1446c9171104e1f641f5800d034a235c29f85cd120e14ec48a81228b9b00343aa8641055d17263129088872f14141cb45c58a6615b22d9d1c50b5b04947d245a9922e4bdc48e45a7837206ec20481ea8b170f0c1e289408b0b152c3b34583898a22f20bdc0ab02f514564a1890f12a60f9c1e386f3082a0814412851525c1148e2a087852159148600084e8898b12e416488de897f1cfc2068fd4897300344764485898a23d21c1c40b037206ec437436986d24d3c99a800d11e2022c304829686d34d3c1b4933486f30ac447143698032007c220808f021604342cc85930c1611c474c869b08d10abe48088ed0596237a14bc297090a22fc16588ce852f231c4ba82cd128903ee1c188ea801b0034200890b001a03ec1fe8297071e237447182af11bd0d160dc81b712b624b437983791ea208247904297836e00341d080fb037a0c8409283230d7e0a5c1ff83e5068a23642a983691316482448d43698de61d9445a8fa3120e237c46b83d31f5d0d1607d81b7001a0e840de83210646006401286d902710a5e00683fb11d50a461e9862908ee02ea07dc00d07fe236407d800d0802242a07dc00d052200341fd829711d60f94473873b02e203ea14bc553001a0f940dc88b50fc6063406183e50ece1064146429187fa238a146c291051a3b1a07dc2e1268a237a064c4a72325023628590ac801b023400680c901f609960db8dad04c6099469d84671c5503ee0128019026e164c2cf873d0dbe10840ca88e6819300342c9859f011a1cf436f859d06d238dc064878b0c9e253470f86971bdd03260db800d0b26167c046873d0dbe0da46d281b91b8a0824495894f12a21cfc4a98e37000225044a5878d0a66152c304882f266a22941c688b11102250a006c00d011a0ea439e859d0b2606f40db80c9071e4d3c2118323064203ec35f812508aa01344a89209121d032604683a90e7a06f40db80c906460c8425f9254819300342cc85930c1a02341c480c9052e253c0dc81bb058a0abc468895b05460a9434d810900990a5e04682970e7e242a14bc59f0e7e166438985930c1a06e40db82971b9208246d642978e7a16742c981b9037606dc34f80fb054a0a5c6d18d871b520a343798954852f06e41048dc71b821bcc132894281930e240648938801b02341d4873d001a0d1425c8389052d) (ReplayFast.packedGroup 6 0x40aa2e9c0090ccd1736004914c8b83002431d45b38012455a2d6c009228916a60048f9081a7002406945a78012448a2d0c00920a9167e004875a8b3b00242d040278012009a2cccab114e60ac4544401981be06aa006c54726490026004859900190026476800905860062004c8dd0012166613080188b272e5c6a4458b8c4a3452294c3af0a521dd22c1c54d0a0115ee20889dc8ae73e7c04a45278a7a142c2bf451d8cde48ba280c47d116513964f9912489bf123428284e4898b102402d44bf8a8e1d720ffcf3b03fe1dba25cc6a90c3a1aaa23fc1d5244100ee126803b048d0d6e032803b0b8221aa1aac35b06aa0efa21cc055013217ea20bc2eb21850e16247901c8707147c8aa8e99112a138a189c017002605aa106c1751f2234ba0a7c403229e095415181f9070e4004189820d0ca20e0c04d80bd1a5e0efc1ec814f03360e145368a1d14d6297452c8a6507830fb42a58986870b400c0a7c403229e095415181f9041a0e1c05e8d2f077e0f6404d8a5d029e100c8a782550706026c1e08a6b1f76095404d8a1d0806453c12a82a320020c4c0fc820d0ca2026c20b83eb065a2e6c85a813f11724cdc3eb88250fce24bc68f91c50632336404c811300620e1402a8f16882f095404d8a6c8783095404d8a38829f100c8a78255054607e41068387017a34bc1df83c120020c4c1c1809b082e053c5b48b0b16be1b141be826507da3eec5b5414f8806453c12a82a303f208341c380bd1a5e0efc1e09001062619441c1809b07d63eec21c847f177624bc58d85530ece2e6c09f853b11721f5c452817f0fce349c0898cd900aa053a23fc3eb0d8a0df48b88265104a4c0c595443997722fec94e933e886f3a3413d44178806453c12a82a303f208341c380bd1a5e0efc1ec900106260e0c04d8b6317962ecc58f93051f762f32016c02d00090eb60ab8dd2870f100c3a088cb0e86400412a82a30c96428a106c40307460bac1768f9104190e0e2018255054607e439e83e107063e440ba930887070f8439e840304aa34bc818820c86270f74189437586fa0092144c3c30511071600181c485eb0fc417a4369825e21521a3c17324ad0d161d5924282bb033c0ae408d8a7a023219ac7790669014628280508473158411c431187b24b8a185c40b06150be61fd8c7a85ef151c36a41e7875a079a157c00319c90a2e201834685130dbc8a9415d8bc60572142cfff1631092e2039342848716c496642278b62092a110c0030621087620392a283cf0eec8f441bd9d7a13a20ddc55f045e1dca0dcc55f036f0f6c20080fa835b0bb435e41a788f211f45e94131891a041e2838e6481f71df412187d481e3157492640c19d6240f489240b18ef248b202cc8231d61009644f856c80471dec0f3401f817a48da00cc8df0b3a16640dc81bb037a06dc00f802507b22f8413b8625009602c402c80190c86016c341841707f6106406080f10212008a078c28d1d9e0a2c7af40c187b22f84312804b016206ec0db82770b32167c4af88c112aa04349a78713068902c60dd81bd0e7e10041df4059920e06ec0db83d904ee029c5f086251a2a235a012c01f11be06ec0db802517c209ec7cc83e111da239c0538059057a0fa405e88d711a614ec318837d11a1016646b895d0a76347c3ef88af105e256a012c01f11be23b4012805880b71cf49a0405991c60afc480402591c6190c48383e911ae0f1c0b78625037206dc39c8a0d02462294456836d0f5604c48e288e705ee0be43e6828505123c5434e8f12803f007c46f88ed037606dc07883d900b1007e46f801f082206dc01283e10cda0302012c01f0822016c0d5401f91ae06dc1e3801f004a02c48b88827060a147448340b18b4e248428e83c7036e06ec2d38927087a248c049c40326a100961e385a7036e0b440588925026e0e0c4938437060a1a3200fc5a7003e237405888d8803f0db40db81bb0b4e10440dc801f004a06f49a7808b0002069c07d809b1a2611fc86e83e10126041c3da8167091a09ec26f9184834f0db40de83dd1a26089a058cfbb01620b440db81a71312247c8b88137104e0c144c741a7837206dc1ba8211043a0dec4b98d871b0a080c4b440b185a206e40db80b1034e0e84201836d06ea084410e8be10f3a25b43508f14834f10e48b840b1837206ec15282a30ca2284a019c0330161064e10482211eb504de1f0866c81e30ff42934019803203cc39e84c507c203c47ea8527034d03c60c984c507c206dc1f280f1026e105c1fe8a55035903c61b48409055e03c44ba82bd12b10abe26283e10c862f820c9c4c507c20abc00c926e81e30b5416089568047007c011819301e10dc60368190840b14e4097837d04090da600c925a852f142427341ad9202242c47191bf11b1006600c8ec3098900660798019070e06b2060c51d052d00660798785035a0064011851d018106b60dd81b7035a0a5c1f08276835b06ec0db83db04ee003209bc1730e7a1402049c09311ad016e09b805b0359089e482837711d506b61b4857280b7241c02d88d70b260064012859f06e2241c09b813111ad04de02d88d70b260064012859f035a1b7c09b8fa50127024c48341ad91ae016c1b683c7044e241c46c890507d645c497b8265104e23d435f81ac844f235c1b68907033622f416488df07ba089c157890a890b)) (q (ReplayFast.packedGroup 6 0x16742e6893292b31c9c558495785822b2a4aac6f31355254e1f6885f1bd221a24a8c9ef1f0d252e4a589a28e5728544f6820f140d1c9e3958726929f0b941b5494d8c9618e42ce49399272009a4a5c4fb1355252629985311411251607e80f51d4d250e172870f2375128e36184a29283088413b493f9d762baa49dc93b0c4524f616a8b028f3310243cc493b892a399249cd0b3014924de15e82d5152924d68f586228d7b124c35e430d89da0c32499c49309d524c62498ffa925f0f0c958492d8c921b8a495cb0709f62baa494c55d2221249e15e8a9a8d931b143648ae6924b1d9c4524923871e4b2a490c5f119fe21ae0a985f10f122bb44d281530be21df43c3886b145a29ec490847d19863afc6174921a256247e2a58af490d7054c210886b007e10642f8878907b6068c46482550e7a0efc48f891125224c448638fb6923f4b9c187486b934a054c2f8878710d519866828f05064d04660e58fc704f61d448f3402180420464330491799262bb20a9cac70be2245c0d58ec302a523ae578837d1549047608e82a28ccf1fb4333415391d62692008c15321e2004248bc9a5122e2b1a31bc6490c6e167248ed2c719b510f61bb843c92370f247a0917092330f340c048998b22226235dc6bb093120fe39f8567070a20fa48ac78121e5224e205889292271f647cd490b88f244aa39bc5ed06fe1cda3d7c3d311a9088e2a687af044517c62f88af290331c5440c45f1934a1c7448583c9122a2bd41f682bd1522244c52480570fae209420a82d5059e2bbc53188eb0c8a466c5168ab71a3e0dbc05385f11549244e47582d5122524564d2891508aa245e16a8aee922b269415e8a908f6f1abc3db4913a4b22bba40fc53726911ede32e87b7103d1b2e2d586cb111a20f2488c741206121fe0e58f988c5b18b443f881e921f18346a6490d998a1b0c659490b8e3a2694563890b12022bbc516890d145a06745249265119a2bd2486d01314f5242e563871d134a2a44516890b033a292406292a515ea15cc66c490b934a21ae4358a90883b10740b34907894e4072482c38d263a0e8c70349018ce6127247cc8f91d9923f60818e9091f300547bd48f58efe484238ec71d0346269456382d515de0af4548925911d70b2453d471d95da068c4d28af311d61c74516921f15de404c8018a7a91d723ac38e48f190c223b63ec8fa3053b347c14e8a0c805f331c01748eb934a2a44952886b85822bba38ecaf515e628b42a58af10a660f5446a8ae110d6109438e486b90be218445887d91f4622048e2882f0fa62adc092886b1549239e212909a91c714d45aa451d8186147246fcfdd10c1231e1c488c6831307b40c448dd8ca2312a0c4c5a50186062246cc2b31521235e1f08022896310c43118d8c82d70f740e582e50961047608e816a91ab38847f885d091a704742f7834502d701ac0b545bf8aca05cc18785470fda16fc32d91a091a31d4c345c68b26f5233e2128d5e8f2f0154063872d8fb21e5a2e2c82510be229420a85c50e5a2722466c78302d91e5e1ea853b238a060408980310f2d0ce61fc873b02e23e7c45883390f99231e1eb82e51c1a22fa462c2e507164892460c3c911021f742c447d18a761f5c452891514191e6e36280551f9a4824456811302561eac0a98d1f0f361f4245fc7e3116a386495386e90286311a45ec0a70c6122ce2a28eb6803300646d748a98e1a311a453c67503751d562a285a10ea9228e053931a913f0f1c0a6855104e5223e170837316690cd63318334911712342b384ea907f10bc21881c7107e11ca38fc71f0e951d9e458876690f7153c63648738ac217340cb47678ece21be328928290db1dac0d7486b8d7e1cba432c5071ff506f607081bc90af1944070887686f314cc1bc882e907f20fc80e4855904632c241fc4910c4506de2a281b69077158c07d48398ac606da41bc77b02d920ce3c48cfe890b3e8c3ec91c5090a1f4a26fc55509bd20ae02b80949053000440bc4e9037a036c4f044c989923862402c5571145200e85a8cd90ca2489a3fdc5bf0ea91fd61d783a70045077e36381de885b3994941830d0926125432d842d0c451fce061846e8fd709bc3eac0c3031a1f9c45c91ed25051ef61e491708f77147c85647b98d023ba23dac5611ddd1ece1eb90a48f4f073c302824e8f471b4c2ce47998c32065a3b9cf2b0c751dbe12a83a305d609e46718fd28ecb072c930475b880643fa3a9c3d501751d1e31a859c8e570ddc1b98a9e8e4f2aac1b78acc8e47319c6388cb50d92332a180c403071a43fa152c3fb1c0e44140f683b30dd20c04152472187da0f246668533082a1c9c39689f3040103ee20083db0a8e03ea38ec533213615b238dc0dd054d1c6623e912a841b2a84514812f15a5072617f90a703910026004820c81f7002407d41b7801206da0dcc009037106ee00481ba875b00241d6432f80120cba0e3c009038d08be004822e835f00240d740238012008a377c0091749027e004809e8ddb002468046df801233a219ec00906790a1600482848dab002459346ad80124df2346c00923490e76004839c82af00240ab424b8012092a343c00917e119b600491728ccf0024890465b80123ffa31dc0091a710876004821c8c5f00248844623801247ba30cc00923c9183600491688bf7002481c45f78012) (q (ReplayFast.packedGroup 6 0x187630e85db0d361a0a177c3fb019e421430188cb0cb60bbc38382ed85da0daa453c895114e144c2498e64914f15747ed8895229521ce20081ba8f9f0e3c7fe47bf84b247ca3d3c401114d1d961fd89108d5b259408280fd1c8918ee4a288fd163101be4ee806f0c2b09541ec8569034613346e9815f02b233244b5452b83f217ba20bc2d305722a521ddc73d11650dc61a4898c86671c3417c4327943a29ac4ff8a60847316c497d4211a2d61f3c19341e18abe4902075c5b520e901be075852b13ba0f642b4821103c2434403092990f9e01bc1dd827680df018420c842107b223243fc82390f9e0bbc22e82770f3a0ecc03741e1842214ac868806103c21fe43e792368473018420c88c905de1fe43e7928309ce1efc13d421193ba14ac2b4841704220dc411c869f25050bbe0c782ee84731084746822a842308e420b90d113ba106421080eb0a561e04199821108ae398220bc0eb0aba14ac2b481e106e2191494188cb0cca19ac3568e8d092609ec464919283c3078411cd0d10ad21e3439e855d1b2e151c05f89690c46068a0f0c9dd0a561e040f0847d14cd078629589dd0efa2ca40f089c8846b124c8c242118aba117c933919083c34344075855d031e4a0c214876b126903ae2ae89dd0a56025c00081e10f0e184c07581a71b2e0c3c05f8fab097608d46dd40eb8a5618ec4ee81e10f0e03ac21080970aba1d94108823885df00541ec889524c6019c3d9928f21963cc211cd3170ae2217c4588a6714ae31cc53641e18ad214ac31d809701d61e34831856906e200040b9818f0c8a10dc27486230276144c0f0841721860bbc30a82388ecb033c2364713a4fa452a075c9dd0a56025c3be852b0c760ccc4ee87810c2603ac0d384211cc103ae295863b0666277421080eb0422280a199c0cf209503ae210818f01d60ccc10880cf1e7d0cce2b493170e2625c407f83328e2705cc00084e90a250cce4b88ef90666296a31fcdaf249e21ca31dc52b012e0aa44ee856913f514ae2b481a30ad243442958561031e1c4c31d81cd085b116421641cd80c2023c0e6803704f618fc4a1463b93ba1c4c868818f0ac215a4295806108324dac3d386090112158431d842d092a141c27590c90eca262c09d80cb13011e9e04781cd006e09ec350926122951c4e868818f13ba15a4464852b08324dac1ec871306c3192431d82eb240e48641b092a9234119260e6803704ee09ec1d9920706c21e340fa8649164d1c4e295856913ba4dac8688561031e090c0448b628487018404781cd006e09ec12187132192452a389ca131fc6452a1aac55d0f4e23240008355128514ae2b490d10e2614aa4a1d14b0e0e1c3c14247138346041e464848d031e041c290452ba1a227749b585690a550bc69ab8b1f2196417c2cb8fc705e114ae1ec88c9013e191446593330a560d540d187130c1228547fe8b1d0276105a389c51307b2027c32288cb119214ac1aa93330f4e0782295c09f0a56144c304833103620932295c895013e191499987a7119210641ec81e10a55181e249871283c303ac4b58371130208e409d80ca813f068c303809f03c1181e0f08513034605844b8878d0c9a1806999893a83c3068c591851316c1027e46481610ac21064075809f0c76125420b8e6509d604ec0f087071ffa089c4a1409f82c2158420c83d9002e073461d82450c02181c593809f122218dc8d592410f192c8e44a856116462d8e20c863b092a13ac8a4846c86ab019c0c7905f251e0d54350824c931f072c6828fc68a571e9c1b88e65131e14ac2ff8a1520bd2d8644a84e71a1e09342ee896e96bf00f45a3808e96ab12347324b4780c63bba5a1c013039a30ec9b68244966b15842974b338026073458f8c3b0bbe0912595c24d24ce25ba591c013039a2c8a593c3b304b20d94383859c835b124c0d64b2398760914300900e93f702fc05b89fa96431944238415b82b6105a58fd00f12dd06b638381ac92df09344b78244963b42cc04f4b1b89ce124c85e495f892a42cc295421192be08a41084b19928a3b22585c741129a232a54ec45f007a3faa52cc5db250529565728b0115524cec5184a19929a261a266d34b0999285603480610499284e0e68246941336bc0d147a18fc63e7c3ec8fa310be1e82503c18f0345280e59489c893f7068c20c887293e7072c8f38fc689f315a427c82c125b903fe85d8f3b10ed03e607c8e4501fe3a4207cc0f901ea390227cca8f09f22a32108c2111cc5272652b8223147109f613e85bd04ed26d67ab82131cf126c6488894c8a5714ac97583be931f124c975898da43216724c5c60522fd26261e783cd1685214e1ea88b510a622e24c3c3dd1f8126164d889b4930725a431749818aba25fe32d846c92fb01b401e80e492f702fc4b5497987ba43ba28cc5190ba125de33d81c7129a46ba4bac5470da925ce4ff84fb09fd25c638684e6925b0f8428f84930eb224b47fa496f8b6e182a262c2550989246e43088690f5a246a4b6c96d141510de05f9333086d03962ae842d0b9a0394237496d936e27c499d8a1892d7188c49c496982ea4b624b3c46d206a071a49cc939016e009a4b1ccfb13450cce7a983331ec125861f5910a92bf39ac1098f4c92b32564393895a92bb058c0ad802692b72af41be8a9c929f033c4a7493384fa09ec12b81d703aa) (ReplayFast.packedGroup 6 0x1ec24692af011e141c0988ffb02c222541c1847103fa19ac991408f93ba005403292af00de158403d917b07b20ffc2118173105a15a40478161135e4d942a5856d10c23e8c10c83f7102619441b8408f93ba005403292af00de45ec4d7936500f326ac8a1899c80cb087c03c807b091a277400a83d90aba01b4032850702623fec5a3846d0d3a19ac332842b251e167474c85a70e0e40342604065a4ee025c0e5838f0636023c032921d048d08de7d18236843f01e403d89dd002a01b410f850712f9087e1ff809703960e3c18d877302be023a03cc07b00de00544ee80790f0226bc8bd821f0453445c4c9421f80de00544ee936500f620b43c08079135e27142b6885f10c222c47d1823d0ca208241fc9215230108664f189e521ae2762104c9c11376435c4e141cd938a15b44d788610f8a3e8c4aa89f513ce435c4fb407980f608240b081310ad227741ec801500f615841048421039a36bc0b0806f105a1e044d7917b26ca1c4c1b386e90f8a01e44f189e50d8a27620e6c161026236bc0b08561039a0d52104c9dd002a01ec1ff82090422141c0988895243a2a72108c07b02e61482104c20900de277400a8781135e065c8bd88131cde1ba403d848d10ca19442b4856108e2063c8a5420993ba00549b5806f09da4d9407280891685041e8c0881301860a3203dc06f13ba01ec8bd81070f86252c17889af032e21bc409419787e60822083c569034615a403d82f113ba005403785610276258c4a581070c8624b40cb851304220584271421180de15a44ee801500f604ec4a5896305e2041c3218843032e144c4968561262a13820cbc3d907fe108c46491d10726058450482ed05de1aaa083c96d0dc2041c39540f79382450c4de407b832e2774037801512961e1c4a482f1138a15b442f88b100f603dc93d89af164208f207bc0f700da00520cbc9dd07fe15840b980f700f600543c3806f07b210844ca81970d42089c4658211262609b45d086dd24320efc249825709d624cc65f85cc8423277400a807b01ee10841ff8561042201b20cbc9dd08420ffc00a806d251215840cb821f043108468ee821081ef277400a878700de26ac4f786e100f60bc42b48421132a0c5c4b1813b01ee144c76d845d0452392a03dc07b20c508f640990b507ee26e207bc94b129226bc37089ab12c604ec4f78edb1dc61c9403cc7c500f2279203dc9dd002a0bc43c38569050a144c304823d08821584103868500de104413084c300f601b404482dd01ee4324238889512690b7600a8161085901ee37089ab12c604ec4f78ee305ba172c03d8800847b11044ee806f0986081c4a589490842091c0e589af0dc226ac4b1813b13de450c11e8ed6850b27743c3806f08420c5c0e5806d050a01944be808f063700e46828474850b01bc4ee8787062e01b4210831b13161a842ff8285092648ec4bc803720b6399218bc94b062d0c6e4a58421048e072c18bc6e11356258c09d89ef1dc10bc64ee92a50029090e21180ff0aba468c1a784ea802b01bc00a8999057626a211bcf271225087e6d7928d0c7d0866418879c802b01bc00a899484130fdc4ed40698caa1b0200ad0d113ba0f6400a931d0412225409880688427013c3f84209842615a44ee801500de027c868813b12c60824496855d07b24c7444a84eb24d64c5418d42138ad2277400a809f00de1cfc464929b09d204ec4b182098dc226ac083c9ef1dd501a600a8cff00de00044ee85691192027c27493650ad2144c034409f87b2248a034c9ab0dc2254200ac9dd0ad2434400a81a307b20fec1c680691192063c1b0406980d2068a00ac01521a227742b481a3013e414c04485612506188c8a491ea813f108494181b122920c7c1228003013d01a62108106802b43444ee856900d2082400a86b900020e34464809f89d2027a104c3d907f60e340c7810700c219240474107820e027a034d0d100d227742b4842120a649dc2b0824280d3000486889dd07b215a42108419166608240348d0f163e11942ef82f10f9e15840c7895f09d5082620c842100020824122824d12de1e340e585dd061e0c7c95a42098abe2caa0d3c22d04263d6a0bcc22d043e3d1207cc25503f62c2c10c406f81f201bc077906280df03e403784cd20c501be4ee80f90bde01bc18882370d590416331887281f317dc03789dd01f2041493d90d0820b025c0828429258104161ff8561032e21f431d40f9a0c617dc03789dd020a191446583d907fe108c2b0817301f23ef433586ab031e466417786032662260418b8493232609ea082c06f0bee04120aec6951ef904160d38441250605740bc89b5020a4a847349075041216dc72f417994ce11f47ab82c102f1069e20b8173000213a40d384f881f315840cb80f902b2057c4bd45f7a1a2277403785690bee068c941855d07b24c744918895026204ec21387a70bfa13ac7ed90a10196191499986228bfb125421486228bef43444ee806f0ad217f47de81a3140e15742fb914b0bc22c2a2fec5690002157403789dd1192197c1ec8cff124613e423e8a5489f315a428984f91ee917de2ae88c90cbe144c1ec931d112a229c3d3864b0c010dc635486a70b620dc48a542ed87b20ffc21193310d521a9c6ce85b10bfa0dc417685f686e31c1c38783708c0f181c273431783aa0c1c18b90c30c45)))) (q (q (ReplayFast.packedGroup 6 0x151c320901717162be457185390b822bb42fe91fb058517f69c48dae8b8313c42448f33116a211c25043e7837a2e2c0d24335837a03741ef80b115f90b0e4518630851303548a3426b8aba25a437640dd837a2e2c53e8aa71592069413581bd145e2be455c82e107ce05bc32083cb111e2b8c1618afd0e764cfc379883f104a0a2406e8409263e1f32161c779066a353428185e10ea909ae0de8b8b159229f413582c314c90e16376846884d706941358aa710862be2135c1bd15fa1de419a832f034a3534382860d0b820e120decaf7037a066441841bd837a29f212ec04b07b61cf427f82e507120a4c128825d04d506f6525883126be0ff441e88350e7a2ae457c8a2f0de60f4493a8e191d5a2d6457688b90fae1f9c953814511f60a0c07981bd15c614e42fe426b84d616b49184835906a2bf241ec831106a4d7c57e90f5058e299241aca4b106a20c44a4877d10ba2ae45718547037220f457c4949906a1ae44184835906a06924a2c43113a921b606f886c928703746c645258aca05cc06f85250a5d0046094801090db157c237429585ee158c2a38473008a19ec43681c70b420a54146493581c2484a138c2710b39203e31a86470c190e7e323897483b3203c1cf825103b124ce1d982e90435212e06d80268ea31d448f043698306212c1b4477784b248d2377c36f1fc107661f086ee827b101c816813d03b21dda496c25720ad06d624484f103bd06ce0d981b50f990c6e1fc831a92531b141e784e49243286c0a68a24923b1bec55e491587aa0f4c50f48b38caa22ca489c3cf07aa288a251c489094517d61f685f51e6523f63798ab6826319545074107820e04c45654107857e041a011c3df0045234e54086f114f522ce54b86f11521229e51986f114591ef658286f115e50dee50e837b14451dd698087bc83d30f540f442398ab21dfc2038dfb0eea17ec382870b0cc61aac11c859c82372cb408d489f83963f1c4f982411a09222e16489ae91134cfc527487d8f622ab23e0c6250f8121ce5668a8105622a5a270c78709c121964ff811090872b243d8801915d920fe1588a928e3742c432a871a907b0bd4576483195922bdc1658a7c905b0b0451e4821856a2a12400c2b115291fe61b78a248fe31bcc48e47cf81c21a1c23847b385aa29723d3c2d513411e6e5138ac5025e2a7a3b9c773151624dc4cc4773857e0b044cf4769833a29323b3c19d14a51d7616089ae8eaf0b4c535472b8226044211ec6c506fa08f2392c19b1499137e0a184de8cd32bcc310cb0924ea2afa1acc359239907262d781c88b7b14cc9a4432f8b1a0cba07bc73f07be444c3be8c8507123534310870b0c1a16b407b85bd23cd0cbe334832e8e43151436c92d28d13152c3eb87d90fbe22c443088af216a1a242b7471f87e21bd46d046498e760fdc3e288210dee1be4324471b8fce22e43b4471387164a7a185c567061619c406e871b06be2222377c27925fe1d72051c3dd222500be01780a304be3f9c44441d587b207541c488408dbb0f640ea83891d351ae63be87c28d430f5c0b48ced05ca0e2498e92b6855703840f682aa83af3e8c3ec924683ab072c39f83dd2226095c20382e502e648640eb81d50c1a055c8ba894f1111197e12d84fe868f0f7412a8be3068d19263cf883c8c871ea48fb463f988e0be4676806b21b6333a02dc05b0c2b03bc4698dd28107036c041810e8c071bc43e24601871203fa100c3c907da152c66687210b8a209c4588fa30e3e08022fed381015a10e22fbcfcd114a3e7c953879b19b116de61c8570858b0b1450e45a785962c0a152c38d05491586045810e8a4319446194513960626bc1668a848a0f0e3c97144ff8806429227cc681186513861ed92e307fa095442181370c86138478f823f0d5513863219186874b0e9488344c18abe245223ac0e11e1911961c4803e810f021c124445d993a4bd4631442d88fa13fc03e442b8ece1f5a20bc161188d0c362a683f5031a062c2b680c306190ffe54084fb14f10c360a1830c870b18143554383833229421b8ca4f09fa29120ecc5e3240104d636d813503b10cce200870d03c20ccc1c4813d0cf648021b0ca8d09fa2a5a1adca4d06ab15743e4433d8b5a478a18fc2b315090c6e1fb8a3c862f2a3c27d8a9685e30fc444f422b884208aa082c78102090bbe3d3909285db05cc41f423b89de08ea16ec3fb0f650b5e119835a851b1d041c2428587862622139c015124109b603087f884cb095404d424388060b5a11ec3c704c908de1f5827280830ebc020422987ba1bba10fc5450679086657f8d49160d084629983c90049082645a87e303fb42d490b8cd8839b16ec3554197857a34fa098c2b114fd041e15a8a7481ff0f7411b40f787be1b5c3ab409f857e28c2047ca8110ce29ca03dcfed14ea0acc545406f848e3664126401593ba185400a406582c21c3444540158ad2277400a807b011e04c403287c3013e20b4246806f255e03fc4cc89ad0a6603dc27689af1252264a07bc9af032e041c07b4131811e01944ee801500f601bc95789af026208a49b2413180de00544ee807b105a0194957808f135e45ec4e2848d07b215b442f886111623e8c11e820904320fe48c081cd01860fec98e82430519023e4ee8065011e1f0c2b0807b042204c444a846e811f01944ee80150ac2) (ReplayFast.packedGroup 6 0x2a5454b854b08fa288429a912b0ade29bc42f886104e622c43ec806d10ce0e64544818105ca0e240538e0d1b2e2a62123ca95152e266423e856701f62a64510897305da2a3a0edc59303b606640db41db805e06dc5438b8b153215a45c582470e3a15242998a971536210c51081db0c8a34948a1886115120e248374247971605cc54c8015152e2a6c48a854b082e2354547424187a619220edc999144244b453741b7805e18dc545402f836e06640178637153d06de017899b005e18dc0ed8a9f254a06da0edc02f0c6e090413981db13e245ec30189ec83b709cc0ed8aaf07ee091c62885351445091e63b827f1671076e139824703b509fe29a806c848300bc1208aaf1336152c5548a710e32288a120c02f0c6e0904123cb8b153d09064cd81730ad22abc5388a2303b6152c1fb871d225a105c4aa41e58a6601b20edcaab155e2ab40eac4f50de21fda0dbc2c1155101be126806300dd03de3ce81db1cc100ee123803b26b500de430823a805f00dc19b802f006e1b2c13f8991036e03dc0ea86dd048226b20dbc99122f609cc2a4801507ae159c2b48871133a12cc4d5856d10c23e8c21689ad036e1df428689231eb207944ca442d93fe0bb44d1427f805e1b2c13f8036857315246498b4f0ada218442382b91c1a2c147e18ae8857328cc7e18a2a84ff09fc2c9856701f60b04580427f85da1d1429982730a920054649856d10c21f647d1842d1a3e47143e98a0d014e049435f862504fe0ae4193442d8b2618b2017c0370b2600bc37a89a8805f1b2c01b802f0efa164c2168a83059a2c02216c2ed0dee10b41ff84fb0df645da10cc1d326c100be01b86cb0b260f5c2b3873f02e6140c6a686750dd217241b68389071e00bc27480fb0432252c37f89ab135a477c4c846ff939a0aec50242198ebe0b0437f821909f610b237fc2b31839172601b86cb07ae1034211442d885a2a0c51a85c9160110b637b842d0dfe1b0c4b9920308fa29fa37fca790df7404c572442d943e10b451846f795fe2a048098a32805f17842068173005d1bd615a89968dd728c48968a7e8d9700dc31b859312ae267a32ccacf158a29d461e8acc8caf13d4566462b8dea27e2036c4f500d900de31b80370c56066451346498a962352315c0370c6e289c3158991171618b61608a308c5705cc51b854b0c56005450f8a33146a0f4c20b88d5145518ae5198a35114e20f43fb44b18de21bec4fa448b957a27fc55a4327864e29a201bc34b006d10ae4418ab0822b05cc2b2883f270500de01b842b022a26bc1608b02822b14d41fb81150916324c40987c50caa12c41398c208a27204c3e2865509631bc457f448b822a0fdc29a848b0db22174187886b23fe204c3e286550de230aa245c49b07ee152c39d853502de17c428988130f8a15b432b86590caa1bc437b88611f4633441ea80750e9611ac365411587ee152c29a81151926122a08ac1150aca05cc39e901d092212c208ac3f70a9614d42f885131026045489686551421144e2f884f3119e14d4628842515b110ae0b98417002a10ac28945c988fa1bfc89c442b802a14d41fb842b07fe204c32a8a7e88570fdc2a58535091610ac4a5448ba25a204c32a89a888570fdc2a5842a882f13a42128000806f00dc29a8417091617c42e4854916120f543158d2510c21f647d18d1f0e9a029c312902f15d6235458340378aca05cc2df80368b930fdc39d86850a6a05bc2f885c907aa18ac69288130f8a01d443086570cb21bdc316462b88c2324a2e4c5f10a6a17243e286f11609172627a8b04891715940b98261006e17c42a4848b161217244b284ef15d517261e885350a8617f469288610fb23e8c9c085c90e9917f6279842515bd122e0b9856504c200dc2f884610916324c08ac3f70e76094c1e8853502de349440987c500ea217c43088690cae1bec31587cd0fb211ac324811502fd122e2f885492446253a230c1730aca10fe41f846c882f159431b8173002a00dc4a8895f087e0ffc54285350a961f148a186e908c20f5446a8c05082e302a230cc0f082e302221fc95f02e615944a88015006e10fc58489af25da2baa21fc25307a2130c29a816f0e76152c1fb895510261f148a1856d225a195c375885f10c21f343ec818102fe02a42fe879f1016118421f848b11aa26b24afc95f160d259689689ae92bf05cc2b28951002a0fdc540854b12aa44b44d549558a96252c215c42b2271254641f92828c5b3e8c235874b0b5618b24a7d12d1359180e27a860292930afc55448a3853e007a2ebc3df0bad210e27a8a90907f0a34217865a907b13d4516483586ee2aea19bc567066d20c60e5801e8eab037c86846d78596287a330c73f0a86149212bc257014918de1a5857a8bfb05bc08a87cd0e761ce458445d78db22174964879280db1bc473740378a8e0f7c916931b259201b4333803721cd1126746801e87cf19c435442e79c4a0a344a64259a1aa40ba0fbcf271c4904667398449264102061f081cb071e046433080b903ee0b9c04041f7871e04640e58ef50bae1b4436b82590b3a04348028f8a810304e480b86d902323bd42d482e9010218dc0fb8f8a838b0f8436c90170646189402581c4866b038434382a681bb0374161c0bd1b2d06f605e8d7081bb06f45c58ac907ce0cd451783ed037a03741ef92c90d7e)) (q (ReplayFast.packedGroup 6 0xcf408d83248b1f19f43848d088ad712f4179801b0a3f0384868439f8b1a163c1cf45079192105a27fc4cf1d15138e24590d083eb0a9c151867f0cf20ecc0fa44bd83a6418a245c55d1305064e0c98b7688570b9427f800306450fee001924487df4ba443043278a3e11a218acf8f099e3c0a0bcc1790c65069e0d392a0857315b442f886111621f643b08e3e853b00f47bd428f88562b4212fd0bf123a2c1a0fac7510da907561e8853502fd074e179801b01de0bcc00d92951ba5074659681350f4503ee39e80fa838b07449598d0483731cfc39e878c823b0ecc08e414b90c23e8c19341478c0e138a09fc3d70a0d04e612a83dd233d03ee2a38524808b45dc5194021a4ea2aca00dc24701f615240a4802f03720fec1728389008a006c3e1878700420fd409c849b0102217c4308f9f027e1f640c59137121228dc584814b028e044209cc1f510be218409f8648810308cc12f4021949e29440ea8a52803715a400d878d0f85007627a80c68037130c2b4801d00360e2417283fb0389007626183fb0712074c33a83f50a92324c19980c3003a217c11d8d251455007639e838905ca0fec1eb84c31f3e062c0a18729188e179425e909f0e221cbc1918b2d0b3600748d8813924da0a3c01080810eb1074e172856b03a6217c37a8a37132249cc51841d39f3e04fc90289ae808b00bc07d824703721ae40a48233053a01140e987e104bd08ce29985c883a7052407d8247037200bc35c829d07ea1b7489b404587ea0e2417283d70986324c5a791272302050c0618729188e41e4092801d05720a3c35f832303a6011430641e594a2383450d41b9848e03ec0a4802f046606e40f283f50c4214cc245849b0bae49d40a68315160d07965278a4114a2294c1f781e4837306e4261871502d215a440687870a1a324c78084cf1f1106e633a81b90a6a1bdc27a86fb957a49d458346f787ea15242b6912710be05344588abb24ba2b0233aca4d149e294c50d84f50ce91bd62a484c30a6a34942b78ebf08fa12ca2b5ca4d149e264c529847d09ea472492e4233848e20ec07d8149005e0a741fa848b0936175c858814d1f3e217c119825f0a2e14cc2b5871f1609175e4748abd157e289427a85330c6d122e2618c9303ea2d3c8938861124205347d1848b157d0a762a48a4f0bae294450d8f2307aa218446a87d91f460a74523425f8a92130c473856c84671524758856f0a662c120fac23b0a92130c649856d0a662ba20f9c0db01ae10c401340a18e7e158c297401b87120b942a183d70e7a405c36c82f725a6189431a872f0646028439490db0036097c02582dc81430fec1eb81f3046607d42ce91c7198e068c050918b021d1b2e29a86a18a6228aa2e4c535146906e651b8a310e36289207dc02f048e03ec3508a4917164a9437a854d0b9206e42b6885f10c21f647d18af30d96347c50687d3014e1894486921b0f911bd607d8a2c8d9706e447690728d43052401780fb0d422bbc3658a490dea17240dc806915e91bd62e483f50372460436ec0c30ac611ba365c2c304e51a860a480fb14f60ad457741b98ad2239c48b41059f46082207dc1b90d42091c07d814907ea04141de85d117162d3c2ae854d0ada217c43087c90c933e8c5848aeb146e27fc58341058f02157c6db81050b2718f42da86aa81f7052407d83bd07ea164c2e8c54d0c9224aa2c9c59306670fd42a6818d23021f9c29a853111722d4485c8b4c81f70fd42a681bd066603ec27690d12506030c0c687e31f3e3e8c2e883ff017a25dc38189308ba301f43e88a3081f7157407d81bd169e1742199c1bd0aba03ec1fa854d21a2030c0c68f9f10be0ccc57446c18d1205fa350c02f20c519263ea90d08ba346042c9c0c321a10cce2e88b048373091c0a4802f0372164c1994371a61e10941b8459383724a941de8a53261e2e2c2eb864886672e2c0a4802f0ad24a942ae88c912a2164c98783331726192643786c0866700bc2ae8b8b254a15a400a88c912a2090651d8a51148e0904529427f87ae09fa0dcd063149a19240dc85d71436293c51d8a51017a34bc350841714724c3c52380690d8627fc52988ab06661ea492f8a408d430e3c44f41bd8e7e205a0dcc5470c9206e40de8b72837319242a381b90e7a1574868896901b6035c376802708d210c4326930f161a2dd433ac53500d1192615a8a4c8c6f0f542a69181224e15b47f980b08c5b0f543d046038ca23ef22ebc5330a6a2c522e4c53311c5164e2998531170904c631483d30261088e23e8222885b20f45a940c78a6a0fd42a69127230215b402a80c710c23e8c21643bd882e0ef440b442d908a1cb21b0c5350a622d3218bc6910d2e283a058c0550e5605fa054c0b10bad00461e89381015205fc018801082932a1c0178a97147a052454d831b144214d40368a910b26251c90b9180829305241b08425062d05265108535005e28f42a68a97048e0f5c2b6886102922a2417283891c1a2a643be929b1f4221743fe86a10859052629a802f147a15342b688611f461f6442f8f9f11c20fc4858912723022a440a281490abe03ec4328a988b270d8488b83168acf11dc2f58f72885b203c623427f871e4aaa123c02f212106de1ef922c805f18dc01781b703322a2a0dbc02f036e2a1a0edc3d9263906de0db81db005e091c1eb89991536) (q (ReplayFast.packedGroup 6 0xf24299854d03e21a2c05d40f7840e03da195c54307090c7629b84a2862f1a143b942d987861bba15cc4491a7906362a1818c827302e409c428181b6434213fc595065d09c60b984c480370bcc00d4257816e095a059c0b312590626205818884bb14d44684241879217120e4c56312cd00d601a81c8845f24a40f0ce850bed04b603e81e1015904a62a688530c5a0f5429880d31e5a1a2466c92a7025204b421c8d1e84330f3410c422d98d6140463442198a6204bc10a41e183c2229210ac54d07de15b2012c54b004908062a484f506e904160828eba83eb186c32e8809110d07c6299831683bf187c11d402587da00920eac6410ef21a9a089c8b50fc621840ef856c815b153429a856d00d2217c7cf92a710c21f6429a83d103aa4e04056811303673e7c0b881338e760fe40d9813283cb0e9c146842f038d07867cf88b103bf132495341d7814e24620e9c7b1038a2cf20e8d2f50fb2218427d851903bd071644187dd125d06e62798ac683271b0c272418d82ea1244050417d88fa2d720bcc0c5239d051645288ad1f3e1eac0a2414b8fb204fa0a2c18b027f3e7c39c8171031a06cc05841358c4a012c8c24133a54e10e466c411b8ae215b423e83608223129c8c240b582ee197a054c31d0501024e57888fd15e9004605a801105e6006c0e9856907ba09541fe803f034602f4697894080ab29242798a448023004408888e70222004404982f30036109421780551ada19c42af903b0e061c2411781e7247d0156049801109da0444212856901520154119811b09fa2b0c1008adc80ab0444008809305e6006c02a84c111cd01560498111002213b402a8b0711ce046e2b480a9160a14cc0e98a4f0a86123410481e9146501560e9809300220dc427e82f300360ff41eb8569022202a42128d6d15ba015455982e5118a22fc69e81d71451015629988ef09360bcc00d80551451044604982f30036224c00881d3261e324c08d892a80ab0f543798b5921da3ab43eb80b0802315a40e981a501260bcc00d8055002209fc3c0813f112e18f40888425203504463c083e680ab15a40e981a5026615a404980110152126c1798145022219a429980550df62bc2088c569015204445828b070a6604d20a2c23307120b94179801b07ae15342b6885f10c24c0c5848e0d146d04462b480a9046615a4054849b05e601562a6856d10c21f649b39127230201540a59143028a2c244848111146d052e4748abf0c6e2892099c5690126004405481d305e6006c52781331126294a09fc671098209fc26e8781112e1a8c21291bd203504ce0e98a510a66152c8a180b50ada29041eb886105ca0e240f240a987be2e2c054401181261a140e982f300360a0c099801111262d3c09f8b8902e215b40a588610e760fe47d188131cde173c3de88d307a601d43a5846b0c4e16ac3db401181260bcc00d8893098604cc5a781d305e6006c09f854d0ada21847d1814b02f219645a7854d0ada217c7cf92a719b201541fc88610fb22cbc012895306da4c0c00841798266074c09f854d02962d3c09a414b960e2c2454287af15d504d61798135003504fe1208a4e826b15342b6885f11623e7c1fe86b50a2a0a6c14c88768023289455a88e9002229ca099c093171602d208dc3f90ba10356339928281a714cc1ea86c0816b074c84840938126074c179801b0ad202d40d2813f01a6184c06a9317086234f40bc8f1903250356179801b012615a40e984bd034a04fc069861301e60a0c2b585111f06035473e810b021a34f403f8ea91eea1a6416c40d5845a297c2298f7481a7109405ac09305e6006c0e98569016a069420183d70712108a05ac56903a6069425e82f3003613e42b58093192615a428681d3097a0bcc00d83d7027e034c07084710cfe035405a80eb1f0503565c48c93169e052c2b640d3812612f4179801b0a8e1d641cf86d10f9d02d610a822d1eb2402c73e4093897a024c2b481b903a60bcc00d81a5023602d406a88e701a50356172842107fa0f5c06a81ed04861c4c2d2821906b2036606c89e081ab0b941fe83d7014a3cdc2e4876b0e0a1c2c82386ed015e009c09a80d081a715a4179801b097a024c0e981a5023602d4172842107fa0f5c3c68b89202e1b6417b87210c4a3e1419581ed04861c4c09280d31cb6093415386e91fc6050c2b08651014e035491281330a2e14d45ab8b3109a2368442683990ffe0972099c56d224e21841cc87d90ffe05fc12e8b3081ab2e2406a81330a2e14d42688b13162e213c45b885a826715b442f886111621f643b0817d162d03565c48b0f16de14d41e882b8816b0b9421083fd07ae029409981e11152163c33b81d112b9029612d80d5016a029208dc4bd0126074c179801b0ad206941eb83fd084215ac27c81b90f1a1c5417b811b26ba07c4390413383721e3480b86d90c4a012c08d8b2d064a0efc099825b004e0364868411ba02e189402582f7076624cc06a80d91289024e25e82f3003613e42b584bd03a60bcc00d85690f261e341eb83fd0842151c070811b0bae0a4c04981ed04861c4c84f81c520b63e1208dc0e1073e151c38a81f503e2165c2cd811a83e30cd434381f104e107d60fa847105361a1c75e8cc68baf0b941eb92d30da2172438881fb0e5233b495b45c985ca0f5c31f433d99da333a08dc5ad05d2) (ReplayFast.packedGroup 6 0x157486889690186035c013833319b21f9c21488b921724b721c1caef15c22a9463992ad25e90de629a83791552132455143798a6a0fd4036825315cd0dc6831801d06e22c2483181d504d6007457a4371803a2c0c58482c310410d76831835d03aa0d8651a826b14590d768318a31146a0b0c15a8a1e8447088c51f41df948e077c51f41138a9a044a1acc01d09a10c3695f88768607007429a853116a10a5600e8a52850b007451b40698a66195403484c71735090603689aa803f2a6c00ec011003e0074919802e803b0a1427c801f02920e1400e83030a9a0fa414a801f1556147412043038606007c556430387060a56008829509f2007c554801d003e0b544cd401d803a007c54f42958036007c0a48949003e007400d8a9e84a713bc10c4223a676291a00fc223061a007c1618a81003a2b3415884f9152d00de3ec80368447094c1118661061909ee3ec8919014e365a111c253061a0ecc11181d110da2b82111c86d1459079651881d115c906362b1818d044607cc0f28472844706340f98294837729d48968a26803f0d74186836106e2007c5788a33267606f4573401f861a0d741b08371044602f41e78533003a15a436290d707220d641be840f11560f941cd8811060606fc00f827b0f2a192c31c81bb1492243c55b437187660dc21b0c01d159a289c1bc933b158e06f45624285803a339a111c22309f20c32111c01d0446289c5108a3306c228d2111c253003a0a1418683b306ba13ec439873902de435c45288af0f5a14041118a748a03336c2cc44fba676007427d8501047a0fa41f38065151d1406573806515e113ee5628065158d0d76129830d0cc2166a186c01d13b9094e00e909084472a2c1298ab0803b47f400e41d784aa0f647f78d2f1361007641d801d0332075c00a801d04460c3401782c107cd0c3600e802f03ae00542ca85f08447075c00a85f1003a00bc9528501160100762b48223003a0524510933b151e068c0eb873f017a34bc0a484e907cd00762b4926f06ba088c00d81d70466007413980bd1a5e0c345118a3f11ca2a9455580c709f6105c551430d861a28cc578933b082e2b9a186c73f21ae22944568f9f10460c342d284e914910c362a6856f0ada11dc288830d1925144639f84e907bf109456a401d87be288c51f88e5003a2aaa1aec2230036075c952873f155228c44d4933b017a2b946978aff06f213a457742238466006c0eb92a508022c0454c8a51155a088c4d680bd1a5e158c2b4859b160a105c21282e71e4a2b7428892670acd075e0eb92a506ba160c54a8a2114de404c0cc89988b07075c017835d0b06287c99d82ed14f1160e0eb802f06ba0ad49528a7f1462160c0cc89a88b074a9490186c515fd0d760eb92a516022a0c16681991359075e952835d03ae052454a8a21153229bc1f38583267626640de8a8e86bb00445278a3f14a228ec5268a1b0b4a0de48098a49037a264a0ebc233002215341fa81d712260d745118a7115562aa442288d502890d7600881d7122616ac53f8a1f15020d7499d8379132e29e40de8a7a8b57153415a8aff146223541bc86c515ca2bbc90181bd1351075e119856300222c04556859b044626b40c681bd03e6075c23945a5949e286c0e88a468b3728d458281d115d1075e1198a3515e62c140e88f2315d2218412c87d903ad16564d683791355163e51a8379146512f625e899a8a93152448f4581a57e199a2b5d10f25ea307a2b0c7d91231094e12985808abf18ac50b41cd8c0a073228cc0d10d4e16c4354407f821601fa28bc12f14c109ae2a3873d26360a0413540f181c203c228ac5250349137657f81b515c9114e1d1937687df16cc35343b3866e00441d98337005e004451180fb155a0754554854909f24e0c557865107da09742c28697116a3e8c2de43b383322a7a19bc33706f21d140ef8246866f0cdc1d943e3817a19341f08fd28767066407d81d50ad21e4c1d98ace87072e2c98c909083ab07545c58233070600445118aad122600442a483e315550e0e0ea92a507de07545c58b0903aa2e2c1198b0500da0fe41c143ef83aa2e2c1efc1df06f2091e5198ae711e20202100c4f515550756100801107be2abc54f8549144614d41e382470ce207545558aad07c7235479188f115450f7e0088201153e0fb4511853509b90dc61ef837103be0de45738a4f123602021b8cb0514a20fac1b843df943628d41f18a32840315a40d2915504010ece26884c307660fb43d88b0506ea020428a43b3946e1ec4519420187664c6414284c307ce0fbc98c823307be080411d808115cd0ece26183b30a32145c15884528a332b345138ad10cae1bc429a87c48a2f15a41f485170f620b0c5198b050f22180c1e04517946e0dc4583445388a629d228ac2f30ad21b84649850d0d923e1a280c37915fd13960f08af089bb01b455544d196120de458344c989de01a2262c2cb14e113060ef8ae4894701b4527409f813e2882229ca7b150a1ec454043ef959e0de456643e795222a641bc8a9687bf0f7c1008a3287bf21a43d683e906ea442c58243b395220e7e5458a9b0f622a5a1ccc4f514650e1600d802f147d09068ed824086eb0f34430915f10d108061f4820086e30f3429a82008297052c413436187d20d668858fb321ad0cbe3228e25114507c6059884a8177))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc375847d013e141c53d409f8236027a0cbc54b0ada217c00782830366046c4c940c193ba0f6c0078991018213843c38a1f263a0b1208dc8c3001d03064c880c7001e28cc518847d0ae2217c45880c1145a4d2c83140c188fa003c060885b05a6286c3288a1d03da03bc15340c7850a046c4ee80c7003a09cc692825f15822c1c431830f06e6190a08dc28513ba02dc063c535003a26bc5428b8b0b6e11f458140b7801e15a404dc73d0c9a00de05b81a28037006c5a7800f006e152c2b6886110d21f643d6809b079a246475292f5014e031c4b180751e82409c312831914f23fbc3cd409b803600dc04d8a2a816f05cc201825507b23fbc1df80bf016e0bac30c852b004d026e5a7854b0ada21843ec820f018d00de00d828502fa07943ef88af003a24fc584401b806e152c04d801b03be1a8401b809b0036152c0ef8a25228628ca00dc11b038a074c00d8ab48237046c00d8d2510be22c44418ab48237152c08d885f1162220c512411b84762d044d98b8b0235026e01b854b0136065c0efc2730a6a15b443087d91d4a4bd44b1912d14f1065e04d8037132227745c58273032d026e2bd809a804b0fb41e1800f0d4a009440986e906da0dec328875a8137130c01b854b03be006c4d18ac5225a026c53c41df93ba130c04d8b8b006e26440cbc54b0dd60b3450f409b801e00742b48255061e44fc948809b213e0e34503910482fb00740cb403793ba2e2c0ef87d910c215c40be8037003a282c0e88a1682fb00740be89b683bf077c14281e584e60c0c00e856b135d077e00e8a37032f006c57541498c2a09c2089c01105aa2aa204fca3b01822a02036c38d23f101a656e80bb15b100be1658a76803f0ef4579401984d606aa007c019001e05cc036801f082e2a4200fc00f003200bc261806907ce2e2c00f406d803e0064007802f029201b45108a8f26762e2c54c406d803201b40798273022501a6007802f003200741cf401f803e152c0078019005e027c0cc8069032e09cc00a814909560f9a0cbca6f152a1c6451041498032003c0178a2100362a3a034c00f033201a204fc019013e2a5416a8a8a822729bc1648a8a813f0064007806d07662662036c019001e01a406f90d1152101a600c899880b32a0c4858adc803301a40798019003e0fdc007802f02e6016404f8417022601b4040cb8b0be101b629a806d171602044788b04822728b45c5858e813f03cc04f811304e62e2c2cd86c92676480c53c41138a6a01b400d8ae6813f28ac519853122ee01b4107881304e628b42cd865106190166034801f07ee003c0178173013e016429a8c5115fe105c0368aee80b3003c017801f00d2027c0b98a31146631cc23e841711720164516409f813e1b2c62840c7946a4bd4574409f83ca2bfa034c019003e0fdc007802f02e606648bd8069082e09044d2406993220f348bd82f312c6268c0bf933b0fae26b44588c73171626a200cc5692496007c1fb800f005e05cc00c8069066e4e0c3288585116a3e8c75d80c70782027c08a8a2a818f2b1c20b8ac480d3003c017801f00320fdc0b98991133e4cec1ba82251346105c4674019803e0fdc2a5800f005e15a403483c3057e031c19b93830ca2161463688b506fa0dbc3ec801906c2045497a8ae680332bbc00c8aba818f003c15f89ad135216fc0cb4069805e267c19b80df21a22b1a01bc01d125615c423e8cbd16ba0744669401f803a007c51b801d001e00bc99d8aeb0e8a05cc268841715e9007e007802f02e60074584873d00d200dc568801f150a0b244d7833709d22bd201bc069003a2c2439e8a37001e05cc5c58b03018e2a1401b801d0e3213a42a440c7801e066400e8b09160e28dc29a800f005e09cc791827b10c101a600e8a37001e00bc57581d1160d00de0cc89ae803f003c00e856919fe16fc3c9401b806e4bd2007c00f147a007c0079063003601a450d8535018e04161de8a48818f0fdc2514069947e0fdc2a58a4700d229440ef8ebb124a2922034ca47147e286c97a87d70fb222c44308c73047629341358a48803f0a54007d063001e007c0638a2100d214cc07983bd020a2a4454a812d022629bc7d181f6820b07545488149077a082430b8a8e818f007c00790631532288403480f305860ef45378a9103aa2a5405684f3084a2a32034c149151e094c97a8a9106aa1f5a00fc01f001f418c19980c7001e006c03483bd020a075447b84e51549041624d85330e8a0fd4082806d048d0416299838480d3153400d806903aa04145518aa510a618b40fe410583aa4cec0824069803603cc0348aa9154623940944069a67601a4082c8f303c22b9a007c0c70666418c00d800f03aa0dc40828379877a28b21b8c01b1445003e2998a2306e228c4007842508ee28a21b8c069020b28ac0828a2c80d301a426040c78666418c00d80c703aa0a1400e8aaf15ea4cec1de8aea818f0ccc831801b050a03cc00e8aaf1606242499d80c715d617f41aec42510522bd2199d06306ba0dc4199837903aa0e0c579911710510e0e0ea8b8b058609ac53d82b1158d0de6831835d06e20ccc00d81d5070609ac5708aa503a22bc2199c33306f214d41de838595de003c23b83de86f3130c212909b07ea14d4289433380360de4199838395e62ba4556933d04110cce2a3873d003600742b483830502) (ReplayFast.packedGroup 6 0x1f6455088610ce610949418ce1154500c64ee801b04e600940188201013d00c600d89dd002a003c2708aac802b006c5548031004a0054022801b202629c2018c01f004a005402289dd0062126c139805b013d011600d84bc8063006c007801f0a9600543a28533004a015402289eb18d200c4116847d00b2300a02ac025002a14cc00f854b003615b443087d9238a015404f8963225a29c202ac01b097a044c54f4045803613bc1398aa9097a1c64538403193d6315c16a8c68802b009429a801f0a96006c0078aa9155a12f423e871905aa29c454f80151892052451f40258036288a00ec01d155d007e00e8aaf003700c400d8475001d006e022801f0062009400d8075084a0ef4007801d0a92023c02a84f315de11dc148875304ba29ec31280790371015604780f3001e2b6456a83b300aa01a40968ac324ca29da047c01d271501d6022801f267600c40078ae500ea147c570407580620074022801f26762bac079800f0766088c069812d01761e6c9328a78803f00c4012801b00ea023c56e84f3003d023e2128075801e147c911404580360114018405b89e614d42a5800f00b6109456c82d508fa0164561405b898614d42a5800f0ad22b9416a847d19220166171856e8063009400d84ed001e01d429a80310a96016402d82730be2023c2a1848d160a10940f4936510c215bc23c847d01aa3292047c00f12960ffc89c855d21a21f5c3e480ef261d016e26188e71925016603a80310a96074427a84fd04e6016c02c84250d8a4d949018a7680b326b4212805880b7166c4d18a790d92480a012c01b004a016c1de80250036426c212805b801e147c6494045808a0e641bc4025804a006c02d8b8b0e7a01d429a80310a96023c13980c70a8e13b4007801d0aba138c94190d112d2004c33f80ef02ca051a047c01d098613d412f84b31d7e2af423e88da80eb011451984fd011d016e0128b8b0e7a006c02d854b00ea09cc0608547018e02dc2a5800f12960ffc89c871926960d6c3eb40c7934a3afc38c91fe818301d439e801b008a151421680b7891a418c0b98b34811f1094514407580b6152c012801b001e15a426184f509663afc519871901362a0202dc01b0063007449584251ad900964ee85470e7a15a428a401b80b614d403a854b0ada21843ec92f510be22c41e6816f0e7600c4012801b001e023c05b83f305c2204c3e6865104a2104c06040b783322902047c05b0a6a01d42a5856d10d21eb4012808f228624bc566408f9562256465d405b8062006c02d801b004a00c403a808f0a96031c1f98a35016e289a063c54b167e2cec1f680b78ff20842047c5470e7a149450d4075850a023c00d801d16124cec03a835d15d5023e00d80310a8e1cf400e852514a500c6012801b01e600c404780b701e6023c1fc854d001e28941198a350ada204c8c083cf10be254c32880c30672289c128889a811f15340b8800f050614d41e682150ada04ac093885f10c2023c2b040b7803600c4012800f07c6289450f83cb016e289c1fe8f43146502de93a8a2d001e0f8c50f83cb0a9a254c1de8155145500c6012801b0a9a03cc0078283003a0a1429a83cd042a15b4095812710c224249b387d92302449c21c8918804b006c007828301e600c42a5802502de14d41e6856d10be21843ec891925ea3a940958127011e22c405b81990183291c52781050a42216a05bc00f0506006c07980310a9600940b78535079a15b442f88610fb22464752812b024e023c43487ad016e0cdc5ee8ac711d632ea05bc8891485023e7cf813280f302f47f74025806201e400d8031004a28ac1bc800f07c6287c0ea83b31462286c0478a2721ea0b1c50e408f83aa28c400783e30dad0096018854b0036003c2988155004a218c51387a9171628c451986c70e6e287487a805b8332286a018c01b050a016c018801d16120d7403ac535001e00740ea8d2507662c0c4308a530fb23e8c48d8919141a211456880a70c4a3fbc5424031850a00c400d405b80b6006c1428031003a0d7202dc01b050a003c1f185351a4a21843ec8919014e007454284c3001e0384087826310a201fa018c00f02fa00745758af504322f74529401b803601d4047854b00b614d42b688611f4600c405b809f105e03044d540b78a9614d42b6885f116226b455f912d110609cc54140318a9614d42b6886110d21eb442f88b1003a00c405b8f41197606ec1478272816f2b3c55f836f197501e62a58a350a6601e2047c01b050a02dc04740758036277403a805a813f003c13983d911be349203ac3cd0a6a003c04f80b70a9601d42b6862510c21f647d18919105e029c4d58fef018344b454040b786b209cc00e89af160e4bbc542409f8a6a003c201808f0a9615b442f886111621f6448c89ad160a029c0558a8304e6075c42d81fb11b9023e00e8b0880b7016c29982850a9601e62b688611f4620bc519405b803628d201bc03701de17ba01bc25507b21d940fd894d119600da00dc0c70a96006c4ee805b0a6a15b442f886111621f6448c80a700f244b4047800f0c9a3fba02dc09f00b6152c5128a3310ce2e2c45c88550dd5016e00783fd0ad2005412a88c900b6068a04fd17b130900c64cf892f1339006e063854b003627740608535079a15b443087d912323a940188127032e2e2c2a5912d0ad2)) (q (ReplayFast.packedGroup 6 0x9c1418f2b028902a60ee81ed03f20344092819f001e1f0c1c483d708ca100c3b5829b049a1afc4e986b1005204a41a1878d0456174c086803908a202a4026814b2412287a126c1f905ca0c8c66a842a83bb03440cf800f03321f0c1c482e507ae1194201929f050a0a643b5825b1dda396c67683230f1a1dac34f8711049a16440ee425b8ed6100c94f800f05ca1c1c26d878d0ba61a7c153810b00720a8c12d895c854f117c2e1938685330b941c4819901a2011c142c5e10e1e411c86d40d183320e241eb846508060a6406885e10bca0a9c08585dd05ad03461eb82e505320e2419286b125a20a140cf800f080603440f3835d01b24c3216bc2e50e1e179494f824d06790a661eb838910820a1417c8c4703f207ec8e382dd0536011e0cf800f05ca0e2482383d708ca011c1428841064a0d748e382f906020b7416b82db0532043a023c2e50712411c0cc84030512436c023895c825304a4904810485cf11d4173435d85ca100c1428841064a4b4483c91c70da60342173c38905ca381c0cf8191058e04b212bc0110195082697a820882bf00640a941599a363baa069c49d0031030606080d307ee031a060c3ed07d2030206fcfcd02c9006600c80df02e6056420b821082b34cec0be41158c7a25fa06fc2e703a500660be80df022a00641ec8dd301de0954266815902be095c6648026803305ec173817300324a6c18783bb227e161c341928281bf08b40bd81730e7a151c8da848705ce037c20b81d3042214e46fb812f0fb621240b286c7094900665c58018822b492c06fc35b02f603540cc81df01be36bc17381d3002205f40d98191022a0dbc1708e9d04210d6e00780d48667003c19042e78eaa0c820f5c6470e8d04e600881aa81730e2c241401180220664199401184a205cc27c835b0aca0d7464b867f02fa14ec00882e70167074c99d82108023374c204825503d601ac0598173002204e41ee80b906da0fec013435d845a0b2c1adc19903bd0946007817a8023374c204825503d601ac059813900220eb405382510c610d6632a90b917363a7c3cb88b4831306242228e7a868f0014645934d1cc5062622181198232112c990417f9ef63eac25f4023868e06440118b030de23ab4061909c80470d1c518817f024a0f1c01184410986143c2ac855107d6104457284dd0a7e0bd4554857f0bf22aec5808e2125ee22941b683811f3e299c0c48483063b041c54a402394620d1c56c8ae5078e15441f582f50a7206d455d8aa9080e008c5808e2125ee229445683811f3e1eac533911526e6022c4e8417f878e2b9426e82f509e214e45548abb02fe101c3ed802310920c74580435587da17021a3c72503210ce637883ed18dd0cde3c186fc8667077c15f822482af055c996802683a3089415a822c8267066c0aa409f8a12027a095c13303820742078c0f1025618a425f81288643007406a430d80ae1f5a185d2bd1d990c0e2c68bda85c705d406c862f00260a42162c04b034e299c14ac6951c290a4605791c7051f0ee41d3804b0c4a36ca142c3b700060c82141c14b0d8604ca123c16509e2084210bc21704e6077c1b6816506fa074c0be8247034a003c0bd827b045a0a0c0c887d111620a141588224850b0a141858bdd032e3ccc0dc428587d20fb4112830b032d0a0e007817b04f60b2c116427b817a227a139c1df02ca03541be826b803a074a05cc3dd077e275423f80b904d509c629d892884d70e8c9434263853e4c9a06ec45b20f5003e00780dc84bb003c39141c3801e070a129c00f18450506007814084a3003c6464247801e47ea120c00f1781085e00782168477003c5c84233801e30d2118c00f149508b60078a7c844b003c5494223801e120210cc00f18f108560078b828423003c571420f801e32d2104c00f196d08060078cb883fb003c5c341f7801e32520fac00f162107a60078b7c83cb003c5c641df801e2b220eac00f1931074e0078aa683a3003c63841c5801e31d20ddc00f11f506e60078aec8367003c55c4197801e2bf20c8c00f15ed05f60078a2e82f7003c57d4165801e2be20aac00f15ad052e0078c268293003c5b84147801e30320a2c00f183504ce0078c24825b003c532412b801e2e72094c00f17dd049e0078b448237003c5a54113801e2d6a082c00f164903c60078bea81ab003c4d340d3801e30fa065c00f171d031e0078c9a8183003c62640bb801e328a05bc3d102f502b61fc8553090a22d43f18e1903161ba426f409f8aa61faa04ec0e10341023e2f080cb02b619b4388405d87da017203ec709247101d63a087430b3901a6322933280b7153c39d816f0a761f447cf88b1254e336470c90b50df2132c28d809d03e9016605e8ecc80ab0fac29d83c7208a08dc0a58824808b003c11840318aae14ba012c3ed1e65007e278907f063900760078190803712c42af4015801e320a008c25507ba0d1c23f8276801f004400a801d03aa006c00780f11549007600e80150036003c1d9851f1549007600f854b003a009429a801501e6006c0078aa911ca28fc1fc8031155a0f540949265028a01f45384031802a006c01280f3001e0f8c53880ad0a3e0804552401d8062006c00e8a9f155202ec51f4031803600540078aad153e2aa41f184c4802b007c01280450a9600c400a801b001e15a453891391216) (q (ReplayFast.packedGroup 6 0x9847da8155028a156449a407d94ee28a40528a4502aa051420588d708aa0464079841107d601f40a980a302d620947cf913701861ee20b3cca7047a317a051c3dd01461f8c16a8fdd194d028e1f591372162030c55980a304ca297a03ec1550816235c0b380010ab201f412a853f0d021f1c77487031432122a0b3c15515b611540b588270fb23e8c0b38d1b0fa611720b5c2d5029e2aa20b3c15515b60d345598cdb104e121456e4119828a055441b8118829f258456d41199452055422a80a5029e209c0b3816b13ae26a412a82d1139604644f48fc70396029c2c58f98823324bc08c416b82aa11547dd802f1829053e514814f02cf28047dd8c16829f01dc0aa40a5814a400c0a2c02115bd02960109233183100860108a7705920512010c021014a2b72010ca2900422acc56d815519b601dc4134021804205141678a5e80432b6c0a580211f620c62010c02107da05542088825104e22c47d18f330fa6054c2428c5a82970e2c0b5414580422682052c14502aa00845148adb014a003676186411a8a1e1400685410aae1602052c0a5004205544fe8b7f0fe20af45598c4100ae2094167933f17a62314554414582aa05cc2ad8137100a0294010813f0c8231041588c14827f0c2c84e41378e7a04da052c2d1014904de18783e11b2e02fc25d817e82633ccc56d40a58042029416a89ca825710c42e640a594520294010815505aa277c40289be814b0084052812b0fae209445282d50596411450089d706da347c8e287d3014e0bf444f89e88257015c0aa40a582aa0f14052802105aa0b2c82289d707c219348cd825504f2072c88040a593be0086098812b000204cc0aa853f0aae00845b68059017a192c69782bf16f2038466e839d053900860aa85570a7e04c451483c7025600041f6805710560afc412841506da0b4409b80e1014a3ba43288b9b0286008414089690dda009c01e8cdc826f310c1618bfe804304dc5cc8c1123f2008209bc3e3029e00846504131859604ae56c812b02622b6c0aa878515aa06dc3d88aa082632b6409581550f0a0e5c5148ad315b605543c28205036e2a82095c12b15ba28a44158154825705540cd8a44819b22944ff40bb95421b1456e40b585be37da051cab30002028c1b682288147028c5598a29208a209405a83211eda3eec05d40b5956600041018a290146411441280cd0c4a0f7405a8403241609544c3802703f20ab456f84551f763f42051cab3000209540518a44825342ac9629136824f0f241f68415104a154c11b88270fb24bdc29d823d027d046e0be81d3025e084208ccab3148a28a43d382cb0a76000453b80bd1a5e0afc546820315420e4456d41138d323e3201bc105045a08c40798173006e0892082c0f3234d00b61ec9307210a16c401640f18c5e24e206fc1f50306085206cc1b301aa09ac0cb83f301aa068c0be82e1111e0dcc00c83cd0e7605bc10881b90a864bf4799801d02f622d4166822d0c9a0762068c27103c102a629d813106b101fe3c285e6809b086406386f303a900760c8804702f600745c581df0366074c16482bd045a089418781370d7e06fc16c8fc5125d011e1ad817a80730ddc1788a30805b362462540298232111c0c44003833e000a004c5911a39000e0548199046200b40cb80290012013422482b904a2034400186e91c3222d445b8fa30f523aec01c8a1f020a044c08d81c10d8a001439a8733089e1094093403980061ba470c88b51f46037c1284009805a0024128402d809a00b401c8311008e00b4001870b0e0a19c41f7403987fa00b4001870b0e0a1cfc1a480390ce2106c29485188073000c1a88039009a011a016c0030eda1dac3c0870d0e7e0134068802907fa107c078802d04aa3f947e780d906ad00b669e812d084208ac03f802d04a604ac2f680f78d223da2078d2930b624c1c02340d1805201340e9812d06fe0592026c19904620aac87a81968073000c1fe85ef1fca04242f081d68007067c007817b0006034401481990a7605940dd81d3046208bc0cb400980521d143c681408007000c2108003071a225c023825507b2100c02680091222000c39f8771051619b4084827c800700e40cf800306023acc02340d1833e05f201cc19f02fa00e43c0819f032e06640cf800f01a208c498188a501be05ea068c19f015300a40e9403988060e942114003800600a4339803880e31af462981668073067c0a040038072013420f8002806314fc018404d88063cd2001c00300730a6c03840038006005c37680af0806244401c803d021d011e096819100830b1c11640398006005c01c819f001e0664328802902160a841b3814310a20914020832b027610a4219860f0dbe174c37280f701e20414023851705f5010634e90d48073100c12a80090b5224447e9827704fa33d419a400380060bac0528026800701040cf800f03321944201802906c60d940f682a10536050c37383bf12221cfc0018387008e06549728039237208ac096404783d22e6c0e2403986860134116402988060f5c17283890f86067c00780d1024a02a417c8c47048607e4023829b049a1afc4e98029025208ac0868039015e416c61489110db6428a023c0a905f207ec0238c4681530344092819f001e0e2417283d708ca100c0ee81f906be02a414482e70296287c90486bf165a) (ReplayFast.packedGroup 6 0xfc568812f05622a6a097c131032d01e62ab8d2b1d9900fe0cb8a37041a0ff40f583d91066067c12a8b09029a01e43128d15009609d40538417025e09dc5578221007d07ae0cb820d12022c0c0f58a84841b065c54d820d135e0854581831f043714fc3c590ad0aae0f643228fbd26723b34332866b0b6a115c05f859d086a0a341d7828f1786184210aca9b0eba08360cf819683d7065c10681970aae28dc29f9013161238a400387890c6a08640f585ad0b421fb4557813b025e35a20a6caf5029a294c2a88197146e0f644198b09043e0ff412a821500f201dc06186250c961f8c10d804b21622444560421f961226bc5298197153615cc7aa4215832e05345298af5042a086633f849c842b09541fe819710662c241ec8a3700f201dc312894d0fc6012c4889367226d08360cf89ae829b06740cb4079832e20cc5848a3707b23fbc7ee80a70fc6347c3ef88af0fa608343b38ac11fde02fc03c88cb032e14fc85884e3029908360cb88331612119458386c5155d081684e80e1135d04be575812f146d080e10182cf05a62b2a101c7b314cd03de317803101ee12720fdd043235a29720fcc57d005107de34981c280bf176402f41f58f7617ca039d08d00e507b673f81831eed024e12f8092832714dc0c941e999da394420e41e3a57623e20f0c32103a507765c5817a83b31a74941407f8a1201fa02cc64500b1075e00782570039007e00f8e2083ab07540fb8f33018d072e25a802882a316d40a841c58fda07aa0e0c54f067101ce2208222804301cc01041b788f600820cac4f70041063622680208313112c0104183888e00820bfc445004105be221802082d717ac010405b8596016a0abc40502ad04761d5811c8123167c04841158aba04520b3c3331e8d03762da80dc82b3066c00840b187aa02c208ec3450239055603a868c829f054c2cf85f0829b21ac0a990c10be1011602280d4828b09541ec83fd077d04ce0ba803081ef125c343405f80be2072074c0e901ee3d8a074c6990d1e3d92071c5db08e1023e2dd907c801310240f68fb704ca03a4071818f0c8a4ccc3b7836b0f32430c004808e8037006c4d241318aae417208cc63d0b6601d49a340ff846a16ca014c45f0052008205dc5930869005600a8f70814b106420f83be814714ec1ea86c31c4212244558849094102463bd818d043e068203ec077116900be0b087b4804300845618155033a2b6c0aa8a4500fa2a84514802f0146024456f859f15ba26848138a7707b2082c37484010f0602ec211836d113a13b4769409181462684514802f25ea2b4c0aa809115b21e2c5c58add072e17c41388ada81230554514809110562b72048c1550e7a1e2471480070d9e07ac9398a8d0aae3b4c33f84a905c63ba203ec0a300fa00bc0aa80910f1228a456989a119fe37dc53b409180fa2914514802f15ba471409283d702aa024455982e50712231c83c820b15bd024656d8a2915ba0f540488f5d210e2b4a048cadb145200bc56e8d1f014e055456f8ad31342082c8268df705ea178453b8ad50e0603fa03eca4500fa024442e8add00fa2914048838905ca0f5c0178a29238a049496888c7043a2b7a048c15514521e0c04888c715bd0246052815480fb00bc0aa8a2900fa04948e28091014b1e2456e4091945200bc03e8125238a217456e407d948a2acc1f880a502322b7c03e885d012242c43f388b902622b7a03ecab302aa1e2493a807c82330294522815514523e9436c8add015a2b7a052cab302aa29143c180a51f4a1b6c17740a5833e167c2f890b1029a1f9440a819f04161ba43c185590e7e0f5c8a886d305d21adc194832500560db41c78d3d06824ce404b80a503c60b148c940ff929a3b32052c20b0a7a1adc69780a0805f0554052802f1542055407f859f0fae22c43ec8adb15be386445f86f3156503fe0aa8add033a1f5c0aa8a4501fe1e0c02b8ade81ff29143eb8f9f14520f540178aa115b61f7c457815501fe2b5476985051c422b4a07fd0b10f862aca052c19d148900be0aa802f15b6029456e859f15be1f5c458819d148a449456a40a58fbe22bc7e68a28805f1f7c4578155145200bc3c48adb1f9a2b72017c155145200bc5598adb111e0e5c569402f82aa0674522815505e6029419b802f0fae2b7c56c813b02aa083456d80ff0dc2056207fc8b1216a38a4003913f0b72182c3478ee4814b0e5c0aa40a3833e0552048c15500fb067c2f8402f945200bc3ef88af1f9a2b6a017cb8b15b900860aa814500421fd42a080a30bf20634050850f0926125414086ed0391008601082bf14520084051813300fa05545bc8c4307d600bc03b8091104e0db40a782d1186209ec5d340a38f4e008603e811915b600846208ca707d20ac415b83c9182a2f4c0528a28804301f4546802107d20ac415b8add14ee2b6c0aa8a29047a14ec5a4841101462ed40b38ab30b12209c1ca80fe82cf1dfc2ac823904fe37ec64380a70bf61c1433186310d5616741b6822681470554514853b01462acc0a582391f6222f2051c15514521dfc1bb87c10245008656d807d0042311465783e905620adc1e48c1917b228a411e80a318c9046608c807d02ce0ac4546416782aa3b0c53b411980fa00840aa8c4119520ac43bd8cff182902960b380a38296072c21e8ab280fb05540a2845500fa)))) (q (q (ReplayFast.packedGroup 6 0x67c435854f0f1601540ce80230f12024401683f91d5a386406188b511721f9c0c5807d00ee26444909273144201b41698a1c80fb030c93a89ad157e49cc54c806d0ead00b62a7819d0f16008c3c48a1b1326293c5288095202622c451d8f331102216c1ec831b1482194415284651dd2312c0168a39147e0b8c07c837f01d1005e00b878910d6153c04880a51dd219445cd8761143601f452840a5802e1e2443580910ebe0154061830b0c4a226418187111d5a3bf450d899314a2040c68a40178ebe015400b85f1213a0c2c44c83030e223c24048c7bd114e1bc44158a4e802f427471486470e7a02440ba801701ee4d5a048ce290c8e0f6c003873d1da614fc02a84b50a1e10a424e862f035e42848d586e309321ca401880931af90156052853f00aa1cf400387890aae3b4c25a809123050156052819f016e22144038055023e0c2c09985bb0e86193a05bd09d014b008c05b83330a8e003c41c814101aa065c0528225110a49cc6c68230814b059400788c90666074c1ed854710721cf40dc817d0346281c06c81b50aca04741498211014a0bdc14681e6816f008c0bd80b701a3056402240b78372050c0b482310aa2068c001817d044a0fd40c581650fc63e8c47689ff042102b67aa87e31fae059202ac05504322c2a02ac557012200c408f80548123155c0ba8055900e11ba01ccf671a89008e011875f012200e43c780391596008c1f681910aae1cf457f8a3100aa29fc326830f1d9a1afc0538043015a05cc09b84bb15ca14e4318835506ee2bbc55d81611b5e142449d40ad80aa29fc16180390341027635891c08123024401c80230322073c0cd88050299024667f8a7f00ab00e45658055100203bc04e4055a13a0642011c1910aae00e429f805900461dec3fa8055050e32241d0867b1fea071424f40558322016401c802300aa1cfc3fa80310bf213b4048877b0dd2134c07681ea80ab1dec29f8dfb101e1fec10e4039832200e43c480fd033a073a01cc1911da6041c526803915de06445188055011a2b9426e8aff05ea2aa43e18aba80ab041c0c880fd039e064401c90af000d00e60c88055032228c43af80ad033e041c01c89a9004229340928a7f061a02da056c1910ed20644518878916020f5457f88ff015a03445728aa91c42231c4529281157500e601c8ae501fa06445188539033e26a40838a4d017e29fc186910e820f06740c840fd8322015602c819d0322067c4d48783017e29fc15988cd152900e60c885050072015402c87831da500e60c885050aaa14fc2bf803900461e3a01cc1911f4a1b6401c4055832201543c4839680ab06445188b01015a1da201cc1910a0a12347d28555022e00e402c901d102e3b4c0b981a10f12073a01cc1911f4a00e401190e3041500e63bd83968047008c52680392466053201cc19b0321008e5808acb15fe0fac07e8a31047a2aa4011849b037a2bbc2a8803900aa2aec1b6838114ce052c53f81070fa22a547cf812880472b2c57f823d15522b9401192f715de0ddc1c08abb14ce1c340a58243063903f651889a915960fac57f823d05922aa453f83dd029a080c3ba814b1069039e34b8112805714fc015922b01ce03f405040e7a4561fd429480bf21a900ae2ac873f0a7e48ac0158509029e03f42978d4501ce0682015c75f00560c2a07ec0ed01fa082c0a640fd8a5a4d5c2ac873f0d6e134c483849881db156439f853f02e614bc2818d4d09a6178435b8717043a109c176850e817f00842ac81a10802413410583d90bc202fc6d3850b0a12053c07385590e7e14fc29790950d6e109c090898c81cf15646d385090a1613b410586e907b210042118457040a28c40f584dd07122aa205fc0210342413410585e10ebe156429f802b0c4a18e4325804b02a9008605f802100b23b4c0468509034233fc0e782191616039c02586971be5039e0a2803102421aea05fc02104aa000484e80e701da06841ec83fd05c60efc01881210c5e02fc81182768043016467f85571da607fc07e81cf00421fcc1064021812e264c51c81b7004239e2106ce9f19b219543f18a9900ee28820ffc4ed00b2142c28485f1213a030c0ff8a4d239e2bfa0ffc1ff149e294452385f501461d3a0ffce9f11663ab207ec55700b233fc0d083d9263a03f41cb81cf041a1fcc0ff420d905a264a0ffce9f00ae19544528a97153228844ff8a8e839f2934580882b146103f602c809302d21c547848f8120ca03f40db8ead149900ae02c85590a7e00ac37e857f0a1e10bc10e402b8342016420083d90846016482683d9041a156429f81cf0afe00ac10f8f988057082c29f85590afe0e3c0ff809707b21004015830726720b1490c8214839f01641ec904d0ab214fc2bf81cf04f2087e3df83b9042b413410585e10ab214fc050815509a646f20e7c059041614fc2ac8393209a178401581cf26721ddc1778155029e081457f8abb149a0cfc554420d82da0162102c295009507ae55d8a4d15de2284572414d862e26a449b8aca82630354166819080b304c402c8a5301de04bc4d7803f124e2b42098c05914a6065c2ad846e825f0164529819b032d016601f8ad1032e04bc542813101e6016458182bf029904c601f8ad1135e24f401f8197030a04bc0988a84829b081454d413180b20682097c03f15a2169c01f8ad11116) (q (ReplayFast.packedGroup 6 0x19484e80db021604244f0903508d201d401640658006011c2ab81511b4d01360cf8002808f1274001404182223dea016c07d0c3900ae0bf818d1ced006600180e1213900562be8002802307e4001c09306b605ec0be80150006074c00780d526760ef41084003802208c40dd809306b605ec0be8003032203540078019025e02a4112802b24ca08b200cc17d01260d6c0bd80d500320e3c13d822d005a13e4112402d80060ad40c84019825a00640018191012603547dd804080330064096402b81260d6c0bd853b07aa004411880030322035431482b5141e215c112401d8b6a182a00cc22500060aec0c840038122065c008823100060054342801d012603540078165077a15740be82110f920332001c09306b605ec023800302fa0e241eb82e500223834041804c8007000c31280470126012c1ad800f022a105c032400381260354048812f03a605f4048801101260d6c02380d50006089411d80190056032c0f281490d8a4bf47e681fd115a1eac01686e1023604ec06f82671dcd00ae023800f03a60064049835b005a157412e817d01260d6c3e4811b0fae48241044019812200440d2802b02fa004400c8601007e020e45f82308057011c1ec809301aa0d6c32280bd065e3ad421b902f010642cc015813b02b5011e0ef8047009b02440cb4047882200641e483ed042e10544128f9f1162200c0088230806f157408c401f9d0e060c7be40198126011a00ac1a50023024c06a8037003e06641ad82170032004400a4019812603540cc8037072a028a008c01f012603544a180c106da006401b818503ae059c0be83d5015608fc00888b5117622c418287ad0fa210540a340118126035401b818503ae05f429d83d50022007c4a180c10322029431286a70ca2013420a8631104e099c182822c809b031c0268762814b05f4049801f01aa250c0608037030a075c09180a4815705f4049801f01aa250c0608011032200dc0c281d70d521aac3288625141a048c45280c7009a4a12051c09301aa066400f803706b6090400a4019812603540cc817d006e024c06a894306b6077c11980a2802b1e4400c8014812704141188093249501ce0398d90813716d47f140658dc206b2022c509215900de04d8037008a01940074037806e026e049809a814b00640ea40a382ca05ec11e81d2813706ac00c8199042e05f40ef819703720ec40b240458126011409c8190812700640074045808a05f4059809b01e60774049409b81aa03ec0bd405ba39e2c145668a3315020ac402d40938642074c0ef83210122024c0cb827302fa046c1a94093835202440af82010f62083a048d2a5006d00ae12e850d0056091c48b407d838e1a7c3bd8fe9017a10a4018810f092e07c2036c4af0b8d015e61686c3185501560bf8e48808b0d2c1904037803e0692016c3bd0072105a015c6e1023604ec770401f881a48cc00f8023254a23d433781df044a4e0c15e80d4803f1a140689233003e003c0cd8316803f006400f8ed321a2063c273876b01a5007e00c857d01d9005e29c8ae8801f00ac1ec801703720594016800f033202f40be817b046234bc1ea803704220bd40da84ad003e06cc0e98059024a000c0a583890e5e0b942b192d11ff204f201bc00f02f602f40b281b90a86389447690350c7222d43f19125216201640d98563051a092a016c01702ca06e419081d3005a08c40228211006e4a945c5819702fa09c40bd4045836a05f201bc01702ca0c840e981b9005a08c419f81b30aa200ac2a1817d00460c8406a8261006e20e404d819724e6089201bc1d302f602b401b402d802e0c840e98165037205cc2b2817d036a084421f80448057005c016802b00b24a940e880228057005c0b2802b001e05ec0be822d07a2066411881b9224a064c45a88ed042100b600b802b033208c40dc800309f206cc93a81968057005c11681b90056059401692a51716065c0bd86f107a611841189125116a22dc7d187a900aa089402b86c503c1015e3a48625084a194c0ca873080ab005c01692a5032e05940dc802b01aa11840bc8230805b005c016402b802e00ac116402d826208b2015c017042203540dc817d015605941b481e0802f00b40cf8055027e18940158a3313562a0405580171a2a2c1200bc02d033e015400b813f1da61cf402b402b805a005c769802b096a001a015c02d033e015409f802b0b2e1634181865b093900ae2ab802d033e015400b813f005616cc01c828c805700b40cf806d00aa04fc0ce8ed300fa00ac84e407da65e1272036c02d033e015400b808d027e067476988cd12020164011816b0002015c2f8809111320c0c38887a51f1d015e3128557000e012c2544017805a015476984ed033a067c00b813f00da015c4cb8a1f14f628ec53c8a6f0146031454191cf0b3e016202bc19d033e01f402b8993056628f203ec8d91349015e312819f00ae26444d181b505ea266c3e1899c80af0acc5108a8f1a2237dc54c87d70b3e015c02c406d95e2293c51989ab152e2b9c05a8a8080ab06740cf821b017d005e480802d033a233402c819f0042005c02a8023213a030c03e806d120a41940498ead21bd01f65278a3313562a045738057247901b6036807d00ae3ab48e787d7114e234c4d28df715c101f601182c7147501b651c8a69239e298a016c78300b2) (ReplayFast.packedGroup 6 0x160008df30b6a406c2ee809b0016031c06c80ff09a6464c9b4829f1efa000c7538069000a09a47fc8a81150629e43618f7e805b011c018802d029e196a02aceff1b02360c02a80610b6a05bc0c18f0102623952030c05502fe3c0a02ac0d300a7116472a80531dfe115c781805502023a5423381f71e0d015622c84571caa014c78185cb00e63bfa024c0c7017a035201bd371006e11a2020c02d008d00ae00c8015006a04f2005c02b001600d605b89cf08dd00ae005802b010e02dc236846f0d3611a49b88061107d00ae014850f094e00ac096817f030633dc018402b8052143c253802b1bce3794018402b8052143c253818d19e233bc018400b80ca03b406480790092002c157802b02fe33bc020800480570abc67b80411cb9002e02480c901da052403284b700aa072c0a08097040e126c0df85af05fe021412782490fd21fbc1b68891111a002c0bf802b065a0e2c1c68351069e3a041a581190baa1abc26780350d9a316459b8701024e2dea015c0eb0d521aac0d88467021d002e06480ed0292019425b8055012e081c0e58141010a406443a81bf0492093c02486851ce6002c0158e7906a202cc38a4049819203b40a48065096e01540e58141012e01e40798183031a379c6f28041000a093c124821302320d2c77b404180ca012402081368193052403280970b6a17fc03a8079094e04d4064405f80be21e2064c14900ca025c2da85ff00ea01e407c80c901b6019a07cd02f029103b6085806500f211ba075c01500c9022e52780590116291c07585f51491022e04583ed00fe025c5288a4925fa009451f88b110621f4451d408b8e8a03aa03fc103009a290c52880ed01f2291c5278d27115a1eac2fa83ed00ca4bdc1c08a1b149228e468f808b014e01fc08740f9884a0192076d22b00b103ae5288641004d01fe1a5807f14a20d2c52780bd02160d2c0758381265628e2075c34b07da4bdc2128a46819f4dc419340cd81560352040c08102a5010e021801501ce081c066810b007a4b02066c0470086081c014869f01d501860b9803f0341010e10380d3012e018402380cd00864214047829f068e060c0bf8bf51cb9010e0698207012e033428780e700c202dc043846900860424136803f26e20a7c1a3812d12d2188c0d040cd81ce034c0308087040e0334234826d08ae069a066c0d3008e0184103908508b2069a030c20700c1019e0ba80af0dda0a42030c0e7019e011a01fc467016e11b4051804d01f2010c09090cb00ce0184465803f0a5a033400a8e65001d03361d783b507b2010c06980cd0b6a115c2ed936922c600b48cc80d9263a03b440c865a819b003c0438045027900fe051804d01f2010c09090cb00c202dc01880cd007e1adc06b90a10156037e08886aa819b010c0668015120e143c26981330d5610d406b90d8819b00a40a880fa807f00c432880a3009a03e402181212196019c9ab80cd0186104421284270932071c06f86e9007e3a7c18d87630196294403b88b482430b8c465862f028a04840184111816e115c06a409d817a041a001c111000602720adc09b005a465a0acc0a302d1053e249848f0a1d0476060811c8293143c03240db81b6039a058c53b07aa1ce42a881710de20fe413884ad224a3ab445a88b90fb211ac3f380b10315051e05586a8828307b40c6817f1ce904fe7c081831d1504b60c1817f19f1046608c8e5302fe393a02ac055025a060c76e41399206005409e4097802a025a08cc183031a3bea04bc119027202fc04b813d827a05fc0c18e82827b3de40c68e78823f07cc0ba811e8273046409c8018823310bc05f81190c2104e600a80790d561aa4312804b107d04de00a86aa8267010c064936882634264018405580aa391a096c18d02fe391a02bc111000a3a8c7bf8057183904a61e38c6c80cb019408dc03d0235048e091818902de39e2091cf75030639f2032c0650051047e248803081c7038c00e411d818e2d7a08dc43b01cd04662ed8046822f2c6c7324115810e05dc297411394b20072001cff7000504467a58002808b0114001410783ea000a03fc07f000504160f180028207148c00140218042000a07ec83300050036006800281f71eec00140318062000a07cc30b0005027e04f800281ef0cdc00140ef9056000a076c8f5000503a6466800280ef01dc00140e7a13a000a070c5270005037e14b800281b30e5c001408d811a000a06bc20b000501460288002812b02540014007800e000a06acda70005034e769800281a33b3400140cd9c52000a065c74f0005031e2aa80028183141400140bf8a16000a05ec509000502de2ab8002816b1e1400140b38efe000a056c55b000502ae3c5800281531e2400140a58f06000a051c19d000502862bc8002812715dc00140918a82000a043c53f0005006600c80228107039c0ae8f7880f315d400140198006127400c802780f2000a00cc0030ca214fc312804b08ce066c0418cdd021e013406180d701b600642148027010e016405084970391021e74f8a3d057e290a00cc00308ce1894025853f206a020c00c810f005215f4061819b0ca2155c04884310092143c00080310926071c8d5812f010e069c74f8a388123000402040838006042c84e407da0e22c12016c5db0039006600c8685008e176c42c8003008e155c6d385db0a7e))) (q (ReplayFast.packedGroup 6 0xb5400c40238582006200fc0091f51006e0048022801b002401180050012005c00d800d107602a4010400d949e005c5198b0501de003454b80e900b100360028019012a3e7c07780c507ea48140c385f10286003405280588037005c00d8a33160a00648098a808037293c00c80a910761cf4048800f00b2007400680d3036e37cc26c4019803600140048019082226a446183168037001426b8019800a00644cf801b01ee003a00dc00f000a006c05e8001002a000c0b184d5052200c200dc0d3000a028c02c80a9132226b40778992803300640268059014a006c024800e80370294069800f01ae029426d8002803300144cf875f0146003c009800d008e005408b4013800a43f402380e726b24b0c0428495003e00047ed8064802302dc043873d015225a400692c308dd00360248002801702dc04389690c5e0b8c0188493008e10cc3434009800a002c915800d002221ac00c802700b200242fa8013084a268a009c005003248ac02c800d002221ac00487b101560af4009802500f62a1c00d81a08027001400c800d002221ac01383c92456016400482bd059207042a788c1002629cc544895b0c8a407a004c005001648ac02c8019004e0f24006801110d602ac4d582c9057a2a0454b807f0c8a002412a8651157a01cc393887a804f00140138019001a004443580b52456016443e8b04804f001400c800d002221ac05a80ab001648ac02c89ad0a9e0b24541807f0ca2068451a812900fa006e05b801305ca0e2c7b58011001a002c77a80b900fe191402980611dda232c08a8156803300340558acd000a0064006801110d602d4055922b00b2267c5679271116a22e43f38077240a032a004c005016e0034055800b2456004c03681a1084a04ec0044019804a00340558a8a802300440058041001a005422f4011800a003405581a10016004c0448082801b0014006802d0021003600580df001a118c022400d816e004c008815903b60e34005804101be1f0c01d835f263a028c070800d0dc2051c2f1806b074601c42d94011800a00440408013039a002c06f86250096010425c86a901a60284342801b08b200d402a8315009e133c00c401b816e17840aa401983863e02008c09d0017001405b8013002202ac04380cd001600640ed8079071a00e41d4801b08a6134c297401b810e136200cc0110156002c06c80a3000643f405d4011800a00640d08011005e002a008c005016e48ac00c80110002068400d802b0e2a009c777402b80320144005401b800a00540608715003600aa008c005034200cc05a8005034200cc059801100b200dc02b800b000a068408e82a9031e017a02bcac515ce2ba451583ed047a0b245518a790c8a01a201bc005034200cc05980590022004c0538037158a2b9c5748a2b07da017411e82c906ee2a8c53c814b156900de0028461034100ce0028003031e18ec35680631d5d00b694b81a0802302dc002801109364da4029805700b601d401980cd007200b2019c49b0033004404380dd00ae006401b80328023046c008813c806f010401b4027891a009a042c0870915020e05e80e4805f0304017407f80820cc203cc0ab263901ce43f801280db49240094069a476004a032c0bd1ff5007e0ba801e80c31acc036405f81822d5202dc6050025015e2ff801280a719149998012809b00144cf40418c12004a01ec005223100d627f80528067011c28780d302a200a2015c00500060c4c834813e8027004c012c673008d004e01280a303f6004a013c0ad022a04aa012c005016e0094322846d004e1aac05581a0804f19ac34f811123310096012866b008d00960028025015600e402386650b2601d42ce80310926003a012c005138d0036002800c803300143e54017800a0682009c00500862652002c005009a0d2c5218013000a013400b8acf004a0064563922b025e02c45664013804e004c02481d900310096002804d144d00761fc809e800b009c3128005003248ac320801d069604bc50d8a35146628ac1f685531182207c97b8a25114a0c241b69303144100762128012800b001400bc0270c820062002c00524560062002c12f000a005400b801300320d2c03f83ed013d005e1a58019000a005403f80270d3a024c322812f009a005c88d805a802f04bc1a58019000a005403f80ef15e5001601380190c8a004c0978625010e01341a58005008a022c06980bf002e029c0124017878e005c68a87d7160a00745794025821e030c66c8ead00b61f8c46987bd15c230dc57840179a3e005c0c0401f8e82125c01840138026019400a80050279007645880248027004c02080650b6a01e404b85ff00ea047c2374013a6e24da400980af00ca028400a850f00021364001400581a611640764003800600f400e8065223e007c06c907d01ba0a7c04780bb04c6168c041843b021a010c02b817f0009007e001801d00ca002c08580e30055007601a8002800b3aac7c68ecb1e8a026413480f50065000e00185e90279000e0028e830246015402f801d1a16000400580c701b203fc2da919900c24da414f9371003e000c0348e5f1c8209a47fc8a81150629e43618e8880bf177c2ee80431cd204fc19d84cf00bd0016091800100aa060c6f98f7910363b7c0028f8100c2177c021908f1ead018642c800b018e036407f80cf09d5) (q (ReplayFast.packedGroup 4 0x945214005918600d2000c0a30006003c00280bd00360004073800b004628f2002c005001e00e40144005801a000c002801b0822034c05484210146032c5288425005a291c51d933b202228fc092898f008628e2002c03f01cd000e00d8005030a001c004800301d2005a001c00d000e061402c8043003a287400b90f5144a004c9458003018600541374009830a003c00b400780462882002c009030a006400b8185000e1cfc05280d3001e00140734007830a001c00d805901de009c54140058182002c00240078002021c05480d30006001c00884d902c6019a003c0d30a1e00dc0034019807a0064024800e803303a400780bd21a2029407b802b020d002601e8009010e0f6407e80a50086003c02c801b003a03bc00c800114d62a64017801f04aa3e7466481ef01e100260108087030a034c0b680170062035c00480030272463c8ac8032806301140074021830a0082003c08d01a6036401890af000d00c606884a7007600c4023403b97e600ea006c041001a028c5664049803a0162014c11b00510106012801a807702dc09a40098012056a01cc009022500160028104806f00140f44035800a00240a64021801200140104033800a01ba018c00904b100be05b8968803349cc00c402da0260062015c0051129009e1668018804b) (ReplayFast.packedGroup 0 0x180010009000e00180010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36952 : (runProg 6 (evenMask 217) (s36952,get4 s36952 0) p36952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h35 h64 h76 h78 h80 h88 h98 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z4866,Z985,Z985⟩,⟨(R u93 Z1583 93),Z5433,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2664,Z6644,Z2664,Z2664⟩⟩,⟨⟨Z173,Z3818,Z173,Z173⟩,⟨(R Z1147 u88 88),(R (R (R Z4963 u12 12) u76 76) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5671,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2833 103),Z6872,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,(R (R Z4106 u12 12) u76 76),Z366,Z366⟩,⟨Z1328,(R (R Z5052 u12 12) u76 76),Z1328,Z1328⟩,⟨(R Z2266 u12 12),Z6016,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3025,(R Z7382 u64 64),Z3025,Z3025⟩⟩,⟨⟨(R Z695 u16 16),(R Z4682 u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1431,(R Z5274 u124 124),Z1431,Z1431⟩,⟨(R u49 Z2490 49),(R Z6290 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,(R (R Z7817 u64 64) u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u80 Z1651 80),Z5495,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2720 113),Z6681,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z4981 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z2157 u34 34),Z5777,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2877,(R Z6958 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z452 65),Z4190,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R Z5078 u78 78),Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R Z6072 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,Z7520,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4741 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1484 93),Z5326,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6386,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R (R Z4925 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u102 Z2774 102),(R Z6730 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z294 u78 78),Z3994,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1211 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2185,Z5856,Z2185,Z2185⟩,⟨Z2953,Z7092,Z2953,Z2953⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4318,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1384,(R Z5141 u78 78),Z1384,Z1384⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7554,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z894,(R Z4781 u124 124),Z894,Z894⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4945 u12 12) u76 76),Z1095,Z1095⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R Z5614 u124 124),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R Z2812 u39 39),Z6807,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4065 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2236 u99 99),Z5968,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2995 u124 124),Z7275,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z557,Z4442,Z557,Z557⟩,⟨Z1407,Z5196,Z1407,Z1407⟩,⟨(R u109 Z2421 109),Z6212,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),(R Z7705 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z934,Z4822,Z934,Z934⟩,⟨(R u93 Z1535 93),Z5403,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),(R Z6602 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3555,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z990 24),Z4887,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1593 93),Z5452,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2673,Z6656,Z2673,Z2673⟩⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,⟨(R u24 Z1152 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z6882 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4117 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1336,(R (R Z5056 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2273,Z6024,Z2273,Z2273⟩,⟨Z3042,(R Z7397 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z746 u16 16),Z4718,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,Z5302,Z1440,Z1440⟩,⟨(R u49 Z2496 49),Z6358,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3306,(R Z7832 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u24 Z1006 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 (R u98 Z1751 98) 102),Z5502,(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2749,(R Z6686 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z255,Z3875,Z255,Z255⟩,⟨(R Z1198 u88 88),(R (R Z4987 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,Z5785,Z2165,Z2165⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7021 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z4250,Z466,Z466⟩,⟨Z1358,(R Z5086 u78 78),Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3066,(R Z7541 u104 104),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4747 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),Z6396,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3710,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1038 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1826 35),Z5577,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2778,Z6758,Z2778,Z2778⟩⟩,⟨⟨Z321,Z4010,Z321,Z321⟩,⟨(R u24 Z1215 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2199,Z5865,Z2199,Z2199⟩,⟨Z2965,(R (R Z7151 u64 64) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z529,Z4346,Z529,Z529⟩,⟨Z1390,(R Z5155 u78 78),Z1390,Z1390⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3180 u64 64),(R Z7565 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z907,Z4788,Z907,Z907⟩,⟨(R u29 Z1504 29),Z5362,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),(R Z6448 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1114,Z1114⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5634,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2818,(R Z6817 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z343,(R (R Z4073 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1287 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u99 99),Z5980,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),Z4466,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1411,Z5206,Z1411,Z1411⟩,⟨Z2435,(R Z6230 u64 64),Z2435,Z2435⟩,⟨Z3237,Z7719,Z3237,Z3237⟩⟩,⟨⟨Z960,Z4828,Z960,Z960⟩,⟨(R u29 Z1555 29),Z5407,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,(R Z6610 u104 104),Z2628,Z2628⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3566,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z994 24),Z4899,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨(R Z2678 u124 124),Z6666,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z190,Z3850,Z190,Z190⟩,⟨(R u24 Z1158 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),Z5732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2850 24),(R Z6900 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z406,(R Z4134 u78 78),Z406,Z406⟩,⟨Z1344,(R Z5068 u78 78),Z1344,Z1344⟩,⟨(R (R Z2293 u76 76) u124 124),Z6034,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z7495,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5306,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2508 113),(R Z6372 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3313 u124 124),Z7844,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1017,Z1017⟩,⟨(R u102 (R u98 Z1756 98) 102),Z5511,(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨(R u102 Z2763 102),(R Z6700 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1203 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u98 Z2173 98),Z5839,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u113 Z2921 113),Z7054,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4266,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1367,(R Z5101 u78 78),Z1367,Z1367⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),(R (R Z7545 u64 64) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),Z5340,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4935 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1836,Z5592,Z1836,Z1836⟩,⟨Z2787,Z6772,Z2787,Z2787⟩⟩,⟨⟨(R Z325 u39 39),(R Z4038 u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1219 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2212,(R Z5869 u124 124),Z2212,Z2212⟩,⟨Z2979,(R Z7207 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z534 u12 12),Z4362,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1395,(R Z5177 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2395 45),(R Z6168 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3195,Z7586,Z3195,Z3195⟩⟩,⟨⟨Z923,Z4795,Z923,Z923⟩,⟨(R u29 Z1508 29),Z5377,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6512,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3424⟩⟩,⟨⟨⟨Z147,Z3774,Z147,Z147⟩,⟨Z1139,(R (R Z4953 u12 12) u76 76),Z1139,Z1139⟩,⟨(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R Z5644 u124 124),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104)⟩,⟨Z2822,(R Z6856 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z347,(R (R Z4082 u12 12) u76 76),Z347,Z347⟩,⟨Z1304,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1304,Z1304⟩,⟨Z2245,(R Z6000 u104 104),Z2245,Z2245⟩,⟨Z3005,(R Z7312 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4506,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,Z5217,Z1415,Z1415⟩,⟨(R (R Z2460 u16 16) u64 64),Z6242,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3259,(R Z7732 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z969,Z4837,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5411,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2649,(R Z6624 u104 104),Z2649,Z2649⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z4903,Z998,Z998⟩,⟨(R u80 Z1642 80),Z5472,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2682 49),Z6674,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z4977 u12 12) u76 76),Z1186,Z1186⟩,⟨(R Z2133 u97 97),(R Z5744 u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2859 24),(R Z6951 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4166 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z5074 u78 78),Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z6050,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z7515,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4737 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1468 29),Z5317,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),Z6379,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,(R (R Z4921 u12 12) u76 76),Z1024,Z1024⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R Z5529 u124 124),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u102 Z2770 102),(R Z6712 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨(R u24 Z1207 24),(R (R Z4997 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2178,Z5846,Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7088,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4302 u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1376,(R Z5123 u78 78),Z1376,Z1376⟩,⟨(R u45 Z2336 45),(R Z6098 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7550,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4770,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5350,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3733,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u93 Z1077 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1859 98),Z5602,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2805,Z6795,Z2805,Z2805⟩⟩,⟨⟨Z332,(R (R Z4054 u12 12) u76 76),Z332,Z332⟩,⟨(R u24 Z1224 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨Z2991,Z7243,Z2991,Z2991⟩⟩,⟨⟨Z551,Z4406,Z551,Z551⟩,⟨Z1402,(R Z5183 u78 78),Z1402,Z1402⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3207,(R Z7617 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z929,Z4813,Z929,Z929⟩,⟨(R u93 Z1528 93),Z5381,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6524,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3452⟩⟩,⟨⟨⟨Z164,Z3797,Z164,Z164⟩,⟨(R Z1143 u88 88),(R (R Z4959 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,Z5658,Z2048,Z2048⟩,⟨(R u103 Z2829 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4098 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1321,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1321,Z1321⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3016,(R Z7370 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z688,Z4566,Z688,Z688⟩,⟨Z1422,Z5225,Z1422,Z1422⟩,⟨(R u80 Z2474 80),Z6280,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3292,(R (R Z7807 u64 64) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z979,Z4848,Z979,Z979⟩,⟨(R u29 Z1569 29),(R Z5416 u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2653,Z6632,Z2653,Z2653⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z4883,Z986,Z986⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2666,Z6648,Z2666,Z2666⟩⟩,⟨⟨Z174,Z3821,Z174,Z174⟩,⟨Z1148,(R (R Z4964 u12 12) u76 76),Z1148,Z1148⟩,⟨(R (R Z2053 u38 38) u39 39),Z5693,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2835,(R Z6873 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1329,(R (R Z5053 u12 12) u76 76),Z1329,Z1329⟩,⟨(R Z2267 u12 12),Z6018,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3037,(R Z7387 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z696,Z4686,Z696,Z696⟩,⟨(R Z1434 u12 12),Z5293,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2491 49),(R Z6292 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,(R Z7822 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1003,Z1003⟩,⟨(R Z1654 u88 88),Z5499,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2731 u101 101),Z6682,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z5782,Z2159,Z2159⟩,⟨(R Z2888 u88 88),(R Z7009 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,Z4206,Z455,Z455⟩,⟨Z1355,(R Z5082 u78 78),Z1355,Z1355⟩,⟨(R u109 Z2317 109),Z6074,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3060,(R Z7521 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4744 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1485 93),Z5327,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,Z3325⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3691,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1035,(R (R Z4926 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u35 Z1823 35),Z5549,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2775,(R Z6740 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z300,Z3997,Z300,Z300⟩,⟨(R u24 Z1212 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z2958,Z7093,Z2958,Z2958⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨Z1385,(R Z5146 u78 78),Z1385,Z1385⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6128,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7555,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z904,Z4782,Z904,Z904⟩,⟨(R u29 Z1501 29),Z5359,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6436,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z5615,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨Z2815,(R Z6810 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z340,(R (R Z4066 u12 12) u76 76),Z340,Z340⟩,⟨Z1278,(R (R Z5037 u12 12) u76 76),Z1278,Z1278⟩,⟨(R Z2237 u99 99),Z5974,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2996 u124 124),Z7280,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,Z4446,Z558,Z558⟩,⟨Z1408,Z5197,Z1408,Z1408⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6216,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3233 u64 64),(R Z7706 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z936,(R Z4823 u124 124),Z936,Z936⟩,⟨(R Z1552 u78 78),Z5404,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2614 113),(R Z6604 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z991,Z4888,Z991,Z991⟩,⟨(R u93 Z1594 93),Z5457,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2675 u124 124),Z6660,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z186,Z3843,Z186,Z186⟩,⟨(R u24 Z1154 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2107 u33 33),(R Z5699 u124 124),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u24 Z2844 24),(R Z6883 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4118 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1341,(R Z5057 u78 78),Z1341,Z1341⟩,⟨Z2279,(R Z6026 u64 64),Z2279,Z2279⟩,⟨Z3043,Z7490,Z3043,Z3043⟩⟩,⟨⟨(R Z747 u16 16),(R Z4722 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1441,Z5303,Z1441,Z1441⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6360,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3310,Z7835,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u98 Z1752 98),(R Z5503 u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2752,(R Z6688 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R Z1199 u88 88),(R (R (R Z4988 u12 12) u76 76) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u98 Z2170 98),(R Z5786 u124 124),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7026 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z4254,Z476,Z476⟩,⟨Z1359,(R Z5087 u78 78),Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z7542 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1489 93),(R Z5337 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R Z6398 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z1039,(R (R Z4932 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u35 Z1827 35),Z5579,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u102 Z2779 102),Z6761,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z322 u39 39),Z4021,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1216 24),(R (R Z5008 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2205,(R Z5866 u124 124),Z2205,Z2205⟩,⟨Z2970,(R Z7162 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z530,Z4350,Z530,Z530⟩,⟨Z1391,(R Z5173 u78 78),Z1391,Z1391⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3181 u64 64),(R Z7566 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z920,Z4789,Z920,Z920⟩,⟨(R u29 Z1505 29),Z5371,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6504 u104 104),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,(R (R Z4950 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u103 Z2023 103),Z5636,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),(R Z6831 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4074 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u99 99),Z5986,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3000,(R Z7291 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R Z562 u76 76),Z4490,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨Z2446,(R Z6232 u64 64),Z2446,Z2446⟩,⟨Z3242,Z7725,Z3242,Z3242⟩⟩,⟨⟨Z962,Z4831,Z962,Z962⟩,⟨(R u29 Z1556 29),Z5408,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2645,(R Z6612 u104 104),Z2645,Z2645⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),Z4900,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u24 Z1611 24),Z5468,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2679 u124 124),Z6668,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z191 u76 76),Z3852,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1160,(R (R Z4974 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R Z5735 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6918,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),(R Z4142 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z5070 u78 78) u124 124),Z1345,Z1345⟩,⟨(R (R Z2294 u76 76) u124 124),Z6036,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z7497,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4734 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5311 u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),Z6376,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),Z7846,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),Z1018,Z1018⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5526,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2764,Z6704,Z2764,Z2764⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R u24 Z1204 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2174,Z5842,Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z7082,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4274,Z495,Z495⟩,⟨Z1368,(R Z5103 u78 78),Z1368,Z1368⟩,⟨(R u45 Z2332 45),Z6092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),Z7546,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),Z5341,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R Z6418 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3726,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u29 Z1044 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨Z2789,Z6773,Z2789,Z2789⟩⟩,⟨⟨Z328,Z4042,Z328,Z328⟩,⟨(R u24 Z1220 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2218,(R Z5870 u124 124),Z2218,Z2218⟩,⟨Z2982,Z7209,Z2982,Z2982⟩⟩,⟨⟨(R Z536 u12 12),Z4366,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1396,(R (R Z5180 u78 78) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3197,(R Z7605 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z924,Z4801,Z924,Z924⟩,⟨(R u29 Z1509 29),Z5378,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3427⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨Z1140,(R (R Z4954 u12 12) u76 76),Z1140,Z1140⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5645,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6857 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z353,(R (R Z4093 u12 12) u76 76),Z353,Z353⟩,⟨Z1307,(R (R Z5045 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨Z3006,Z7313,Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1417,Z5218,Z1417,Z1417⟩,⟨(R (R Z2461 u16 16) u64 64),Z6244,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3260,(R Z7797 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z970,Z4839,Z970,Z970⟩,⟨(R u29 Z1566 29),(R Z5412 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2650,(R (R Z6626 u64 64) u104 104),Z2650,Z2650⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R (R Z4904 u12 12) u76 76) u78 78),Z999,Z999⟩,⟨(R u80 Z1644 80),Z5489,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2693 49),Z6676,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3857,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,(R (R Z4978 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨Z2867,Z6952,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4178 u78 78) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z5075 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,Z7516,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4738 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1473 29),Z5321,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z4922 u12 12) u76 76),Z1025,Z1025⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5530,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨Z2771,Z6713,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z286 102),Z3886,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1208 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u98 Z2179 98),(R Z5847 u124 124),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4306,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1380,(R Z5127 u78 78),Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R Z6100 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7551 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4771,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5351,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6426,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1860 98),Z5610,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2809,(R Z6798 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4057 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1226 24),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2225,Z5960,Z2225,Z2225⟩,⟨Z2992,Z7245,Z2992,Z2992⟩⟩,⟨⟨Z554,(R Z4410 u124 124),Z554,Z554⟩,⟨Z1403,(R (R Z5184 u78 78) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2412 109),(R Z6204 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3208,(R Z7622 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z930,Z4814,Z930,Z930⟩,⟨(R u93 Z1530 93),Z5398,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),Z6526,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1144 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2049,Z5666,Z2049,Z2049⟩,⟨(R u103 Z2830 103),Z6863,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z360,(R (R Z4101 u12 12) u76 76),Z360,Z360⟩,⟨Z1322,(R (R Z5049 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨Z3018,(R Z7371 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),(R Z4578 u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1424,Z5241,Z1424,Z1424⟩,⟨(R u80 Z2477 80),Z6284,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3293,(R Z7810 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z980,Z4849,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5417,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2654,Z6634,Z2654,Z2654⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,Z4885,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5447,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z177,Z3823,Z177,Z177⟩,⟨(R u24 Z1149 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2055 u39 39),Z5694,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2840,Z6876,Z2840,Z2840⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1330,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1330,Z1330⟩,⟨Z2269,Z6020,Z2269,Z2269⟩,⟨Z3038,Z7390,Z3038,Z3038⟩⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨(R Z1437 u12 12),Z5296,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3304,Z7825,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1004,Z1004⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z5500 u124 124),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨Z2734,Z6683,Z2734,Z2734⟩⟩,⟨⟨(R Z244 u101 101),Z3873,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1196 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2161 u34 34),(R Z5783 u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7011 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨Z1356,(R Z5083 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2318 109),Z6076,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3061,(R Z7539 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4745 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1486 93),Z5329,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R (R Z4927 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1824 35),Z5550,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u102 Z2776 102),(R Z6747 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,⟨(R u24 Z1213 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u35 Z2197 35),(R Z5861 u124 124),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2959,(R Z7094 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z524,Z4326,Z524,Z524⟩,⟨Z1386,(R Z5152 u78 78),Z1386,Z1386⟩,⟨(R u109 Z2361 109),(R Z6138 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z7556 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z905,Z4783,Z905,Z905⟩,⟨(R u29 Z1502 29),(R Z5360 u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R (R Z4947 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 (R u98 Z1968 98) 102),Z5616,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u103 Z2816 103),Z6811,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4069 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨Z2997,(R Z7282 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z559 u76 76),Z4450,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1409,Z5198,Z1409,Z1409⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6224,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3234 u64 64),(R Z7708 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z941,Z4824,Z941,Z941⟩,⟨Z1553,(R Z5405 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2616 113),(R Z6606 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3561,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z992,Z4890,Z992,Z992⟩,⟨(R u93 Z1595 93),Z5459,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2676 u124 124),Z6662,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3847,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1155 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2110 109),Z5701,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z6887,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z390 80),(R Z4126 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1342,(R Z5058 u78 78),Z1342,Z1342⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6028 u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3044,(R Z7493 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z748 u16 16),(R Z4726 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1444,(R Z5304 u124 124),Z1444,Z1444⟩,⟨(R u113 Z2506 113),(R Z6370 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u124 124),(R Z7836 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1754 98),Z5504,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2757 u38 38),Z6692,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z264,Z3878,Z264,Z264⟩,⟨Z1200,(R (R Z4989 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u98 Z2171 98),(R Z5787 u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2893,Z7029,Z2893,Z2893⟩⟩,⟨⟨Z477,Z4258,Z477,Z477⟩,⟨Z1360,(R Z5097 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3068,(R Z7543 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z830,(R (R Z4749 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1490 93),Z5338,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R Z6400 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R (R Z4933 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1828 35),Z5580,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u102 Z2780 102),Z6766,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z323 u39 39),Z4026,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1217 24),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u35 Z2206 35),(R Z5867 u124 124),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z2971,Z7165,Z2971,Z2971⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨Z1392,(R Z5174 u78 78),Z1392,Z1392⟩,⟨(R u45 Z2386 45),Z6150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3182 u64 64),(R Z7580 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z921,Z4792,Z921,Z921⟩,⟨(R u29 Z1506 29),Z5372,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),Z6508,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3420⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3769,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1128,(R (R Z4951 u12 12) u76 76),Z1128,Z1128⟩,⟨(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),Z5638,(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104)⟩,⟨Z2820,Z6832,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4078 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨Z3002,Z7307,Z3002,Z3002⟩⟩,⟨⟨(R Z563 u76 76),Z4498,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨(R (R Z2458 u16 16) u64 64),Z6238,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3243,(R Z7726 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z967,(R Z4835 u124 124),Z967,Z967⟩,⟨(R u29 Z1557 29),(R Z5409 u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2646,(R Z6616 u104 104),Z2646,Z2646⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z996 24),(R Z4901 u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5469,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2680 u124 124),(R Z6670 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z192 u76 76),Z3854,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1161,(R (R Z4975 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2853 24),(R Z6931 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4149 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1346,(R Z5071 u78 78),Z1346,Z1346⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),(R Z7500 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4735 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5314,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2511 113),Z6377,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3316 u124 124),(R Z7848 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1019,Z1019⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5527,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u102 Z2768 102),(R Z6706 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3882,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1205 24),(R (R Z4995 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u98 Z2176 98),(R Z5844 u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2928 113),Z7084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4286,Z505,Z505⟩,⟨Z1369,(R Z5110 u78 78),Z1369,Z1369⟩,⟨(R u45 Z2333 45),Z6094,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),Z7548,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4765 u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),Z5342,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6420 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R Z5595 u124 124),Z1838,Z1838⟩,⟨Z2796,(R Z6778 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4046,Z329,Z329⟩,⟨(R u24 Z1221 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z2989,Z7210,Z2989,Z2989⟩⟩,⟨⟨(R Z537 u12 12),Z4374,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1400,(R Z5181 u78 78),Z1400,Z1400⟩,⟨(R u109 Z2409 109),Z6180,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3205,(R Z7606 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z926,Z4802,Z926,Z926⟩,⟨(R u29 Z1510 29),(R Z5379 u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6516,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3430⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1141,(R (R Z4955 u12 12) u76 76),Z1141,Z1141⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),Z5646,(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨(R u103 Z2827 103),(R Z6860 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4094 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1309,(R (R Z5046 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨Z3009,Z7314,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,Z5221,Z1418,Z1418⟩,⟨(R u80 Z2468 80),Z6252,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3261,(R (R Z7802 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z971,(R Z4846 u124 124),Z971,Z971⟩,⟨(R u29 Z1567 29),Z5413,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2651,(R (R Z6628 u64 64) u104 104),Z2651,Z2651⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1645,Z5490,Z1645,Z1645⟩,⟨(R u113 Z2708 113),Z6678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R (R Z4979 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2149,Z5772,Z2149,Z2149⟩,⟨Z2868,Z6953,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z5076 u78 78),Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,Z7518,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4739 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1477 29),Z5322,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3666,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1029,(R (R Z4923 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5531,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u102 Z2772 102),(R Z6723 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z3974 u12 12) u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1209 24),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u98 Z2180 98),Z5849,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2942,Z7090,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u76 76),Z4310,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1382,(R (R Z5135 u78 78) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2356 109),Z6114,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7552,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4772,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5353,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3756,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u93 Z1083 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5611,Z1864,Z1864⟩,⟨(R Z2810 u39 39),Z6800,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z334,(R (R Z4058 u12 12) u76 76),Z334,Z334⟩,⟨(R u24 Z1227 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2231,Z5962,Z2231,Z2231⟩,⟨(R Z2993 u124 124),(R Z7266 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,Z4414,Z555,Z555⟩,⟨Z1404,(R Z5189 u78 78),Z1404,Z1404⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6208,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,Z7625,Z3209,Z3209⟩⟩,⟨⟨Z932,Z4815,Z932,Z932⟩,⟨(R u93 Z1531 93),Z5399,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3800,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2050,(R Z5669 u124 124),Z2050,Z2050⟩,⟨Z2831,(R Z6868 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4102 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1323,(R (R Z5050 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2259,Z6012,Z2259,Z2259⟩,⟨Z3020,(R Z7375 u104 104),Z3020,Z3020⟩⟩,⟨⟨(R Z693 u16 16),Z4586,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1426,Z5242,Z1426,Z1426⟩,⟨(R u80 Z2480 80),Z6286,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3294,(R (R Z7811 u64 64) u104 104),Z3294,Z3294⟩⟩,⟨⟨Z983,Z4864,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2660,Z6636,Z2660,Z2660⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R Z4886 u124 124),Z989,Z989⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2670,Z6654,Z2670,Z2670⟩⟩,⟨⟨Z179,Z3824,Z179,Z179⟩,⟨(R u24 Z1151 24),(R (R Z4966 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨Z2841,(R Z6877 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z380,(R (R Z4114 u12 12) u76 76),Z380,Z380⟩,⟨Z1335,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1335,Z1335⟩,⟨Z2270,Z6022,Z2270,Z2270⟩,⟨Z3041,(R Z7391 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z745 u16 16),Z4702,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1438 u12 12),Z5298,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2495 49),Z6352,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3305,(R Z7831 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3615,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1005,(R (R (R Z4910 u12 12) u76 76) u78 78),Z1005,Z1005⟩,⟨(R u102 (R u98 Z1750 98) 102),Z5501,(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2743,Z6684,Z2743,Z2743⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2164 98),Z5784,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7015 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z465,Z4246,Z465,Z465⟩,⟨Z1357,(R (R Z5085 u78 78) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3062,(R Z7540 u104 104),Z3062,Z3062⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4746 u12 12) u76 76),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1487 93),Z5330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3708,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1037 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1825 35),Z5568,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u102 Z2777 102),(R Z6756 u104 104),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z314,Z4006,Z314,Z314⟩,⟨(R u24 Z1214 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u35 Z2198 35),Z5864,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2962,(R Z7106 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z525,Z4342,Z525,Z525⟩,⟨Z1388,(R (R Z5154 u78 78) u124 124),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6140 u104 104),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3179 u64 64),Z7559,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z906,Z4784,Z906,Z906⟩,⟨(R u29 Z1503 29),Z5361,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R Z4948 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z5633,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2817,Z6812,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4070 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u99 99),Z5978,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2998 u124 124),Z7284,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4458 u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1410,(R Z5205 u124 124),Z1410,Z1410⟩,⟨(R u109 Z2424 109),Z6228,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),Z7712,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z959,Z4826,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5406,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2626 u99 99),(R Z6608 u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,Z4894,Z993,Z993⟩,⟨Z1604,Z5462,Z1604,Z1604⟩,⟨Z2677,Z6664,Z2677,Z2677⟩⟩,⟨⟨(R Z189 u76 76),Z3849,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1156 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z2115 109),Z5716,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2847 24),(R Z6893 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4130 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,(R Z5067 u78 78),Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u124 124),Z6030,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3045,Z7494,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z755 80),Z4730,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1450,Z5305,Z1450,Z1450⟩,⟨(R u113 Z2507 113),(R Z6371 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3312 u124 124),(R Z7842 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1009,Z1009⟩,⟨(R u102 (R u98 Z1755 98) 102),Z5509,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2762,Z6696,Z2762,Z2762⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1202 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2172,Z5788,Z2172,Z2172⟩,⟨(R u49 Z2895 49),Z7039,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4261,Z478,Z478⟩,⟨Z1363,(R Z5100 u78 78),Z1363,Z1363⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6086,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3072,(R Z7544 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4750 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),Z5339,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4934 u12 12) u76 76) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,Z5588,Z1835,Z1835⟩,⟨Z2782,(R Z6771 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z324 u39 39),Z4034,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1218 24),(R (R Z5010 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u35 Z2209 35),Z5868,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2978,(R Z7169 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z533 u12 12),(R Z4358 u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1394,(R Z5176 u78 78),Z1394,Z1394⟩,⟨(R u45 Z2394 45),Z6164,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3183,Z7582,Z3183,Z3183⟩⟩,⟨⟨Z922,Z4793,Z922,Z922⟩,⟨(R u29 Z1507 29),Z5376,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2586 49),Z6510,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3422⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z1131,(R (R Z4952 u12 12) u76 76),Z1131,Z1131⟩,⟨(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),Z5643,(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6833,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4081 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1299 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,(R Z5998 u104 104),Z2243,Z2243⟩,⟨Z3003,Z7309,Z3003,Z3003⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4502 u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5216,Z1414,Z1414⟩,⟨(R (R Z2459 u16 16) u64 64),Z6240,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,(R Z7731 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z968,Z4836,Z968,Z968⟩,⟨(R u29 Z1564 29),Z5410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2648,(R Z6620 u104 104),Z2648,Z2648⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R Z4902 u124 124),Z997,Z997⟩,⟨(R u80 Z1638 80),Z5471,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2681,(R Z6672 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z193 u76 76),Z3855,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R Z5740 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2856 24),Z6948,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z5072 u78 78),Z1347,Z1347⟩,⟨(R u45 Z2298 45),Z6048,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),(R Z7514 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z776,(R (R Z4736 u12 12) u76 76),Z776,Z776⟩,⟨(R (R Z1465 u76 76) u124 124),Z5316,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2512 113),Z6378,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1023,Z1023⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5528,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨Z2769,(R Z6708 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u102 Z283 102),Z3883,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1206 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u98 Z2177 98),Z5845,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2933 113),(R Z7087 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4294,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1370,(R Z5121 u78 78),Z1370,Z1370⟩,⟨(R u45 Z2335 45),Z6096,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z7549,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R Z5349 u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3732,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1858 98),Z5601,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2802,Z6793,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1223 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2221,Z5956,Z2221,Z2221⟩,⟨Z2990,Z7224,Z2990,Z2990⟩⟩,⟨⟨Z550,Z4378,Z550,Z550⟩,⟨Z1401,(R Z5182 u78 78),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6184,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3206,(R (R Z7611 u64 64) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z927,Z4803,Z927,Z927⟩,⟨(R u93 Z1527 93),Z5380,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3795,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4956 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,(R Z5647 u124 124),Z2047,Z2047⟩,⟨Z2828,(R Z6861 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z357,(R (R Z4097 u12 12) u76 76),Z357,Z357⟩,⟨Z1310,(R (R Z5047 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2250,Z6006,Z2250,Z2250⟩,⟨Z3011,(R Z7319 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4565,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1420,Z5223,Z1420,Z1420⟩,⟨(R u80 Z2471 80),Z6272,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3263,(R Z7805 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z972,Z4847,Z972,Z972⟩,⟨(R u29 Z1568 29),Z5414,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2652,Z6630,Z2652,Z2652⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u80 Z1648 80),Z5493,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2714 113),Z6680,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R Z4980 u12 12) u76 76),Z1192,Z1192⟩,⟨Z2152,(R Z5776 u124 124),Z2152,Z2152⟩,⟨Z2871,Z6957,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),(R Z4186 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z5077 u78 78),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z6070 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3055,Z7519,Z3055,Z3055⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4740 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1483 29),Z5325,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2519 113),Z6384,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R (R Z4924 u12 12) u76 76),Z1030,Z1030⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5537,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨Z2773,Z6724,Z2773,Z2773⟩⟩,⟨⟨(R u102 Z292 102),Z3990,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1210 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u98 Z2182 98),(R Z5854 u124 124),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2946,Z7091,Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4314,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,(R Z5136 u78 78),Z1383,Z1383⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6116,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7553,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z883,Z4774,Z883,Z883⟩,⟨(R u93 Z1499 93),Z5357,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6430,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3758,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1091,(R (R Z4942 u12 12) u76 76),Z1091,Z1091⟩,⟨(R (R Z1869 u99 99) u104 104),Z5613,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2811 u39 39),(R Z6805 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4062 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1254,(R (R Z5020 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2234,Z5966,Z2234,Z2234⟩,⟨(R Z2994 u124 124),(R (R Z7271 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,Z4418,Z556,Z556⟩,⟨Z1406,Z5195,Z1406,Z1406⟩,⟨(R u109 Z2420 109),Z6210,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,(R Z7629 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z933,Z4816,Z933,Z933⟩,⟨(R u93 Z1533 93),(R Z5400 u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z6532 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3813,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1146,(R (R Z4962 u12 12) u76 76),Z1146,Z1146⟩,⟨(R (R Z2051 u38 38) u39 39),Z5670,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u103 Z2832 103),Z6871,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4105 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1327,Z1327⟩,⟨(R Z2265 u12 12),Z6014,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3023,(R (R Z7376 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R Z694 u16 16),(R Z4662 u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1428,Z5273,Z1428,Z1428⟩,⟨(R Z2482 u104 104),Z6288,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3298,(R (R Z7816 u64 64) u104 104),Z3298,Z3298⟩⟩,⟨⟨Z984,(R Z4865 u124 124),Z984,Z984⟩,⟨(R u93 Z1582 93),Z5421,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2661,Z6640,Z2661,Z2661⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36952 ok36952)
